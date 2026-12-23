module

public import Mathlib.Basic.Real.Basic


-- # lean中的证明
section

-- lean拥有一套被称为类型论的机制。所有lean中的东西都叫做项（Term），而项一定是某个类型（Type）的项。
-- 使用#check可以检查一个项的类型是什么

def a: ℕ    := 3

#check a

-- 类型也是更高层次类型的项
#check ℕ
#check Type
#check Type 1
-- 这些嵌套被用作解决一些逻辑学悖论，与我们的工作无关。我们不进一步展开。


-- 命题也是一种类型

def h1 := a + 3 = 6

#check h1


-- 错误的命题也可以是合法的类型

def h2 := a + 3 = 7

#check h2
--只不过你没法证明它

-- 函数也是一个类型。我们使用A → B来表示所有将具有A类型的项映射到B类型的项的函数。例如

def f1 : ℕ → ℕ := fun  x ↦ x + 3


-- 还可以用比较像编程语言的方式定义一个函数
def f2(x:ℕ ) := x + 4

-- 函数可以有根据输入变化的动态的输出类型
def OutputType (b : Bool) : Type :=
  if b then ℕ  else String
def f (b : Bool) : OutputType b :=
  match b with
  | true  => (42:ℕ )
  | false => "Hello"


-- 用#eval可以计算表达式的值
#eval f True
#eval f False


-- 对多元函数，Lean中使用这样的数学理解实现：
-- AxB → C的函数，等价于 A → (B → C的函数)的函数。
-- 同构关系可以写成：(f: AxB → C) ↦ (g: A → (B → C)) := (a ↦ (b ↦ f(a,b)) )
def f3: ℕ → ℕ → ℕ :=fun x ↦ (fun y ↦ x*(y + 1))

#eval f3 2 1
#eval f3 2 2


end



section
-- # 简易证明
-- lean中命题是一个类型(Type)，而证明实际上就是要构造命题的一个项(Term)。命题的项，在Lean中就叫做证明。我们通常说：证明一个命题就是要构造命题的证明。
-- 对不同的项，我们需要构造不同的东西。我们举几个例子

variable {p  q:Prop}
variable {x: ℕ}

-- 对A ↦ B类型的蕴含命题，我们需要构造一个函数，这个函数将命题A的命题转换成B的证明。例如

example : p → p:=
fun p ↦ p
-- 这实际上就是构造了一个类型是p ↦ p 的函数项。




example : x = 3 → x + 3 = 6:=
fun h ↦ congr_arg (fun x ↦ x + 3) h
-- congr_arg : (f : A → B) → a = b → f a = f b


-- ∀a, P(a)这样的命题，我们需要构造一个依赖函数：
-- 给定任意 n : ℕ，函数都要返回一个类型为 P n 的证明。
-- 例如，取 P n 为 n = n。Eq.refl n 就是 n = n 的证明。
example : ∀ n : ℕ, n = n :=
  fun n ↦ Eq.refl n

-- 把上一个加法例子中的 x 也作为参数。下面两种写法表示同一个类型：
-- ∀ n : ℕ, n = 3 → n + 3 = 6
-- (n : ℕ) → (n = 3 → n + 3 = 6)
theorem addThreeOfEqThree : ∀ n : ℕ, n = 3 → n + 3 = 6 :=
  fun n ↦ fun (h : n = 3) ↦ congrArg (fun t ↦ t + 3) h

-- 先传入 n，得到的函数类型随 n 变化。再传入等式的证明，就得到结论。
#check addThreeOfEqThree 2      -- 2 = 3 → 2 + 3 = 6
#check addThreeOfEqThree 3      -- 3 = 3 → 3 + 3 = 6
#check addThreeOfEqThree 3 rfl  -- 3 + 3 = 6





-- 对 ∃ a, P a 这样的命题，可以给出一个见证 a 和一个证明 h : P a。

-- 选定见证 3 后，需要证明的就是 3 + 3 = 6，计算后两边相同。
example : ∃ n : ℕ, n + 3 = 6 :=
  Exists.intro 3 rfl

-- 把 ∀ 和 ∃ 放在一起：对每个自然数 n，都存在一个比它大的自然数 m。
-- 外层的 ∀ 要求构造一个函数。给定 n 后，内层的 ∃ 要求给出见证和证明。
-- 取 m = n + 1，此时 Nat.lt_succ_self n 就是 n < n + 1 的证明。
theorem existsLargerNat : ∀ n : ℕ, ∃ m : ℕ, n < m :=
  fun n ↦ Exists.intro (n + 1) (Nat.lt_succ_self n)

#check existsLargerNat 3  -- ∃ m : ℕ, 3 < m



end




section
-- # 策略（Tactic）

-- 前面我们直接写出了 f1 的函数体 fun x ↦ x + 3。
-- 如果暂时只知道要构造的项的类型，能不能先写出一部分，再逐步补全？
-- by 允许我们在需要一个项的地方写一段策略，让 Lean 按步骤构造这个项。


def addThreeByTactics : ℕ → ℕ := by
  intro x
  exact x + 3

#eval addThreeByTactics 2  -- 5
example : addThreeByTactics = f1 := rfl


-- 为什么同样的策略也能构造证明？
-- 证明也是项。把目标类型换成 p → p，intro 仍然引入函数参数，exact 仍然给出返回项。
-- 这次参数 hp 是 p 的证明，整个函数 fun hp ↦ hp 是 p → p 的证明。
variable {p q : Prop}

example : p → p := by
  intro hp
  exact hp

-- 用 apply 把目标变成函数所需的参数
-- 如果我们已经有了h : p → q，要证明q，使用apply h可以将证明目标换成p
example (hp : p) (h : p → q) : q := by
  apply h ?_              -- 正在构造 h ?_，新目标为 p
  exact hp

-- constructor 与多个目标
-- constructor 尝试应用目标类型的构造子。构造有序对时，Prod.mk 需要两个参数。
-- 这里产生两个目标，分别要求构造 ℕ 和 String 的项。每个 · 聚焦于一个目标。
def pairByTactics : ℕ × String := by
  constructor
  · exact 3
  · exact "Hello"

#eval pairByTactics  -- (3, "Hello")

-- 构造合取命题的证明时，constructor 使用 And.intro，两个目标分别是 p 和 q。
-- show_term 会在信息窗口中显示这段策略构造出的项，可以和 fun hp hq ↦ And.intro hp hq 对照。
example : p → q → p ∧ q := by
  intro hp hq
  constructor
  · exact hp
  · exact hq

-- refine 允许我们直接写出一部分项，用 ?_ 标出还要构造的部分。
-- 例如已经知道合取的第一个证明，就只留下第二个目标。
example (hp : p) (hq : q) : p ∧ q := by
  refine And.intro hp ?_
  exact hq


-- 目标之间的依赖关系
-- 回到前面的 existsLargerNat。合取中的 q 与 hp 无关，但存在命题中要证明的性质取决于见证。
example : ∀ n : ℕ, ∃ m : ℕ, n < m := by
  intro n
  refine Exists.intro (n + 1) ?_
  exact Nat.lt_succ_self n


end

-- # 等价性
-- 下面三种写法声明了同一个类型，都可以直接使用前面的证明 addThreeOfEqThree。

-- 全称量词形式
example : ∀ n : ℕ, n = 3 → n + 3 = 6 := addThreeOfEqThree

-- 依赖函数类型形式。给定 n 后，假设和结论都依赖于 n。
example : (n : ℕ) → (n = 3 → n + 3 = 6) := addThreeOfEqThree

-- 绑定器形式。把参数移到冒号前，Lean 会在证明体外补上 fun n h ↦。
example (n : ℕ) (h : n = 3) : n + 3 = 6 := addThreeOfEqThree n h



-- # 课后作业：请不熟悉Git的同学完成：学习Git/Github的用法。成功克隆本课程仓库
-- - [ ]注册 GitHub 账号。
-- - [ ]安装 Git、VS Code 和 Lean 4 扩展。
-- - [ ]了解 Git 与 GitHub 的区别。
-- - [ ]使用 git clone 将课程仓库克隆到本地。
-- - [ ]使用 VS Code 打开课程项目根目录。
-- - [ ]成功运行 Class01_Type_in_Lean.lean，能够查看 Lean Infoview。
-- - [ ]学会使用 git pull 获取后续课程更新。
