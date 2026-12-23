module

public import Mathlib.Basic.Real.Basic


section


-- # 项

def a :ℕ :=3

#check a
#check ℕ
#check Type 1


def h1 : Prop := a + 3 = 6
def h2 : Prop := a + 3 = 7
#check h1

-- h1 := a + 3 = 6
-- type of h1 is Prop
-- type of proof is a + 3 = 6
-- proof -> a + 3 = 6 -> Prop

def f1   := fun x:ℕ  ↦ ((x+ 3) : ℕ )

#check f1
-- Hom(ℕ, ℕ) -> Tpye

def f2 (x:ℕ ) := x + 4
#check f2
#check ℕ → ℕ

#eval f2 2


-- 对多元函数，Lean中使用这样的数学理解实现：
-- AxB → C的函数，等价于 A → (B → C的函数)的函数。
-- 同构关系可以写成：(f: AxB → C) ↦ (g: A → (B → C)) := (a ↦ (b ↦ f(a,b)) )

def f3 : ℕ → ℕ → ℕ := fun x ↦ (fun y ↦ x*(y + 1))
-- 等于 ℕ → (ℕ → ℕ)
-- 不等于 (ℕ → ℕ) → ℕ
#check f3 1 2
def f4 (x:ℕ)( y:ℕ ) := x*(y + 1)
#check f4

end


section
-- # 简易证明
-- lean中命题是一个类型(Type)，而证明实际上就是要构造命题的一个项(Term)。命题的项，在Lean中就叫做证明。我们通常说：证明一个命题就是要构造命题的证明。
-- 对不同的项，我们需要构造不同的东西。我们举几个例子

variable {p  q:Prop}
variable {x: ℕ}

-- 对A ↦ B类型的蕴含命题，我们需要构造一个函数，这个函数将命题A的命题转换成B的证明。例如

theorem h3: p → p := fun p ↦ p

def smallfunction : ℕ → ℕ := fun x ↦ x+3

theorem h4 : x = 3 → x + 3 = 6:=
fun h :(x = 3)  ↦ congr_arg (fun x ↦ x+3) h
-- variable {a:X} variable {b:X}
-- congr_arg : (f : X → Y) → a = b → f a = f b
-- 已知A B，蕴含C
-- (A B) -> C
-- fa = x+3     fb 6
#check h4

-- h4 : (x = 3) → (x + 3 = 6)

example : x = 3 → x + 3 = 6 := fun h ↦congr_arg (fun x ↦ x + 3) h

theorem addThreeOfEqThree : ∀ n : ℕ, n = 3 → n + 3 = 6 :=
  fun n ↦ (fun (h : n = 3) ↦ congr_arg (fun t ↦ t + 3) h)

-- ∀ x, A(x)    x -> A(x)

def f100 : (x = 3 → x + 3 = 6) :=
fun h :(x = 3)  ↦ congr_arg (fun x ↦ x+3) h
-- f (x = 3) → (x + 3 = 6)
-- f ℕ → ℕ


theorem h100 : x = 3 → x + 3 = 6:=f100
-- x = 3 → x + 3 = 6

theorem h6 : (2 : ℕ) ≠ 3 :=
  fun h ↦
    have h1 : 5 = 6 := addThreeOfEqThree 2 h
    have h2 : 5 ≠ 6 := by decide
    h2 h1
-- (2 : ℕ) = 3 → False




#check addThreeOfEqThree 2     -- 2 = 3 → 2 + 3 = 6
#check addThreeOfEqThree 3      -- 3 = 3 → 3 + 3 = 6
#check addThreeOfEqThree 3 (rfl  )  -- 3 + 3 = 6


end
