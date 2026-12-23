module

public import Mathlib.Basic.Real.Basic


-- # section 和 variable
-- 上一节中，我们只声明了一次 a b c，后面的几个定理都可以直接使用它们。
-- 那么，写到 end 的时候，这些变量和定理会怎样？

section
variable (a b c : ℝ)

#check a
#check a - b

def diff := a - b

theorem diff_add : a - b + b = a := by
  rw [sub_add_cancel]

end

-- #check a  -- error，a 的作用域到 end 就结束了。

-- 但是刚才定义的函数和定理仍然可以使用。试着看一下它们的类型。
#check diff
#check diff_add



-- 可以使用刚才的定理
example (x y : ℝ) : diff x y + y = x :=
  diff_add x y

-- 如何不产生依赖问题？实际上，当前面的环境中的命题或者定义使用一个Variable时，就会自动绑定该Variable。
-- 例如diff的就绑定了a : ℝ 和 b : ℝ

-- # include 和 omit
section
variable (a b c : ℝ)
variable (h1 : c = a - b)

-- 如果我们想证明 c + b = a，需要用到 h1。
-- 但是只看定理的结论 c + b = a，Lean 并不知道我们想假设 c = a - b。
-- 所以要用 include 把 h1 也作为后续定理的参数。
include h1

theorem h2 : c + b = a := by
  rw [h1, diff_add]

#check h2
-- 此时会发现lean自动将h1绑定在了h2的绑定部分中

-- 如果另外一个定理根本用不到h1，会绑定h1吗？

theorem easy: (3: Nat) = (3 : Nat) := by
  rfl
#check easy
-- 可以看到，这个定理根本不需要用到a b c: ℝ 以及 h1 : c = a - b。但是因为所处的环境中有include h1，所以lean还是自动绑定了所有相关的构造。而且显示黄色波浪线的报错

-- omit 取消 include 的作用。下面的定理不再要求我们给出 h1。
omit h1

-- 没有 h1 还能使用 h2 吗？
-- 令 c = a - b，此时需要给出的证明就是 a - b = a - b。
#check h2 a b (a - b)

theorem h3 : a - b + b = a :=
  h2 a b (a - b) rfl

end

-- 比较一下这两个定理分别需要哪些参数。
#check h2
#check h3


-- # section 可以嵌套
section Outer
variable (a : ℕ)

section Inner
variable (b : ℕ)

#check a + b

theorem swap_add : a + b = b + a := add_comm a b

end Inner

#check a
-- #check b  -- error
#check swap_add a

end Outer

-- 给 section 起名字方便我们看出每个 end 结束的是哪一层。
#check swap_add



-- namespace和section的其他功能一样，只是在命名空间外需要使用.符号读取内部构造的项
namespace MyNat

theorem swap_add (a b : ℕ) : a + b = b + a := Nat.add_comm a b

end MyNat

#check MyNat.swap_add
