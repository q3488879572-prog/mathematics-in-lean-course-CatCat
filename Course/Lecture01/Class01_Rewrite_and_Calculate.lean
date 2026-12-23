module

public import Mathlib.Basic.Real.Basic


section
variable (a b c : ℝ)
-- 这是实数上一些常见的命题。
#check a
#check a + b
#check mul_comm a b
#check (mul_comm a b : a * b = b * a)
#check mul_assoc c a b
#check mul_comm a
#check mul_comm
#check pow_two
#check mul_sub
#check add_mul
#check add_sub
#check sub_sub
#check sub_add
#check add_zero
#check sub_zero
#check sub_self

-- # rw可以将目标或者命题中的元件用等式替换。
variable (h1: c = a-b )

include h1 c

theorem h2 : (a + b) * c = a^2 - b^2 :=by
  rw [h1]
  rw [add_mul a b]
  rw [mul_sub a a b,mul_sub b a b]
  rw [← add_sub_assoc (a*a - a*b) (b*a) (b*b)]
  rw [mul_comm b a]
  rw [sub_add_cancel (a*a) (a*b)]
  rw [← pow_two, ← pow_two]



#check h2

-- rewrite 不可以用来改变已经证明的定理（项）
-- rw [h1] at h2 -- error

-- 但是可以在策略环境中改变可以用的局部项（必须是当前策略环境中显示的项）
theorem h3 : (a + b)*(a - b) = a^2 - b^2:= by
  have h2:= h2 a b c h1
  rw [h1] at h2
  exact h2


-- let也可以在策略环境中引入新的项
theorem h4 : (a + b)*(a - b) = a^2 - b^2:= by
  let h2:= h2 a b c h1
  -- 注意：全称量词形式、依赖函数类型形式、绑定器形式等价。
  rw [h1] at h2
  exact h2

-- 为什么let和have不会引入新的条件？明明引入的h2是有条件的。这是因为：
#check h2
-- h2本身就是包括了条件的lean证明，本质上只使用了公理，可以在任何地方使用

end
