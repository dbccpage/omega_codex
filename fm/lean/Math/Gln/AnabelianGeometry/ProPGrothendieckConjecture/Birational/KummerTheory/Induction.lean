import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

namespace ProPGrothendieck.Birational₂

theorem eq_zero_and_eq_zero_of_det_ne {E : Type} [Field E] {a b c d u v : E} (h : a * d ≠ c * b) (h1 : u * c = v * a) (h2 : u * d = v * b) :
    u = 0 ∧ v = 0 :=
  ⟨(mul_eq_zero.1 (show u * (a * d - c * b) = 0 by linear_combination a * h2 - b * h1)).resolve_right (sub_ne_zero.2 h),
    (mul_eq_zero.1 (show v * (a * d - c * b) = 0 by linear_combination c * h2 - d * h1)).resolve_right (sub_ne_zero.2 h)⟩

theorem multiplicativeFamilyIdentity_holds : MultiplicativeFamilyIdentity := by
  intro Ω E ι _ _ f x g h s a hm hn hc s0 s1 hd a0 ha
  have one : ∀ i, f i 1 = 0 := fun i => by
    have := hm i 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    linear_combination -this
  have dv : ∀ i u v, u ≠ 0 → v ≠ 0 → f i (u / v) = f i u - f i v := fun i u v hu hv => by
    have := hm i (u / v) v (div_ne_zero hu hv) hv
    rw [div_mul_cancel₀ _ hv] at this
    linear_combination -this
  obtain ⟨f1, f2⟩ := eq_zero_and_eq_zero_of_det_ne hd (hc g s s0 s1) (hc h s s0 s1)
  have a1 : a ≠ 1 := fun e => ha (e ▸ one x)
  have as : a ≠ s := fun e => ha (e ▸ f1)
  have n1 : 1 - a ≠ 0 := sub_ne_zero.2 a1.symm
  have n2 : 1 - s ≠ 0 := sub_ne_zero.2 s1.symm
  have n3 : s - a ≠ 0 := sub_ne_zero.2 as.symm
  have n4 : a - s ≠ 0 := sub_ne_zero.2 as
  have ng : ∀ i, f i (a - s) = f i (s - a) := fun i => by
    have := hm i (-1) (s - a) (by simp) n3
    rw [hn, zero_add, neg_one_mul, neg_sub] at this
    exact this
  have e1 := fun i => hc i a a0 a1
  have e2 : ∀ i, f x a * (f i (s - a) - f i s) = f x (s - a) * (f i a - f i s) := fun i => by
    have := hc i (a / s) (div_ne_zero a0 s0) (fun e => as ((div_eq_one_iff_eq s0).1 e))
    rw [show 1 - a / s = (s - a) / s by field_simp, dv _ _ _ a0 s0, dv _ _ _ a0 s0, dv _ _ _ n3 s0, dv _ _ _ n3 s0,
      f1, sub_zero, sub_zero] at this
    exact this
  have e3 : ∀ i, f x (s - a) * (f i (1 - a) - f i (1 - s)) = f x (1 - a) * (f i (s - a) - f i (1 - s)) := fun i => by
    have := hc i ((a - s) / (1 - s)) (div_ne_zero n4 n2)
      (fun e => a1 (by linear_combination (div_eq_one_iff_eq n2).1 e))
    rw [show 1 - (a - s) / (1 - s) = (1 - a) / (1 - s) by field_simp; ring, dv _ _ _ n4 n2, dv _ _ _ n4 n2,
      dv _ _ _ n1 n2, dv _ _ _ n1 n2, f2, sub_zero, sub_zero, ng, ng] at this
    exact this
  have e4 : ∀ i, f x a * (f x (1 - a) - f x (s - a)) * f i (1 - s) = f x (1 - a) * (f x a - f x (s - a)) * f i s :=
    fun i => by linear_combination f x a * e3 i - f x (s - a) * e1 i + f x (1 - a) * e2 i
  obtain ⟨k1, k2⟩ := eq_zero_and_eq_zero_of_det_ne hd (e4 g) (e4 h)
  have k3 := sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_left ha)
  rcases mul_eq_zero.1 k2 with k | k
  · exact Or.inl fun i => (mul_eq_zero.1 (by rw [e1 i, k, zero_mul])).resolve_left ha
  · exact Or.inr fun i => mul_left_cancel₀ ha (by rw [e1 i, k3, ← sub_eq_zero.1 k])

end ProPGrothendieck.Birational₂
