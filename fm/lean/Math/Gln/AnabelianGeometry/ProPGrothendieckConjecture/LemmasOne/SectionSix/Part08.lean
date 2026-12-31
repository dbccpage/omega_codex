import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part06

namespace ProPGrothendieck.ProPGrothendieckLemmas
theorem r_ad {k Z E I I' : Type} [Field k] [CharZero k] [AddCommGroup Z] [Module k Z] [AddCommGroup E] [Module k E] [Fintype I] [Fintype I'] {_ : DecidableEq I} {J : I → Z →ₗ[k] E} {P : I → E →ₗ[k] Z} {N : ℕ} (n : N ≠ 0)
    (jj : ∀ s t, J s ∘ₗ P t = if s = t then N • LinearMap.id else 0) {y : I' → Z →ₗ[k] E} {x : I' → E →ₗ[k] Z} (h : ∀ i z, N • x i z = ∑ s, P s (J s (x i z))) (Q : Fin 2 → Module.End k E) (X : AddSubgroup (Z →ₗ[k] E))
    (jl : ∀ s, J s ∈ X) (w : ∀ j ∈ X, ∀ t, Q t ∘ₗ j ∈ X) (s1 : ∀ i s, ∃ N : ℤ, N ≠ 0 ∧ N • J s ∘ₗ x i ∈ AddSubgroup.closure {1, Q 0, Q 1, Q 0 * Q 1}) (s2 : ∀ j ∈ X, ∃ N : ℤ, N ≠ 0 ∧ N • j ∈ AddSubgroup.closure (Set.range y))
    (one : ∀ m : I' → ℤ, ∑ i, m i • x i = 0 → ∑ i, m i • y i = 0) (m : I' → ℤ) (o : ∑ i, m i • y i = 0) : ∑ i, m i • x i = 0 := by
  have inj := r_inj n jj h
  have : IsAddTorsionFree (Z →ₗ[k] E) := .of_isTorsionFree k _
  refine inj m (r_rk y _ (fun m o => one m (inj m o)) (fun i => ?_) m o)
  choose c c0 hc using s1 i
  have bq : ∀ s, ∀ x ∈ AddSubgroup.closure {1, Q 0, Q 1, Q 0 * Q 1}, x ∘ₗ J s ∈ X := fun s =>
    (AddSubgroup.closure_le (X.comap (LinearMap.lcomp k _ (J s)).toAddMonoidHom)).2 (by
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [jl s, w _ (jl s) 0, w _ (jl s) 1, w _ (w _ (jl s) 1) 0])
  obtain ⟨K, k0, g⟩ := s2 ((∏ s, c s) • ∑ s, (J s ∘ₗ x i) ∘ₗ J s) (by
    rw [Finset.smul_sum]
    refine sum_mem fun s _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), mul_smul]
    exact zsmul_mem (bq s _ (hc s)) _)
  exact ⟨K * ∏ s, c s, mul_ne_zero k0 (Finset.prod_ne_zero_iff.2 fun s _ => c0 s), by rwa [mul_smul]⟩
theorem sum_zsmul_apply_eq_zero {k Z E A K G I : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup E] [Module k E] [AddCommGroup A] [AddCommGroup K] [Fintype I] (h : A →+ A) (c : G → A →+ K) (L : G → Z →+ K) (g : Z → A)
    (u : ∀ x, h x = x → (∀ γ, c γ x = 0) → x = 0) (v : ∀ z, h (g z) = g z) (w : ∀ γ z, L γ z = c γ (g z)) {m : I → ℤ} {x : I → E →ₗ[k] Z} (o : ∑ i, m i • x i = 0) (e) : ∑ i, m i • g (x i e) = 0 :=
  u _ (by simp [v]) fun γ => by simpa [w] using show ∑ i, m i • L γ (x i e) = 0 by simpa using congrArg (fun j => L γ (j e)) o
end ProPGrothendieck.ProPGrothendieckLemmas
