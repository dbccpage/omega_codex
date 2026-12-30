import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.Basic

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem ps_red [IsDomain R] (x : R) (hint : ∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ ev x f q = 0) (f : R)
    (hinf : {u : ℂ | ∃ P : R →ₐ[ℂ] ℂ, P x = u ∧ P f = 0}.Infinite) : f = 0 := by
  classical
  by_contra hf
  have hex : ∃ n, ∃ q : ℂ[X][X], q ≠ 0 ∧ q.natDegree = n ∧ ev x f q = 0 := by
    obtain ⟨q, hm, hq⟩ := hint f
    exact ⟨_, q, hm.ne_zero, rfl, hq⟩
  obtain ⟨q, hq0, hdeg, hq⟩ := Nat.find_spec hex
  have hsplit : ev x f q = ev x f q.divX * f + aeval x (q.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add q]
    rw [ev_add, ev_mul, ev_X, ev_C]
  have hc0 : q.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, map_zero, add_zero] at hsplit
    have h1 : ev x f q.divX = 0 := by
      rw [hsplit] at hq
      exact (mul_eq_zero.mp hq).resolve_right hf
    have hd0 : q.divX ≠ 0 := by
      intro hd
      apply hq0
      rw [← divX_mul_X_add q, hd, hc]
      simp
    have hn : q.natDegree ≠ 0 := by
      intro hn
      apply hq0
      rw [eq_C_of_natDegree_eq_zero hn, hc, map_zero]
    refine Nat.find_min hex (m := q.divX.natDegree) ?_ ⟨q.divX, hd0, rfl, h1⟩
    rw [← hdeg, natDegree_divX_eq_natDegree_tsub_one]
    omega
  apply hinf
  apply (Multiset.toFinset (q.coeff 0).roots).finite_toSet.subset
  rintro u ⟨P, rfl, hP⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots hc0, IsRoot.def, ← pt_aeval]
  have : aeval x (q.coeff 0) = -(ev x f q.divX * f) := by
    rw [hsplit] at hq
    linear_combination hq
  rw [this, map_neg, map_mul, hP, mul_zero, neg_zero]

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
