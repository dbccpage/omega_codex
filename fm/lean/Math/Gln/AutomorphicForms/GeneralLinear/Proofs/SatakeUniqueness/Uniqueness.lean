import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Implications

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets

theorem multiset_eq_of_esymm_eq₁₅ (a b : Multiset ℂ) (hc : Multiset.card a = Multiset.card b)
    (he : ∀ i ≤ Multiset.card a, a.esymm i = b.esymm i) : a = b := by
  have h : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots h
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem sat_uniq (hq1 : NumberFieldPlaces.St_q1) (hpl : TwistsAndConjugates.UniformiserAndDetCompatibility) {F : Type} [Field F] [NumberField F] (f : Form F) (v : Pl F)
    (a b : Multiset ℂ) (ha : Sat v f.φ a) (hb : Sat v f.φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := (hpl F f.n v).1
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  refine multiset_eq_of_esymm_eq₁₅ a b (ha.1.trans hb.1.symm) fun i hi => ?_
  have h1 := ha.2.2 ϖ hϖ i (ha.1 ▸ hi) g
  have h2 := hb.2.2 ϖ hϖ i (ha.1 ▸ hi) g
  rw [h1] at h2
  have hq : 0 < q v := by linarith [(hq1 F).1 v]
  have hs : ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
  exact mul_left_cancel₀ hs (mul_right_cancel₀ hg h2)

theorem main : SatakeUniqueness.SatakeUniquenessImplication := by
  intro hq1 hpl F _ _ f v a b ha hb
  exact sat_uniq hq1 hpl f v a b ha hb

end GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₃
