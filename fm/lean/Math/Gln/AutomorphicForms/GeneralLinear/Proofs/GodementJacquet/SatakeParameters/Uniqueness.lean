import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems

open NumberField IsDedekindDomain Filter Complex Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SatakeParameterUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries RamanujanSelberg

theorem unif_ex {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem multiset_eq_of_esymm_eq₁₁ (a b : Multiset ℂ) (hc : Multiset.card a = Multiset.card b)
    (he : ∀ i ≤ Multiset.card a, a.esymm i = b.esymm i) : a = b := by
  have h : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots h
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem sat_uniq {F : Type} [Field F] [NumberField F] (f : Form F) (v : Pl F)
    {a b : Multiset ℂ} (ha : Sat v f.φ a) (hb : Sat v f.φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  refine multiset_eq_of_esymm_eq₁₁ a b (ha.1.trans hb.1.symm) fun i hi => ?_
  have h1 := ha.2.2 ϖ hϖ i (ha.1 ▸ hi) g
  have h2 := hb.2.2 ϖ hϖ i (ha.1 ▸ hi) g
  rw [h1] at h2
  have hs : ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne')
  exact mul_left_cancel₀ hs (mul_right_cancel₀ hg h2)

end GeneralLinearForms.GodementJacquet.SatakeParameterUniqueness
