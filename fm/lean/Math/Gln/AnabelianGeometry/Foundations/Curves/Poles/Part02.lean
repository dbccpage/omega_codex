import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PoleCount
import Gln.AnabelianGeometry.Foundations.Curves.Poles.UnitIdeal
import Gln.AnabelianGeometry.Foundations.Curves.Poles.BivariateExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PolynomialRelationStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial Polynomial.Bivariate

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem functionDegree_pos_of_not_isAlgebraic {g : ℤ} (hK : IsAlgClosed K) (hF : IsFunField K F) (hG : IsGenus K F g)
    {f : F} (hf : ¬ IsAlgebraic K f) : 0 < functionDegree₂ K F f := by
  have := hK
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨E, hE⟩ := hdiv f (ne_zero_of_not_isAlgebraic hf)
  have key := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F g) hK hF hG hunif hdeg hL0 hf hE
  obtain ⟨V, hV⟩ := exists_pole_of_not_isAlgebraic hL0 hf
  obtain ⟨t, ht⟩ := hunif V
  have hEV : E V < 0 := by
    have := (mem_place_iff_divisor_nonneg₂ hE V ht).not.1
      (fun hm => not_le.2 hV ((V.1.valuation_le_one_iff _).2 hm))
    omega
  have hpt := effective_divisor_apply_le_deg hdeg (D := poleDiv E)
    (fun W => by rw [poleDiv_apply₂]; exact le_max_left _ _) V
  rw [poleDiv_apply₂] at hpt
  omega

theorem exists_inv_relation_of_const_left {a b : F} (N : ℕ) {l : K} (hl : l ≠ 0) (hal : a = algebraMap K F l) :
    ∃ c : ℕ × ℕ → K, c (0, 0) ≠ 0 ∧
      ∑ q ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
        algebraMap K F (c q) * a⁻¹ ^ q.1 * b⁻¹ ^ q.2 = 0 := by
  refine bivariateCoefficient_fin N (C (C l⁻¹) - X) ?_ ?_ ?_ ?_
  · rw [map_sub, aevalAeval_C, aeval_C, aevalAeval_Y, hal, map_inv₀, sub_self]
  · simp only [map_sub, constantCoeff_apply, coeff_C_zero, coeff_X_zero, sub_zero]
    exact inv_ne_zero hl
  · refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_C, natDegree_X]; omega
  · intro i
    rw [coeff_sub]
    refine (natDegree_sub_le _ _).trans ?_
    rw [coeff_C, coeff_X]
    split_ifs <;> simp

theorem exists_inv_relation_of_const_right {a b : F} (N : ℕ) {m : K} (hm : m ≠ 0) (hbm : b = algebraMap K F m) :
    ∃ c : ℕ × ℕ → K, c (0, 0) ≠ 0 ∧
      ∑ q ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
        algebraMap K F (c q) * a⁻¹ ^ q.1 * b⁻¹ ^ q.2 = 0 := by
  refine bivariateCoefficient_fin N (C (C m⁻¹ - X)) ?_ ?_ ?_ ?_
  · rw [aevalAeval_C, map_sub, aeval_C, aeval_X, hbm, map_inv₀, sub_self]
  · simp only [map_sub, constantCoeff_apply, coeff_C_zero, coeff_X_zero, sub_zero]
    exact inv_ne_zero hm
  · rw [natDegree_C]; omega
  · intro i
    rw [coeff_C]
    split_ifs
    · refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_C, natDegree_X]; omega
    · simp

theorem relation_hypothesis_of_boundedBivariateRelation (hCore : BoundedBivariateRelation) (g : ℤ) : HypRel g := by
  intro K F _ _ _ hK hF hG a b N ha hb hda hdb hcp
  by_cases haa : IsAlgebraic K a
  · obtain ⟨l, hl⟩ := hF.2.2 a haa
    exact exists_inv_relation_of_const_left N (l := l) (fun h => ha (by rw [← hl, h, map_zero])) hl.symm
  by_cases hba : IsAlgebraic K b
  · obtain ⟨m, hm⟩ := hF.2.2 b hba
    exact exists_inv_relation_of_const_right N (m := m) (fun h => hb (by rw [← hm, h, map_zero])) hm.symm
  have hu : Transcendental K a⁻¹ := fun h => haa (IsAlgebraic.inv_iff.1 h)
  have hv : Transcendental K b⁻¹ := fun h => hba (IsAlgebraic.inv_iff.1 h)
  have hpu : 0 < functionDegree₂ K F a⁻¹ := by rw [fdeg_inv]; exact functionDegree_pos_of_not_isAlgebraic hK hF hG haa
  have hpv : 0 < functionDegree₂ K F b⁻¹ := by rw [fdeg_inv]; exact functionDegree_pos_of_not_isAlgebraic hK hF hG hba
  have hfu : FiniteDimensional (IntermediateField.adjoin K {a⁻¹}) F :=
    Module.finite_of_finrank_pos hpu
  have hfv : FiniteDimensional (IntermediateField.adjoin K {b⁻¹}) F :=
    Module.finite_of_finrank_pos hpv
  obtain ⟨p, hp0, hpev, hpdeg, hpdvd⟩ := hCore K F b⁻¹ a⁻¹ hv hfv
  obtain ⟨p', hp'0, hp'ev, hp'deg, -⟩ := hCore K F a⁻¹ b⁻¹ hu hfu
  have hdv : p ∣ swap p' := hpdvd _ (by rw [aevalAeval_swap]; exact hp'ev)
  have hdv' : swap p ∣ p' := by
    have := map_dvd (swap (R := K)) hdv
    rwa [swap_swap_apply] at this
  have hsd := natDegree_le_of_dvd hdv' hp'0
  have hfa : functionDegree₂ K F a⁻¹ ≤ N := by rw [fdeg_inv]; exact hda
  have hfb : functionDegree₂ K F b⁻¹ ≤ N := by rw [fdeg_inv]; exact hdb
  change p'.natDegree ≤ functionDegree₂ K F a⁻¹ at hp'deg
  change p.natDegree ≤ functionDegree₂ K F b⁻¹ at hpdeg
  obtain ⟨q, hq, hq1⟩ := one_mem_ideal_inv_of_no_common_pole ha hb hcp
  have hcc : constantCoeff (constantCoeff p) ≠ 0 := by
    intro h0
    have h := map_dvd ((constantCoeff (R := K)).comp (constantCoeff (R := K[X]))) (hpdvd q hq)
    simp only [RingHom.comp_apply, h0, hq1, zero_dvd_iff] at h
    exact one_ne_zero h
  exact bivariateCoefficient_fin N p hpev hcc (by omega) (fun i => by have := natDegree_coeff_le_natDegree_swap p i; omega)

end UltralimitFunctionField
end G
end PadicSections
