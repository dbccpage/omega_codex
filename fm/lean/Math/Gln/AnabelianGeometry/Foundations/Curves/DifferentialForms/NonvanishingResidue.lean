import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.DeterminantPencil

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem MRankL_zero {V : HPlace k F} {rV : KaehlerDifferential k F →ₗ[k] k}
    (hr : IsResidueMapAt V rV) {D : HDiv k F} (hD : D V = 0) {u : F} (hu : u ∈ LSp D)
    {x : KaehlerDifferential k F} (hx : FormIn 0 x) : rV (u • x) = 0 := by
  obtain ⟨t, φ, hE, hres⟩ := hr
  obtain ⟨h, hxh, hv⟩ := hx V t hE.1
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv
  unfold LSp at hu
  induction hu using Submodule.span_induction with
  | mem f hf =>
    have hf1 : V.1.valuation f ≤ 1 := by
      have := hf V t hE.1
      rwa [hD, neg_zero, zpow_zero] at this
    rw [hxh, smul_smul, hres, hE.2.1]
    have hreg : ∀ m : ℤ, m < 0 → (φ (f * h)).coeff m = 0 :=
      (hE.2.2 (f * h)).1 (by rw [map_mul]; exact mul_le_one' hf1 hv)
    rw [laurentResidueMulDeriv_eq_coeff_mul_coeff _ _ (fun m hm => hreg m (by omega)) (fun m hm => ?_), hreg (-1) (by norm_num),
      mul_zero]
    simp [LaurentSeriesX, hm.ne]
  | zero => simp
  | add f g _ _ hf hg => rw [add_smul, map_add, hf, hg, add_zero]
  | smul c f _ hf => rw [smul_assoc, map_smul, hf, smul_zero]

theorem MRankL_ne {b : HPlace k F} {rb : KaehlerDifferential k F →ₗ[k] k}
    (hr : IsResidueMapAt b rb) {ω : KaehlerDifferential k F} (hω : FormIn 0 ω)
    (hn : ¬ FormIn (-Finsupp.single b 1) ω) {u : F}
    (hu1 : ∀ t, IsUnif b t → b.1.valuation u ≤ b.1.valuation t ^ (-1 : ℤ))
    (hu2 : 1 < b.1.valuation u) : rb (u • ω) ≠ 0 := by
  obtain ⟨t, φ, hE, hres⟩ := hr
  have hn' : ∃ t', IsUnif b t' ∧ ∀ h : F, ω = h • dd (k := k) t' →
      b.1.valuation t' < b.1.valuation h := by
    unfold FormIn at hn
    push Not at hn
    obtain ⟨V, t', ht', hall⟩ := hn
    by_cases hV : V = b
    · subst hV
      refine ⟨t', ht', fun h hh => ?_⟩
      have := hall h hh
      simpa using this
    · exfalso
      obtain ⟨h, hh, hv⟩ := hω V t' ht'
      have := hall h hh
      have e : (-(Finsupp.single b (1 : ℤ))) V = 0 := by simp [Finsupp.single_apply, Ne.symm hV]
      rw [e, neg_zero, zpow_zero] at this
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv
      exact absurd hv (not_le.2 this)
  obtain ⟨t', ht', hall⟩ := hn'
  obtain ⟨h', hh', hv'⟩ := hω b t' ht'
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv'
  have hlt := hall h' hh'
  have hunit : b.1.valuation h' = 1 := by
    refine le_antisymm hv' ?_
    by_contra hc
    push Not at hc
    exact absurd (ht'.2 h' hc) (not_le.2 hlt)
  rw [hh', smul_smul, hres]
  have hvt0 : b.1.valuation t ≠ 0 := Voc_unif_ne_zero b hE.1
  have hA : ∀ m : ℤ, m < -1 → (φ (u * h')).coeff m = 0 :=
    (valuation_le_zpow_iff_coeff_eq_zero₂ hE (u * h') (-1)).1 (by rw [map_mul, hunit, mul_one]; exact hu1 t hE.1)
  have hA1 : (φ (u * h')).coeff (-1) ≠ 0 := by
    intro h0
    have := (valuation_le_zpow_iff_coeff_eq_zero₂ hE (u * h') 0).2 (fun m hm => by
      rcases lt_or_eq_of_le (show m ≤ -1 by omega) with h | h
      · exact hA m h
      · rw [h]; exact h0)
    rw [map_mul, hunit, mul_one, zpow_zero] at this
    exact absurd this (not_le.2 hu2)
  have htt' : b.1.valuation t' ≤ b.1.valuation t := hE.1.2 t' ht'.1
  have ht't : b.1.valuation t ≤ b.1.valuation t' := ht'.2 t hE.1.1
  have hB : ∀ m : ℤ, m < 1 → (φ t').coeff m = 0 :=
    (valuation_le_zpow_iff_coeff_eq_zero₂ hE t' 1).1 (by rw [zpow_one]; exact htt')
  have hB1 : (φ t').coeff 1 ≠ 0 := by
    intro h0
    have := (valuation_le_zpow_iff_coeff_eq_zero₂ hE t' 2).2 (fun m hm => by
      rcases lt_or_eq_of_le (show m ≤ 1 by omega) with h | h
      · exact hB m h
      · rw [h]; exact h0)
    have h2 : b.1.valuation t ^ (2 : ℤ) < b.1.valuation t := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_two]
      have hpos : 0 < b.1.valuation t := zero_lt_iff.2 hvt0
      calc b.1.valuation t * b.1.valuation t < 1 * b.1.valuation t :=
            mul_lt_mul_of_pos_right hE.1.1 hpos
        _ = b.1.valuation t := one_mul _
    exact lt_irrefl _ (lt_of_le_of_lt (ht't.trans this) h2)
  rw [laurentResidueMulDeriv_eq_coeff_mul_coeff _ _ hA hB]
  exact mul_ne_zero hB1 hA1

end

end G
end PadicSections
