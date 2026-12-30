import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.DistinctDiscs
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem exists_val_one_val_zero_of_ne {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsFunField K F)
    (W1 W2 : HPlace K F) (hne : W1 ≠ W2) : ∃ g : F, Val W1 g 1 ∧ Val W2 g 0 := by
  obtain ⟨gg, -, hbpf⟩ := riemannRoch_exists_section_basePointFree (K := K) (F := F) hF
  obtain ⟨-, hu, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  set D : HDiv K F := Finsupp.single W2 ((2 * gg + 1 : ℕ) : ℤ) - Finsupp.single W1 1 with hD
  have hdD : 2 * (gg : ℤ) ≤ D.deg := by
    rw [hD, divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, hdeg, hdeg]; push_cast; linarith
  obtain ⟨f, E, hfE, hpos, hW2⟩ := hbpf D hdD W2
  have hD1 : D W1 = -1 := by
    rw [hD, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]; ring
  have hD2 : D W2 = ((2 * gg + 1 : ℕ) : ℤ) := by
    rw [hD, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne), sub_zero]
  have hE1 : 1 ≤ E W1 := by have := hpos W1; rw [Finsupp.add_apply, hD1] at this; simp at this; linarith
  have hE2 : E W2 < 0 := by rw [Finsupp.add_apply, hD2] at hW2; push_cast at hW2; linarith
  obtain ⟨t1, ht1⟩ := hu W1
  obtain ⟨t2, ht2⟩ := hu W2
  have hv1 : W1.1.valuation f < 1 := by
    rw [hfE.2 W1 t1 ht1]
    calc W1.1.valuation t1 ^ E W1 ≤ W1.1.valuation t1 ^ (1 : ℤ) := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht1 _ _).2 hE1
      _ < 1 := by rw [zpow_one]; exact ht1.1
  have hv2 : 1 < W2.1.valuation f := by
    rw [hfE.2 W2 t2 ht2]
    have h := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht2 (E W2) (0 : ℤ)).not.2 (by omega)
    rw [not_le, zpow_zero] at h
    exact h
  have hv21 : W2.1.valuation (1 + f) = W2.1.valuation f := by
    rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hv2)]
  have h1f : 1 + f ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv21; rw [← hv21] at hv2; exact not_lt_zero hv2
  have hv11 : W1.1.valuation (1 + f) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hv1), map_one]
  refine ⟨(1 + f)⁻¹, ?_, ?_⟩
  · show W1.1.valuation ((1 + f)⁻¹ - algebraMap K F 1) < 1
    rw [map_one, show (1 + f)⁻¹ - 1 = -f * (1 + f)⁻¹ by field_simp; ring, map_mul, Valuation.map_neg, map_inv₀, hv11,
      inv_one, mul_one]
    exact hv1
  · show W2.1.valuation ((1 + f)⁻¹ - algebraMap K F 0) < 1
    rw [map_zero, sub_zero, map_inv₀, hv21]
    exact inv_lt_one_of_one_lt₀ hv2
end PadicSections.G.LocalCurveModels
