import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (IsPrincipalDivisorOf)
namespace VanishingFunctionOnCurve
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L]
theorem deg_sum_single₂ (Z : Finset (HPlace κ L)) (n : ℤ) :
    HDiv.deg (∑ W' ∈ Z, (Finsupp.single W' n : HDiv κ L)) = ∑ W' ∈ Z, n * (W'.deg : ℤ) := by
  induction Z using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, divisor_deg_add₄, ih, divisor_deg_single₃]
theorem exists_function_vanishing_unit_at [IsAlgClosed κ] (hF : IsFunField κ L) (W Winf : HPlace κ L) (Z : Finset (HPlace κ L)) (m : ℕ)
    (hW : W ∉ Z) (hWi : Winf ∉ Z) (hWW : W ≠ Winf) :
    ∃ g : L, (∀ W' : HPlace κ L, W' ≠ Winf → g ∈ W'.1) ∧
      (∀ W' ∈ Z, ∀ s, IsUnif W' s → W'.1.valuation g ≤ W'.1.valuation s ^ (m : ℤ)) ∧ W.1.valuation g = 1 := by
  obtain ⟨g0, -, hRR⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨-, hu, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base κ L hF
  let N : ℤ := 2 * g0 + m * Z.card
  let D : HDiv κ L := Finsupp.single Winf N - ∑ W' ∈ Z, Finsupp.single W' (m : ℤ)
  have hdeg : 2 * (g0 : ℤ) ≤ D.deg := by
    simp only [D, divisor_deg_sub₄, divisor_deg_single₃, deg_sum_single₂, hdeg1, Nat.cast_one, mul_one,
      Finset.sum_const, N]
    simp only [nsmul_eq_mul]
    nlinarith
  obtain ⟨f, E, hfE, hnn, hW0⟩ := hRR D hdeg W
  have hZ : ∀ W', (∑ W'' ∈ Z, (Finsupp.single W'' (m : ℤ) : HDiv κ L)) W' = if W' ∈ Z then (m : ℤ) else 0 := by
    intro W'
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hDW : ∀ W', W' ≠ Winf → D W' = -(if W' ∈ Z then (m : ℤ) else 0) := by
    intro W' h
    simp only [D, Finsupp.coe_sub, Pi.sub_apply, hZ, Finsupp.single_apply, if_neg (Ne.symm h), zero_sub]
  refine ⟨f, fun W' hW' => ?_, fun W' hW' s hs => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hu W'
    have h1 := hnn W'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at h1
    rw [hDW W' hW'] at h1
    rw [← W'.1.valuation_le_one_iff, hfE.2 W' t ht, ← zpow_zero (W'.1.valuation t), valuation_zpow_le_zpow_iff_of_isUnif₂ ht]
    split_ifs at h1 <;> omega
  · have hne : W' ≠ Winf := fun h => hWi (h ▸ hW')
    have h1 := hnn W'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at h1
    rw [hDW W' hne, if_pos hW'] at h1
    rw [hfE.2 W' s hs, valuation_zpow_le_zpow_iff_of_isUnif₂ hs]
    omega
  · obtain ⟨t, ht⟩ := hu W
    simp only [Finsupp.coe_add, Pi.add_apply] at hW0
    rw [hDW W hWW, if_neg hW, neg_zero, add_zero] at hW0
    rw [hfE.2 W t ht, hW0, zpow_zero]
end VanishingFunctionOnCurve
end PadicSections.G.LocalCurveModels
