import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.PlacesAndIntegrality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.V Classical

theorem grdNineBLow_holds : IntegralSubspaceDimensionLowerBound := by
  intro k₁ L _ _ _ p z hset g hg N
  obtain ⟨hac, -, -, -, hff, hztr, -⟩ := hset
  have : IsAlgClosed k₁ := hac
  obtain ⟨⟨D, hD⟩, hD2⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k₁ L hff z hztr
  obtain ⟨-, hdeg⟩ := hD2 D hD
  obtain ⟨-, hunif, -⟩ := PadicSections.V.CBaseT_base k₁ L hff
  set E : HDiv k₁ L := (N : ℤ) • DivisorPolePart₂ D with hE
  obtain ⟨hfin, hle⟩ := hg.1 E
  have hEV : ∀ V, E V = (N : ℤ) * max (-(D V)) 0 := by
    intro V
    simp [hE, DivisorPolePart₂, Finsupp.mapRange_apply]
  refine ⟨LSp E, hfin, fun y hy => ?_, ?_⟩
  · have hyL := inL_of_mem_LSp₂ hy
    have hz0 : z ≠ 0 := by rintro rfl; exact hztr isAlgebraic_zero
    refine ⟨grdNineDInt_holds k₁ L z y (fun V hVc hzV => ?_),
      grdNineDInt_holds k₁ L z⁻¹ _ (fun V hVc hzV => ?_)⟩
    · by_cases hV : V = ⊤
      · rw [hV]; exact ValuationSubring.mem_top _
      let Vp : HPlace k₁ L := ⟨V, hVc, hV⟩
      obtain ⟨t, ht⟩ := hunif Vp
      have h1 := hyL Vp t ht
      have h2 := hD Vp t ht
      have hzle : V.valuation z ≤ 1 := (V.valuation_le_one_iff z).2 hzV
      have hDn : 0 ≤ D Vp := by
        have := (valuation_uniformizer_zpow_le_iff₃ Vp ht (D Vp) 0).1 (by
          show V.valuation t ^ D Vp ≤ V.valuation t ^ (0 : ℤ)
          rw [zpow_zero, ← h2]; exact hzle)
        exact this
      rw [hEV, max_eq_right (by omega), mul_zero, neg_zero, zpow_zero] at h1
      exact (V.valuation_le_one_iff y).1 h1
    · by_cases hV : V = ⊤
      · rw [hV]; exact ValuationSubring.mem_top _
      let Vp : HPlace k₁ L := ⟨V, hVc, hV⟩
      obtain ⟨t, ht⟩ := hunif Vp
      have h1 := hyL Vp t ht
      have h2 : V.valuation z = V.valuation t ^ D Vp := hD Vp t ht
      have hvt0 : V.valuation t ≠ 0 := (zero_lt_valuation_of_isUnif Vp ht).ne'
      have hzle : V.valuation z⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 hzV
      have hDn : D Vp ≤ 0 := by
        have h3 : V.valuation t ^ (-(D Vp)) ≤ V.valuation t ^ (0 : ℤ) := by
          rw [zpow_zero, zpow_neg, ← h2, ← map_inv₀]; exact hzle
        have := (valuation_uniformizer_zpow_le_iff₃ Vp ht (-(D Vp)) 0).1 h3
        omega
      rw [hEV, max_eq_left (by omega)] at h1
      rw [← V.valuation_le_one_iff, map_mul, map_pow, map_inv₀, h2]
      have e1 : ((V.valuation t ^ D Vp)⁻¹) ^ N = V.valuation t ^ (-((N : ℤ) * D Vp)) := by
        rw [← zpow_neg, ← zpow_natCast, ← zpow_mul]; ring_nf
      rw [e1]
      calc V.valuation y * V.valuation t ^ (-((N : ℤ) * D Vp))
          ≤ V.valuation t ^ (-((N : ℤ) * -(D Vp))) * V.valuation t ^ (-((N : ℤ) * D Vp)) :=
            mul_le_mul' h1 le_rfl
        _ = 1 := by rw [← zpow_add₀ hvt0]; ring_nf; exact zpow_zero _
  · have := hle
    rw [hE, divisor_deg_zsmul₅] at this
    rw [← hdeg] at this
    exact this

end G
end PadicSections
