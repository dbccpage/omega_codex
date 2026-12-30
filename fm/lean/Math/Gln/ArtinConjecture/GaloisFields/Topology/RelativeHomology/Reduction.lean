import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.TopDegree
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGalois.ConeIntegralRelativeDegree

theorem join (h1 : IntFun) (h2 : FundAll) (h3 : RelDeg) (h4 : IntDet) : ArtinGalois.RelativeBoundaryRefinement.RelativeBoundaryDecomposition := by
  unfold ArtinGalois.RelativeBoundaryRefinement.RelativeBoundaryDecomposition
  intro K _ _ N X o c D hstd hc hc' hD hcyc hint
  obtain ⟨F, hF, hFs⟩ := h2 K N X o c hstd hc hc'
  obtain ⟨k, P, R, hk, hP, hR, hid⟩ := h3 K N X o c F D hstd hc hc' hF hFs hD hcyc
  have hk0 : ∀ σ ∈ F.support, k (X.tag σ) = 0 := by
    refine h4 K N X o c F k hstd hc hc' hF hk ?_
    intro D₀ hD₀ f hfc hfi hfs
    obtain ⟨I, hIi, hIv, hIc, hIb⟩ := h1 K N X o c hstd hc f hfc hfi hfs
    have e := hid I hIi
    have hP0 : ∑ τ ∈ P.support, (P τ : ℂ) * ∑ j : Fin (Fintype.card X.ι + 1),
        (-1 : ℂ) ^ j.val * I (fun i => τ (j.succAbove i)) = 0 :=
      Finset.sum_eq_zero fun τ hτ => by rw [hIc τ (hP τ hτ).1 (hP τ hτ).2, mul_zero]
    have hR0 : ∑ σ ∈ R.support, (R σ : ℂ) * I σ = 0 :=
      Finset.sum_eq_zero fun σ hσ => by rw [hIb σ (hR σ hσ).1 (hR σ hσ).2.1 (hR σ hσ).2.2, mul_zero]
    have hL : ∑ σ ∈ D.support, (D σ : ℂ) * I σ = 0 := by
      rw [← hint D₀ hD₀ f hfc hfi hfs]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [hIv σ (hD σ hσ).1 (hD σ hσ).2.1]
      push_cast; ring
    rw [hL, hP0, hR0, add_zero, add_zero] at e
    rw [e]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hIv σ (hF.1 σ hσ).1 (hF.1 σ hσ).2]
  refine ⟨P, R, hP, hR, fun f hf => ?_⟩
  rw [hid f hf, Finset.sum_eq_zero (fun σ hσ => by rw [hk0 σ hσ, zero_mul, Int.cast_zero, zero_mul])]

end ArtinGaloisProofs.RelativeBoundarySplit
