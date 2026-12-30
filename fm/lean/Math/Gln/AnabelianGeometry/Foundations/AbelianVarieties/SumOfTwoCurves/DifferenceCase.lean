import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SumOfTwoCurvesDifferenceCase.Main : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ → False

theorem sumOfTwoCurvesFirstPart_of_differenceCase (hM : SumOfTwoCurvesDifferenceCase.Main) : SumOfTwoCurvesFirstPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂ hG he
  simp only [Pi.neg_apply] at he
  obtain ⟨hI1, -⟩ := hI n hn
  by_cases h1 : V₁ = P₁
  · subst h1
    refine ⟨rfl, hI1 P₂ V₂ hG.1 ?_⟩
    have e2 : n • (-π P₂) = n • (-π V₂) := by
      have := congrArg (fun x => x - n • π V₁) he
      simpa only [smul_add, add_sub_cancel_left] using this
    simpa only [smul_neg, neg_inj] using e2
  · by_cases h2 : V₂ = P₂
    · subst h2
      exfalso
      apply h1
      have hg : C.IsGenericPointOver (k0 K k Ω) P₁ :=
        generic_place_anti C (fun _ hx => IntermediateField.subset_adjoin K _ (Or.inl hx)) P₁ hG.2
      refine hI1 P₁ V₁ hg ?_
      have := congrArg (fun x => x - n • (-π V₂)) he
      simpa only [smul_add, add_sub_cancel_right] using this
    · exact (hM p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂ hG
        (by simpa only [Pi.neg_apply] using he) h1 h2).elim

end PadicSections.G.Mv
