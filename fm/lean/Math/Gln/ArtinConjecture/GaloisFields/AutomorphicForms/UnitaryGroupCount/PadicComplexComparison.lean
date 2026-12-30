import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicComplexCount
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

theorem core_of (hAC : AbstractCountForForms) (hSC : SpecCP) (hA : AbsCount) (hC : PadicCoefficientSystem) (hD : SplitPlaceEmbeddingProperties) (hT : LocalTypeProperties) (hH : HeckeP)
    (hS : TypedFormsSpannedByConstituents) : Core := by
  unfold Core ForallHyperspecialFrames
  intro k _ _ B _ _ _ _ _ N C S A F l hU hO h1 hDat hHyp p b κ f _ ι w₀ w₁ π₀ σ₀ hN hκ ha hp h0 h0' hq h1' h01 h01'
    htor hcst hsph
  obtain ⟨d, Λ, hΛ1, hΛ2, hΛ3, hΛ4, hΛ5⟩ := hT k B N C S A F l hU hO h1 hDat hHyp π₀ σ₀ hcst hsph
  have hx : Ctx k B N C S A F l p b κ f ι w₀ w₁ π₀ σ₀ d Λ :=
    ⟨hU, hO, h1, hDat, hHyp, hN, hκ, ha, hp, h0, h0', hq, h1', h01, h01', htor, hcst, hsph, hΛ1, hΛ2, hΛ3, hΛ4, hΛ5⟩
  have h₁ : w₁ ∉ S := (hp w₁ h1').2
  refine ⟨d, Λ, h₁, hΛ1, fun m m' θ hm hmm hθ hθ' => ?_⟩
  obtain ⟨hfin, hcount⟩ := hAC k B N C S A F l p b κ f ι w₀ w₁ π₀ σ₀ d Λ hA hC hD hH hS hx h₁ m m' θ hm hmm hθ hθ'
  obtain ⟨I, hI, r, π, σ, hind, hy, hle⟩ := hSC k B N C S A F l p b κ f ι w₀ w₁ π₀ σ₀ d Λ hH hS hx h₁ m m' θ hm hmm
    hθ hθ' hfin
  exact ⟨r, π, σ, hind, hy, (hcount I hI).trans hle⟩

end ArtinGaloisProofs.UnitaryCountDimensionReduction
