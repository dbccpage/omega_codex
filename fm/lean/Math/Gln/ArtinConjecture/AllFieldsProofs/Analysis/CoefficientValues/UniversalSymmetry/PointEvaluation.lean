import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem point_hom (hι : IsPointWithWeightVariable K ι) (δ : Chars G ℂ_[p]) :
    ∃ j : Iwasawa Λ G →+* A, (∀ z, j z = ev ι z δ) ∧ (∃ M : ℝ, ∀ z, ‖j z‖ ≤ M) ∧
      ∀ a : NormalClosureIntegers K, j (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p) := by
  obtain ⟨M, hM⟩ := hι.point.bdd
  refine ⟨hι.point.evHom δ, fun z => rfl, ⟨M, fun z => norm_ev_le hM z δ⟩, fun a => ?_⟩
  have h : algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (Polynomial.C a) =
      algebraMap Λ (Iwasawa Λ G) (algebraMap (NormalClosureIntegers K)[X] Λ (Polynomial.C a)) := rfl
  rw [IsPoint.evHom_apply, h, ev_algebraMap, hι.ok]

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
