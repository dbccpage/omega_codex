import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.BoundaryVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.ScalarExistence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.CoefficientValue
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

variable (C F S P) in
theorem Par.exists_scal (hι : IsPointWithWeightVariable K ι) (nil : IsNilpotent (algebraMap (NormalClosureIntegers K)[X] Λ .X)) : ∃ l c, IsScal C F S P.s P.big ι l c (P.hiIn Λ) := ArtinAllFieldsProofs.AnalyticCoefficientValues.exists_scal (C := C) (F := F) (S := S) (P := P) hι nil

theorem IsScal.coef_over (h : IsScal C F S P.s b ι l c (P.hiIn Λ)) :
    ∃ r, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α, (l * mu F P.s S Λ (algebraMap _ _ ∘ φ) α).Over r r := ArtinAllFieldsProofs.AnalyticCoefficientValues.coef_over h

theorem IsScal.coef_value (h : IsScal C F S P.s b ι l c (P.hiIn Λ)) (hι : IsPointWithWeightVariable K ι) (hb : P.big ≤ b) : ∀ᶠ y in farOn C 𝔈 S P.s b,
    ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α,
      tn F P.s (fun x => ev ι (φ x) y.2) y.1 α = c y.1 * E.val ι (l * mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 := ArtinAllFieldsProofs.AnalyticCoefficientValues.coef_value h hι hb

end ArtinAllFields.EF.An
