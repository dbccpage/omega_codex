import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.BoundaryVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UnitMeasures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.SymmetryScalarChange
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem sym_coef_univ (hι : IsPointWithWeightVariable K ι) (hS : S.IsUniv) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn C 𝔈 S P.s P.big, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α β γ,
      E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
          mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 * tn F P.s (fun x => ev ι (P.hiIn (Iwasawa Λ G) x) y.2) y.1 γ =
        E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
          mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (Iwasawa Λ G)) γ) y.2 * tn F P.s (fun x => ev ι (φ x) y.2) y.1 α := by
  filter_upwards [far_character_padicComplex (C := C) hS (sym_core (A := A) hι hS H)] with y ⟨δ, e, k⟩ φ hφ α β γ
  simp only [val_eq_val_padicComplex (ι := ι) e, ev_eq_ev_padicComplex (ι := ι) e]
  exact k φ hφ α β γ

end ArtinAllFieldsProofs.AnalyticCoefficientValues
