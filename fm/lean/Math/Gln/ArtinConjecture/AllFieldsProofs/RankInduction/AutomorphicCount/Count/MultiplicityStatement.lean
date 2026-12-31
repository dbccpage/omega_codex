import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.DescentStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open scoped Classical UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

def BoundedSupercuspidalMultiplicity : Prop := UIn → ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k]
  (P : CountPlaceData C k) (W : CountWeightData C k) (F : AlgebraicFormSpaceData C k W), IsAdmissiblePlaceData C k P → IsFormSpaceRealisation C k P W F →
  ∃ c : ℕ, ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin C.N)) (r : ℕ) (Ny : Fin r → Submodule ℂ F.M.Y)
    (σ : Fin r → ∀ v : AdelicSymplecticBasics.Pl k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin C.N) v)), iSupIndep Ny →
    (∀ y, IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M (Ny y) (σ y) ∧ UnitaryBaseChange.IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M (Ny y) ∧
      UnitaryBaseChange.ScOn (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) {P.w₁} F.M (Ny y) ∧
      UnitaryBaseChange.IsBaseChangeOfConstituent (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l.a F.M (Ny y) Pi) →
    r ≤ c

def BoundedMultiplicityOfDescent : Prop := Down3cG → BoundedSupercuspidalMultiplicity

end ArtinAllFieldsProofs.EligibleFormCount.Count
