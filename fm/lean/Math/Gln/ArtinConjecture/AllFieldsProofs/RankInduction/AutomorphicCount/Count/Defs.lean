import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryGroup
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open scoped Classical UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section data
variable {p : ℕ} [Fact p.Prime]

structure CountPlaceData (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] where
  unr : UnitaryLift.Unr k
  so : SimpleTraceFormula.Soft k (2 * C.b + 1)
  g₁ : 𝔾 p
  w₁ : AdelicSymplecticBasics.Pl k
  W₀ : Finset (AdelicSymplecticBasics.Pl k)

structure IsAdmissiblePlaceData (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (P : CountPlaceData C k) : Prop where
  g₁ : P.g₁ ∈ C.B.LimitFieldOfE ∧ C.Moves P.g₁
  w₁ : IsPlaceInducedBy C k P.g₁ P.w₁
  W₀ : ∀ v, v ∈ P.W₀ ↔ ∃ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 ∧ IsPlaceInducedBy C k g v
  pw : ∀ v : AdelicSymplecticBasics.Pl k, (p : 𝓞 k) ∈ v.asIdeal →
    UnitaryLift.cP v ≠ v ∧ (SymplecticTransfer.qv v : ℝ) = (p : ℝ) ^ 2 ∧ ∃ ζ : AdelicSymplecticBasics.Fv k v, IsPrimitiveRoot ζ p
  unit : ∃ a : k, a * IsCMField.complexConj k a = p ∧ ∀ v : AdelicSymplecticBasics.Pl k, (p : 𝓞 k) ∉ v.asIdeal → Valued.v (a : AdelicSymplecticBasics.Fv k v) = 1
  pw₁ : (p : 𝓞 k) ∈ P.w₁.asIdeal
  w₁W : P.w₁ ∉ P.W₀ ∧ UnitaryLift.cP P.w₁ ∉ P.W₀
  W₀p : ∀ v ∈ P.W₀, (p : 𝓞 k) ∈ v.asIdeal ∧ UnitaryLift.cP v ∉ P.W₀
  tors : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ (2 * C.b + 1) 2, IsOfFinOrder g → g = 1

structure CountWeightData (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] where
  l : UnitaryBaseChange.AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b)
  Tower₅ : ArtinGalois.FieldTowers.Tower2 k

structure IsAdmissibleWeightData (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (P : CountPlaceData C k) (W : CountWeightData C k) : Prop where
  tw : IsWeightedTowerOfRank C k w ι W.Tower₅ P.g₁
  sd : W.Tower₅.Sd = {P.w₁, UnitaryLift.cP P.w₁}
  lw : ∀ τ, W.Tower₅.l τ = Finset.univ.val.map fun j : Fin (2 * C.b + 1) => -(W.l.a τ j + ((C.b : ℤ) - j.val))
  cong : ∀ τ (j : Fin (2 * C.b + 1)), ((p : ℤ) ^ 2 - 1) ∣ W.l.a τ j + ((C.b : ℤ) - j.val)
  w0 : ∀ τ (j : Fin (2 * C.b + 1)), LiesOverPlaceIn ι P.W₀ τ → W.l.a τ j = ((C.κ : ℤ) - 1) * ((C.b : ℤ) - j.val)

structure AlgebraicFormSpaceData (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (W : CountWeightData C k) where
  M : AutomorphicComparison.Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k))
  i : M.Y →ₗ[ℂ] (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) → (∀ j, Fin (W.l.d j)) → ℂ)

structure IsFormSpaceRealisation (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (P : CountPlaceData C k) (W : CountWeightData C k)
    (F : AlgebraicFormSpaceData C k W) : Prop where
  af : UnitaryBaseChange.IsAlgebraicAutomorphicSpace W.l F.M F.i
  hm : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable F.M
  tr : ∀ c, UnitaryBaseChange.Case (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) c →
    UnitaryBaseChange.TrG (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l c F.M 1

def FamilyP (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ) : Prop :=
  ∃ (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p), IsWeightedTowerOfRank C k w ι Tw g₁ ∧ ∃ Q : ℝ, 0 < Q ∧ (∀ e : ℕ, Tw.T e = Q ^ e * Q ^ e) ∧
    ∃ (c C₀ : ℕ) (C' : ℝ), 0 < C' ∧ ∀ᶠ e in Filter.atTop, 2 ≤ e ∧
      ∃ (ι' : Type) (_ : Fintype ι') (t : ι' → Tw.Dat) (m : ι' → ℕ),
        (∀ y, ∃ f, Good C k w ι Tw g₁ e (t y) f) ∧ (∀ y₀, (Finset.univ.filter fun y => t y = t y₀).card ≤ c) ∧
        Q ^ (C.N ^ 2 * (e - 2)) ≤ (C₀ : ℝ) * ((∑ y, m y : ℕ) : ℝ) ∧
        ∀ y, (m y : ℝ) ≤ C' * Q ^ ((e : ℝ) * (C.N : ℝ) * ((C.N : ℝ) - 1) / 2)
end data

def UIn : Prop := UnitaryBaseChange.AbstractAscent ∧ UnitaryBaseChange.AbstractDescentMultiplicity ∧ UnitaryBaseChange.LocalGlobalInputs₂ ∧ UnitaryBaseChange.UnitsCuspidalMultiplicityBound ∧ UnitaryBaseChange.DefiniteGroupTraceIdentity ∧ UnitaryBaseChange.TwistedTraceIdentity ∧ UnitaryBaseChange.Count

def PlacesY : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k],
  IsGround C k → p - 1 ∣ 2 * C.b → p < C.N → ∃ P : CountPlaceData C k, IsAdmissiblePlaceData C k P

def TowerY : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ)
  (ι : PadicAlgCl p ≃+* ℂ) (P : CountPlaceData C k), IsGround C k → p - 1 ∣ 2 * C.b → p < C.N → 2 * (p ^ 2 - 1) ∣ w →
  IsAdmissiblePlaceData C k P → ∃ W : CountWeightData C k, IsAdmissibleWeightData C k w ι P W

def FormsY : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k]
  (P : CountPlaceData C k) (W : CountWeightData C k), ∃ F : AlgebraicFormSpaceData C k W, IsFormSpaceRealisation C k P W F
def FormsH : Prop := UnitaryBaseChange.DefiniteGroupTraceIdentity → FormsY

def TransferY : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ)
  (ι : PadicAlgCl p ≃+* ℂ) (P : CountPlaceData C k) (W : CountWeightData C k) (F : AlgebraicFormSpaceData C k W), IsAdmissiblePlaceData C k P → IsAdmissibleWeightData C k w ι P W →
  IsFormSpaceRealisation C k P W F →
  ∀ (e : ℕ) (ϖ : (LocalCorrespondence.lf P.w₁).Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf P.w₁)) ℂ)
    (β : Matrix (Fin C.N) (Fin C.N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf P.w₁))) (θ : AutomorphicComparison.GLv (Fin C.N) P.w₁ → ℂ) (N : Submodule ℂ F.M.Y)
    (σ : ∀ v : AdelicSymplecticBasics.Pl k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin C.N) v)),
    3 ≤ e → RamanujanSelberg.Unif P.w₁ ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly →
    (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N (e - 1), ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N (e - 1), θ (g * h) = θ g * θ h) →
    (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N e, θ g = 1) →
    (∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf P.w₁) C.N, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β σ' = ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (ArtinGalois.GL.localGeneralLinearRep σ')) →
    IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M N σ → UnitaryBaseChange.IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M N →
    ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (σ P.w₁) ≠ 0 →
    (∀ v, UnitaryLift.cP v ≠ v → v ≠ P.w₁ → v ≠ UnitaryLift.cP P.w₁ → (σ v).Sph) →
    ∃ (φ : RamanujanSelberg.G k C.N → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf P.w₁) C.N) (t : RamanujanSelberg.Pl k → Multiset ℂ)
      (Pi : AutomorphicRepresentationsGL.Cusp k (Fin C.N)),
      let f : RamanujanSelberg.Form k := ⟨C.N, Nat.succ_pos _, φ, hφ⟩
      UnitaryBaseChange.IsBaseChangeOfConstituent (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l.a F.M N Pi ∧ UnitaryBaseChange.ScOn (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) {P.w₁} F.M N ∧
      ArtinGalois.Aut.Polarised f ∧ ArtinGalois.Aut.Sph φ ∧ ArtinGalois.FieldTowers.HasWeight W.Tower₅.l f ∧ ArtinGalois.Aut.Loc P.w₁ φ σ' ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGalois.GL.localGeneralLinearRep σ') (σ P.w₁) ∧ ArtinGalois.FieldTowers.Elliptic e P.w₁ f ∧ ArtinGalois.FieldTowers.Elliptic e (UnitaryLift.cP P.w₁) f ∧
      ∀ v, v ∉ W.Tower₅.S → RamanujanSelberg.Sat v φ (t v) ∧ (Pi.loc v).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc v) = t v ∧ (UnitaryLift.cP v ≠ v → t v = AutomorphicTensorProduct.sat (σ v))
def TransferH : Prop := UIn → ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence → ArtinGalois.EllipticPrimeRank.E1 → TransferY

def GroupY : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ)
  (ι : PadicAlgCl p ≃+* ℂ) (P : CountPlaceData C k) (W : CountWeightData C k) (F : AlgebraicFormSpaceData C k W), IsAdmissiblePlaceData C k P → IsAdmissibleWeightData C k w ι P W →
  IsFormSpaceRealisation C k P W F →
  ∃ c : ℕ, ∀ (r : ℕ) (Ny : Fin r → Submodule ℂ F.M.Y) (σ : Fin r → ∀ v : AdelicSymplecticBasics.Pl k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin C.N) v))
    (Pi : Fin r → AutomorphicRepresentationsGL.Cusp k (Fin C.N)), iSupIndep Ny →
    (∀ y, IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M (Ny y) (σ y) ∧ UnitaryBaseChange.IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M (Ny y) ∧
      UnitaryBaseChange.ScOn (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) {P.w₁} F.M (Ny y) ∧ UnitaryBaseChange.IsBaseChangeOfConstituent (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l.a F.M (Ny y) (Pi y)) →
    ∀ y₀, (Finset.univ.filter fun y => ∀ v, v ∉ W.Tower₅.S → AutomorphicTensorProduct.sat ((Pi y).loc v) = AutomorphicTensorProduct.sat ((Pi y₀).loc v)).card ≤ c
def GroupH : Prop := UIn → GroupY

def SatakeParameterCongruence : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ)
  (ι : PadicAlgCl p ≃+* ℂ) (P : CountPlaceData C k) (W : CountWeightData C k), IsAdmissiblePlaceData C k P → IsAdmissibleWeightData C k w ι P W →
  ∀ (σ₀ σ : ∀ v : AdelicSymplecticBasics.Pl k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin C.N) v)) (φ : RamanujanSelberg.G k C.N → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ)
    (t : RamanujanSelberg.Pl k → Multiset ℂ),
    (∀ v, UnitaryLift.cP v ≠ v → (p : 𝓞 k) ∉ v.asIdeal → ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ₀ v)).esymm j - (trivialSatakeParameters C.b v).esymm j)‖ < 1) →
    (∀ v ∈ P.W₀, ∀ f : ℕ, (SymplecticTransfer.qv v : ℝ) = (p : ℝ) ^ f → ∀ j, 0 < j → j < C.N →
      ‖(p : PadicAlgCl p) ^ (f * (C.κ * j * (C.N - j) / 2)) * ι.symm (((AutomorphicTensorProduct.sat (σ₀ v)).map (·⁻¹)).esymm j)‖ = 1) →
    (∀ v, UnitaryLift.cP v ≠ v → v ≠ P.w₁ → v ≠ UnitaryLift.cP P.w₁ → (σ v).Sph ∧ ((p : 𝓞 k) ∉ v.asIdeal →
      ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ v)).esymm j - (AutomorphicTensorProduct.sat (σ₀ v)).esymm j)‖ < 1)) →
    (∀ v ∈ P.W₀, ∀ f : ℕ, (SymplecticTransfer.qv v : ℝ) = (p : ℝ) ^ f → ∀ j ≤ C.N,
      ‖(p : PadicAlgCl p) ^ (f * (C.κ * j * (C.N - j) / 2)) *
        ι.symm (((AutomorphicTensorProduct.sat (σ v)).map (·⁻¹)).esymm j - ((AutomorphicTensorProduct.sat (σ₀ v)).map (·⁻¹)).esymm j)‖ < 1) →
    (∀ v, v ∉ W.Tower₅.S → RamanujanSelberg.Sat v φ (t v) ∧ (UnitaryLift.cP v ≠ v → t v = AutomorphicTensorProduct.sat (σ v))) →
    Cong C k ι W.Tower₅ ⟨C.N, Nat.succ_pos _, φ, hφ⟩
def SatakeCongruenceOfAutomorphy : Prop := ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence → SatakeParameterCongruence

def FamilyY : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ)
  (ι : PadicAlgCl p ≃+* ℂ), IsGround C k → p - 1 ∣ 2 * C.b → p < C.N → 2 * (p ^ 2 - 1) ∣ w → FamilyP C k w ι
def FamilyH : Prop := Lem2 → DefiniteUnitaryFormCount → ArtinGalois.GL.Theta → ArtinGalois.EllipticPrimeRank.E1 → ArtinGalois.AutomorphyLiftingGlobalData.EllipticIsSupercuspidal → PlacesY → TowerY → FormsY → TransferY →
  GroupY → SatakeParameterCongruence → FamilyY

def CountOfH : Prop := ArtinGalois.AutomorphyLiftingGlobalData.FloorFin → ∀ (p : ℕ) [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k]
  [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ), FamilyP C k w ι → CountGoodP C k w ι

end ArtinAllFieldsProofs.EligibleFormCount.Count
