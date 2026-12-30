import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Defs
section
open NumberField Matrix MeasureTheory Filter
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymmetricPowerDeduction SymmetricPowerDeduction.Loc WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
def principalSeriesSp {F : Type} [Field F] [NumberField F] {n : ℕ} (v : AdelicSymplecticBasics.Pl F) (χ : Fin n → (Fv F v)ˣ →* ℂˣ) :
    Set (Sp n (Fv F v) → ℂ) := {f | FSmooth f ∧ ∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ (t : Fin n → (Fv F v)ˣ) g,
  f (mS (dg t) * u * g) = (∏ i, (χ i (t i) : ℂ) * (‖(t i).val‖ : ℂ) ^ (n - i)) * f g}
def liftCharsSpToGL {A : Type} [Group A] {n : ℕ} (χ : Fin n → A →* ℂˣ) (i : Fin (2 * n + 1)) : A →* ℂˣ :=
  if h : (i : ℕ) < n then χ ⟨i, h⟩ else if h' : n < (i : ℕ) then (χ ⟨2 * n - i, by omega⟩)⁻¹ else 1
def GammaEqPrincipalSeriesRank (n : ℕ) : Prop := ∀ (x : Pt) (ψ : AddChar x.K Circle) (χ : Fin n → x.Kˣ →* ℂˣ)
  (𝒲 : Submodule ℂ (Sp n x.K → ℂ)) (Pi : Rp (GLv (Fin (2 * n + 1)) x.v)), GoodPsi x ψ → (∀ i, Continuous (χ i)) →
  IsWhittakerModel₂ ψ 𝒲 → SubFn (principalSeriesSp x.v χ) 𝒲 → Pi.Good → AutomorphicRepresentationsGL.Generic Pi ψ →
  IsSubquotientRep (ParabolicInducedSpace (borel (2 * n + 1)) (borelBlockCharacter x (liftCharsSpToGL χ)) 0) Pi → GamEq_ 1 ψ 𝒲 Pi
def GammaEqPrincipalSeries : Prop := ∀ n, 0 < n → GammaEqPrincipalSeriesRank n
end LocalCoefficients
end
end
section
open NumberField Matrix MeasureTheory Filter
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymmetricPowerDeduction SymmetricPowerDeduction.Loc WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
def PsUnr : Prop := ∀ (x : Pt) (n : ℕ) (χ : Fin n → x.Kˣ →* ℂˣ) (t : Fin n → ℂˣ), (∀ i, IsUnramifiedQuasiCharacter x (χ i)) →
  (∀ i, χ i (unif x.v) = t i) → principalSeriesSp x.v χ = unramifiedPrincipalSeries x.v t
def GammaEqAnyChar : Prop := ∀ (x : Pt) (n : ℕ) (ψ : AddChar x.K Circle) 𝒲 t (Pi : Rp (GLv (Fin (2 * n + 1)) x.v)) α, 0 < n →
  GoodPsi x ψ → IsWhittakerModel₂ ψ 𝒲 → SubFn (unramifiedPrincipalSeries (n := n) x.v t) 𝒲 → Pi.Good → HeckeM Pi α → ms α = Finset.univ.val.map (soEig t) →
  AutomorphicRepresentationsGL.Generic Pi ψ → GamEq_ 1 ψ 𝒲 Pi
def GamSt : Prop := ∀ (x : Pt) (ψ : AddChar x.K Circle) 𝒲 (Pi : Rp (GLv (Fin (2 * 1 + 1)) x.v)), GoodPsi x ψ → IsWhittakerModel₂ ψ 𝒲 →
  SubFn (principalSeriesSp x.v fun _ : Fin 1 => E.om x 1) 𝒲 → IsSeg (chr x 1) 2 Pi → GamEq_ 1 ψ 𝒲 Pi
def PsInd : Prop := ∀ (x : Pt) (n : ℕ) (ψ : AddChar x.K Circle) (D : SymplecticLeviDatum x.v n) (r : ℤ → ℝ) (η : Fin n → x.Kˣ →* ℂˣ) ρ 𝒲,
  D.lam = borelCocharacter n → (∀ i a y, (D.δ (D.lam i)).π a y = (η i (GeneralLinearGroup.det a) : ℂ) • y) → HasWhittakerModel ψ ρ 𝒲 →
  EmbedsInFunctionSpace (D.Ind r) ρ → SubFn (principalSeriesSp x.v fun i => η i * E.om x (r (D.lam i))) 𝒲
def GamInd : Prop := ∀ (x : Pt) (n : ℕ) (ψ : AddChar x.K Circle) (D : SymplecticLeviDatum x.v n) (r : ℤ → ℝ) (η : Fin n → x.Kˣ →* ℂˣ) ρ 𝒲
  (Pi : Rp (GLv (Fin (2 * n + 1)) x.v)), 0 < n → GoodPsi x ψ → (∀ i, Continuous (η i)) → D.lam = borelCocharacter n →
  (∀ i a y, (D.δ (D.lam i)).π a y = (η i (GeneralLinearGroup.det a) : ℂ) • y) → HasWhittakerModel ψ ρ 𝒲 → EmbedsInFunctionSpace (D.Ind r) ρ →
  Pi.Good → AutomorphicRepresentationsGL.Generic Pi ψ → IsSubquotientRep (ParabolicInducedSpace (borel (2 * n + 1)) (borelBlockCharacter x (liftCharsSpToGL fun i => η i * E.om x (r (D.lam i)))) 0) Pi →
  GamEq_ 1 ψ 𝒲 Pi
end LocalCoefficients
end
end
