import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.LocalLanglandsComparisonSteps.Copy
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI)

def trP (x : Pt) (φ : Par x) (σ : GQ) (c : SU2) : ℂ := (φ.map fun a => a.1.1.1 σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c.val).trace).sum
def recF (x : Pt) (A : Isob x.k) : Par x := A.bind fun π => π.f.par x

section
variable {k : Fld} [NumberField k] (A : Isob k) {n : ℕ}
def trF (P : Ideal (𝓞 Qb)) (σ : GQ) (c : SU2) : ℂ :=
  if hP : P.IsMaximal then trP (ptP k inferInstance P hP) (recF (ptP k inferInstance P hP) A) σ c else 0
def TemperedFin : Prop := ∀ P hP, ∀ a ∈ recF (ptP k inferInstance P hP) A, a.2 = 0

variable (D : Datum) (ρ : D.Z → LocalLanglandsTheory.Mat n)
abbrev inc (k : Fld) : k →+* Qb := algebraMap k Qb
def IsParameterAlmostEverywhere : Prop := AutomorphicTensorProduct.Unit A ∧ D.IsRep (inc k) ρ ∧ ∀ᶠ v in cofinite, D.Unr (inc k) ρ v (satI A v)
end

end GeneralLinearForms.LocalLanglandsComparisonSteps.Copy
