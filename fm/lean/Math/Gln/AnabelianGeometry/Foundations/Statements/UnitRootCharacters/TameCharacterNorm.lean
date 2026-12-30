import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.SquareZeroDeterminants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def G0b : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ pi => ∀ (M : Finset (B.HPlace ka K)) (χ : Ide ka K →* kˣ), IsHecke M χ → (∀ v ∈ M, v.deg = 1) → (∃ x0 ∉ M, x0.deg = 1) → ∃ (H : L) (E : B.HDiv k L), H ≠ 0 ∧
  (∀ x, (c.bl x ∈ M → E x = 0 ∧ 0 ≤ dvF k H x ∧ dvF k H x < max 1 (Nat.card ka - 1 : ℤ) ∧ ∀ u, IsLocU (c.bl x) u → (χ u : k) * vl x (algebraMap K L (ideleComponentFamily u (c.bl x))) ^ dvF k H x = 1) ∧
    (c.bl x ∉ M → dvF k H x = Nat.card ka * E (c.fr x) - E x)) ∧ ∀ v ∉ M, c.SectionNormAtPlace pi E (fun _ : Unit => (1 : k)) (fun _ => H) v = χ (piE pi (Finsupp.single v 1))
def RPt : Prop := ∀ p b : ℕ, p.Prime → ∃ f₀, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ T : UnitRootTestData ka K k, f₀ ≤ f → T.IsBoundedTestData p b → ∃ x ∉ insert T.a₀ T.Z, x.deg = 1
def GalK : Prop := ∀ (ka K k : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Algebra ka k], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) → ∀ (M : Finset (B.HPlace ka K)) (χ : Ide ka K →* kˣ), IsHecke M χ → (∃ x0 ∉ M, x0.deg = 1) →
    ∃ η : HE.GK K →* kˣ, GalOf pi M χ η
def GalKOf : Prop := HeckeCharacterHasGaloisCharacter → GalK
def TameCharacterNormReduction : Prop := GalK → AffineCurveCorrespondences.H9 → G0b
def TestDataBoundOfTameNorm : Prop := CzE → CzL → G0b → TraceFormulaModP → UnitRootCharactersDef4 → GenIrr → UnitRootCharactersDef2 → TestDataUniformBound
def SquareZeroLevelOfTameNorm : Prop := CzE → G0b → RPt → PW → SquareZeroDeterminantProduct → SquareZeroDeterminantProperty

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
