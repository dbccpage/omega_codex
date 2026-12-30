import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section EchelonData
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
def IsRegularOffDiscs (X : DiscExpansionDatum M k τ r) (a : F) : Prop := ∀ P : HPlace Ω F, a ∉ P.1 → ∃ j, M.PlaceReducesTo₂ P (X.w j)
def HasFinitePolarPart (X : DiscExpansionDatum M k τ r) (a : F) : Prop := ∃ N : ℕ, ∀ j, ∀ i : ℤ, i < -(N : ℤ) → X.e a j i = 0
def IsEchelonDatum (X : DiscExpansionDatum M k τ r) (Γ : Finset (PolarIndex r)) (fn : PolarIndex r → F) : Prop :=
  (∀ p, IsRegularOffDiscs X (fn p)) ∧ (∀ p ∈ Γ, X.e (fn p) = 0) ∧ (∀ p, X.e (fn p) 0 0 = 0) ∧
  (∀ p' ∉ Γ, ∀ p ∉ Γ, po (X.e (fn p)) p' = if p' = p then 1 else 0) ∧
  (∀ p j i, X.e (fn p) j i ∈ IntegerSubring₃ k) ∧ (∀ p j i, ‖X.e (fn p) j i‖ ≤ 1) ∧ ∀ p, HasFinitePolarPart X (fn p)
end EchelonData
def EchelonDatumExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), ∃ Γ fn, IsEchelonDatum X Γ fn
def ExpansionMultiplicative : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) a a', HasFinitePolarPart X a → HasFinitePolarPart X a' →
    ∀ j n, X.e (a * a') j n = ∑ᶠ i : ℤ, X.e a j i * X.e a' j (n - i)
def ResidueSumVanishes : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) a a', IsRegularOffDiscs X a → IsRegularOffDiscs X a' → HasFinitePolarPart X a → HasFinitePolarPart X a' →
    ∑ j, ∑ᶠ i : ℤ, (i : ℂ_[l]) * (X.e a j (-i) * X.e a' j i) = 0
def EchelonSpanning : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Γ fn, IsEchelonDatum X Γ fn → ∀ a, IsRegularOffDiscs X a →
    ∀ j n, HasSum (fun p => po (X.e a) p * X.e (fn p) j n) (X.e a j n - if n = 0 then X.e a 0 0 else 0)
def AlgebraicityOfEchelonSum : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Γ fn, IsEchelonDatum X Γ fn → ∀ a,
    (∀ j n, HasSum (fun p => po (X.e a) p * X.e (fn p) j n) (X.e a j n - if n = 0 then X.e a 0 0 else 0)) → IsRegularOffDiscs X a
end PadicSections.G.LocalCurveModels
