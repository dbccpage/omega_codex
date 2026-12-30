import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Part02
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D1KrSp2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
def IsPivotGapEchelonDatum (X : DiscExpansionDatum M k τ r) (Γ : Finset (PolarIndex r)) (fn : PolarIndex r → F) : Prop :=
  IsEchelonDatum X Γ fn ∧ ∀ a, IsRegularOffDiscs X a → (∀ j n, ‖X.e a j n‖ ≤ 1) → (∀ p ∉ Γ, ‖po (X.e a) p‖ < 1) → ∀ p, ‖po (X.e a) p‖ < 1
end D1KrSp2
def ExistsPivotGapEchelonDatum : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), ∃ Γ fn, IsPivotGapEchelonDatum X Γ fn
def RegularOffDiscsEchelonExpansion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Γ fn, IsPivotGapEchelonDatum X Γ fn → ∀ a, IsRegularOffDiscs X a →
    ∀ j n, HasSum (fun p => po (X.e a) p * X.e (fn p) j n) (X.e a j n - if n = 0 then X.e a 0 0 else 0)
def EchelonSumRegularOffDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Γ fn, IsPivotGapEchelonDatum X Γ fn → ∀ a,
    (∀ j n, HasSum (fun p => po (X.e a) p * X.e (fn p) j n) (X.e a j n - if n = 0 then X.e a 0 0 else 0)) → IsRegularOffDiscs X a
theorem existsGapPolarDatum_of2 (hE : ExistsPivotGapEchelonDatum) (hM : ExpansionMultiplicative) (hR : ResidueSumVanishes) (hS : RegularOffDiscsEchelonExpansion) (hA : EchelonSumRegularOffDiscs) : ExistsGapPolarDatum := by
  intro l _ Ω κ F _ _ _ _ b M k τ _ hG
  refine ⟨k, fun k' _ r X => ?_⟩
  obtain ⟨Γ, fn, h2⟩ := hE l Ω κ F b M k' τ hG r X
  have h := h2.1
  exact ⟨DatumOfEchelon X Γ fn h (fun p p' => hM l Ω κ F b M k' τ hG r X _ _ (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (fun p p' => hR l Ω κ F b M k' τ hG r X _ _ (h.1 p) (h.1 p') (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (hS l Ω κ F b M k' τ hG r X Γ fn h2), fn, fun p => rfl,
    fun a => ⟨hA l Ω κ F b M k' τ hG r X Γ fn h2 a, hS l Ω κ F b M k' τ hG r X Γ fn h2 a⟩⟩
end PadicSections.G.LocalCurveModels
