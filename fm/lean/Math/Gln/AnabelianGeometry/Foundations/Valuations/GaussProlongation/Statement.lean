import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def ConstantsResidueDatumExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] j (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F),
  ArtinSchreierPicard.Ac j k τ → ∃ (κ : Type) (_ : Field κ) (b : ConstantFieldWithResidueMap l Ω κ), b.j = j
def GaloisFixedTranscendentalExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] j (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F),
  ArtinSchreierPicard.Ac j k τ → ∃ t : F, Transcendental Ω t ∧ ∀ σ, IsIsometryFixingField k σ → (τ σ).σ t = t
def ResidueFieldCharAlgebraic : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (_ : ConstantFieldWithResidueMap l Ω κ), CharP κ l ∧ PadicSections.V.IsAlgebraicOverFiniteField κ
def TranscendentalGivesGaussModel : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (t : F),
  IsFunField Ω F → Transcendental Ω t → ∃ M : GaussModel b F, M.t = t ∧ 0 < M.n
theorem M0_of_parts (h1 : ConstantsResidueDatumExists) (h2 : GaloisFixedTranscendentalExists) (h3 : ResidueFieldCharAlgebraic) (h4 : TranscendentalGivesGaussModel) : M0 := by
  intro l _ Ω F _ _ _
  refine ⟨fun j k τ hA => ⟨h1 l Ω F j k τ hA, h2 l Ω F j k τ hA⟩, fun κ _ b => ⟨(h3 l Ω κ b).1, (h3 l Ω κ b).2, fun t hF ht => h4 l Ω κ F b t hF ht⟩⟩
end PadicSections.G.LocalCurveModels
