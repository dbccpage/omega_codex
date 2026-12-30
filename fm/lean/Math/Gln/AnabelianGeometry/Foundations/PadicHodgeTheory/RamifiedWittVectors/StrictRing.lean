import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
noncomputable section
open Classical
namespace PadicSections.G.StrictRing
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

section S
variable {l : ℕ} [hl : Fact l.Prime] {B : Type} [Field B]
structure IsStrictRingWithTheta (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) {W : Type} [CommRing W] (pr : W →+* O) (te : O →* W)
    (θ : W →+* ℂ_[l]) : Prop where
  str : ∀ b, pr (te b) = b ∧ θ (te b) = sh b
  nrm : ∀ a, ‖θ a‖ ≤ 1
  ker : ∀ a, pr a = 0 ↔ ∃ b, a = (l : W) * b
  nzd : ∀ a, (l : W) * a = 0 → a = 0
  sep : ∀ y, (∀ n, ∃ b, y = (l : W) ^ n * b) → y = 0
  primeComplete : ∀ a : ℕ → W, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, (l : W) ^ n * a n + (l : W) ^ N * b
  lft : ∀ g : O →+* O, ∃ G : W →+* W, (∀ a, pr (G a) = g (pr a)) ∧ ∀ b, G (te b) = te (g b)
end S

def WittVectorIsStrictRing : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l])
  (θ₀ : WittVector l O →+* ℂ_[l]), IsTiltOf O sh θ₀ → ∃ (pr : WittVector l O →+* O) (te : O →* WittVector l O), IsStrictRingWithTheta O sh pr te θ₀

def StrictRingRamifiedBaseChange : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l])
  (θ₀ : WittVector l O →+* ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ), IsTiltOf O sh θ₀ → IsUniformizerWithResiduePower k ϖ q →
  ∀ (W : Type) [CommRing W] (pr : W →+* O) (te : O →* W) (θ : W →+* ℂ_[l]), IsStrictRingWithTheta O sh pr te θ →
  ∃ (A : Type) (_ : CommRing A) (a0 : LocalFieldIntegerSubring k →+* A) (pr : A →+* O) (te : O →* A) (θ : A →+* ℂ_[l]) (w : LocalFieldIntegerSubring k),
    (w : k.1) = ϖ ∧ IsIntegralStrictRing O sh k w a0 pr te θ
end PadicSections.G.StrictRing
