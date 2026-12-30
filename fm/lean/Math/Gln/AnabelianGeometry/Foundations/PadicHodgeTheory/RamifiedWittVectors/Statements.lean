import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
noncomputable section
open Classical
namespace PadicSections.G.LocalFieldIntegersDefinitions
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

variable {l : ℕ} [hl : Fact l.Prime]

def LocalFieldIntegerSubring (k : FinitePadicSubfield l) : Subring k.1 where
  carrier := {c | ‖((c : k.1) : ℂ_[l])‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, MulMemClass.coe_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, AddMemClass.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

variable {B : Type} [Field B]

structure IsIntegralStrictRing (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (w : LocalFieldIntegerSubring k) {A : Type} [CommRing A]
    (a0 : LocalFieldIntegerSubring k →+* A) (pr : A →+* O) (te : O →* A) (θ : A →+* ℂ_[l]) : Prop where
  cst : ∀ c, θ (a0 c) = ((c : k.1) : ℂ_[l])
  str : ∀ b, pr (te b) = b ∧ θ (te b) = sh b
  nrm : ∀ a, ‖θ a‖ ≤ 1
  ker : ∀ a, pr a = 0 ↔ ∃ b, a = a0 w * b
  nzd : ∀ a, a0 w * a = 0 → a = 0
  sep : ∀ y, (∀ n, ∃ b, y = a0 w ^ n * b) → y = 0
  uniformizerComplete : ∀ a : ℕ → A, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, a0 w ^ n * a n + a0 w ^ N * b
  lft : ∀ g : O →+* O, (∀ c, g (pr (a0 c)) = pr (a0 c)) →
    ∃ G : A →+* A, (∀ c, G (a0 c) = a0 c) ∧ ∀ a, pr (G a) = g (pr a)

end PadicSections.G.LocalFieldIntegersDefinitions
namespace PadicSections.G.LocalFieldIntegersDefinitions
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
def Loc : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l])
  (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ), IsUniformizerWithResiduePower k ϖ q → ∀ (A : Type) [CommRing A] (a0 : LocalFieldIntegerSubring k →+* A) (pr : A →+* O) (te : O →* A)
  (θ : A →+* ℂ_[l]) (w : LocalFieldIntegerSubring k), (w : k.1) = ϖ → IsIntegralStrictRing O sh k w a0 pr te θ →
  ∃ (R : Type) (_ : CommRing R) (al : k.1 →+* R) (A' : Subring R) (pr' : A' →+* O) (te' : _) (θ' : _), IsStrictRingLocalization sh ϖ q al A' pr' te' θ'
def Int : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l])
  (θ₀ : WittVector l O →+* ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ), IsTiltOf O sh θ₀ → IsUniformizerWithResiduePower k ϖ q →
  ∃ (A : Type) (_ : CommRing A) (a0 : LocalFieldIntegerSubring k →+* A) (pr : A →+* O) (te : O →* A) (θ : A →+* ℂ_[l]) (w : LocalFieldIntegerSubring k),
    (w : k.1) = ϖ ∧ IsIntegralStrictRing O sh k w a0 pr te θ
end PadicSections.G.LocalFieldIntegersDefinitions
