import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def ForallTotallyRealOrCM (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F → P F
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def JacquetExponentsSatisfy₂ (P : ℝ → Prop) (v : Pl F) (φ : G F n → ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧ ∃ ϖ, Unif v ϖ ∧
  ∀ i, 0 < i → i < n → ∀ h, ∃ (p : Polynomial ℂ) (s : Finset (Blk n i → v.adicCompletion F)), p ≠ 0 ∧ s.Nonempty ∧
    (∀ c ∈ p.roots, P (‖c‖ * √(q v) ^ (i * (n - i)))) ∧
    ∀ g, ∑ x ∈ s, p.sum (fun m a => a * φ (g * finitePlaceEmbedding v (uni x * blockScalarDiagonal i ϖ ^ m * h))) = 0
def SqInt (v : Pl F) (φ : G F n → ℂ) : Prop := JacquetExponentsSatisfy₂ (· < 1) v φ
def TemperedAtFinitePlace (v : Pl F) (φ : G F n → ℂ) : Prop := JacquetExponentsSatisfy₂ (· ≤ 1) v φ
def IsTemperedAtInfinitePlace (τ : F →+* ℂ) (φ : G F n → ℂ) : Prop := ∃ l, HasInfinitesimalCharacter τ φ l ∧ ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m
def AlgAt (τ : F →+* ℂ) (φ : G F n → ℂ) : Prop := ∃ l, HasInfinitesimalCharacter τ φ l ∧ ∀ a ∈ l, ∀ b ∈ l, ∃ m : ℤ, (a - b).re = m
def EssSelfDual (f : Form F) : Prop := ∃ χ : Form F, χ.n = 1 ∧
  ∀ᶠ v in cofinite, ∃ a c, Sat v f.φ a ∧ Sat v χ.φ {c} ∧ a.map (fun z => c * z⁻¹) = a
end
def RamAlg : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, (∃ τ, AlgAt τ f.φ) → f.Tempered
def RamSq : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, (∃ v, SqInt v f.φ) → f.Tempered
def Bound : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, 2 ≤ f.n → ∀ v a, Sat v f.φ a → ∀ z ∈ a,
  ‖z‖ ≤ q v ^ (1 / 2 - 1 / (2 * (f.n / 2 : ℕ)) : ℝ)
def Quarter : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, (∃ v, TemperedAtFinitePlace v f.φ) ∨ (∃ τ, IsTemperedAtInfinitePlace τ f.φ) →
  ∀ v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ q v ^ (1 / 4 : ℝ)
def OneFin : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, (∃ v, TemperedAtFinitePlace v f.φ) → f.Tempered
def RamanujanRankLeSix : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n ≤ 6 → f.Tempered
def RamanujanEssentiallySelfDualGL7 : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 7 → EssSelfDual f → f.Tempered
def BaseChangeCuspidalPrimeRank : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [IsTotallyReal K]
  [Algebra F K] (f : Form F), f.n.Prime → (∃ τ l, HasInfinitesimalCharacter τ f.φ l ∧ ∃ z ∈ l, z.re ≠ 0) → ∃ g : Form K, g.n = f.n ∧
    (∀ (w : Pl K) a, Sat (w.under (𝓞 F)) f.φ a → Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : K →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F K)) f.φ l → HasInfinitesimalCharacter τ g.φ l
end CyclicBaseChange
