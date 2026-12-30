import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CompletionZeros

open NumberField Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.Y
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker

def CompletesAt {k : Type} [Field k] [NumberField k] (μ : Multiset ℂ) (d : ℕ) (S : Finset (Pl k)) (T : Multiset ℝ) (L : ℂ → ℂ) : Prop :=
  ∃ (β : Pl k → Multiset ℂ) (N : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), (∀ v ∈ S, (β v).card ≤ d ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < N ∧ ‖ε‖ = 1 ∧ Differentiable ℂ Λ ∧
  (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 2 < s.re → Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod * L s
def NoZeroRightOfCriticalLine : Prop := ∀ (f : Form ℚ) S a, Par f S a → H.Right S a

def St_rat : Prop := ∀ (L : Multiset CharacterEntry) (μ : Multiset ℂ) (c : ℂ), c ≠ 0 → μ.card = L.card → (∀ s, GaussianGammaProductRight ℝ L s * ig μ s = c * GaussianGammaProductLeft ℝ L s * conj (ig μ (1 - conj s))) →
  Artin.Match (L.map Prod.snd) μ
def ShiftsMatchInfinitesimalCharacter : Prop := ∀ (f : Form ℚ) S a τ l, Par f S a → HasInfinitesimalCharacter τ f.φ l → ∃ μ T L, Artin.Match l μ ∧ IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ CompletesAt μ f.n S T L
def St_mu : Prop := St_rat → Main.Everywhere ℚ → NoZeroRightOfCriticalLine → ShiftsMatchInfinitesimalCharacter
def St_wholeQ : Prop := Main.Unramified ℚ → NoZeroRightOfCriticalLine → ShiftsMatchInfinitesimalCharacter → LocalRootRules ℚ → Cmp → CompletedRiemannHypothesisSystems ℚ
def St_wholeK : Prop := CompletedRiemannHypothesisSystems ℚ → ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → LocalRootRules K → LrInd K → CompletedRiemannHypothesisSystems K
def St_ends : Prop := ∀ (K : Type) [Field K] [NumberField K], LocalRootRules K → CompletedRiemannHypothesisSystems K → CompletedRiemannHypothesisForms K ∧ (Main.Products K → CompletedRiemannHypothesisPairs K) ∧ (ExactLifts K → CompletedRiemannHypothesisLifts K)

theorem glue (l4 : St_lr) (l5 : InverseRootsTwistInduction) (l6 : St_refl) (l7 : Local.St_cmp) (y1 : St_rat) (y2 : St_mu) (y3 : St_wholeQ) (y4 : St_wholeK) (y5 : St_ends) : CompletedRiemannHypothesisOfPartial :=
  fun rh r1 eQ K _ _ ur wi =>
    have rt := H.right rh r1 (G.ur eQ)
    have aQ := l4 ℚ (G.ur eQ)
    have w := y4 (y3 (G.ur eQ) rt (y2 y1 eQ rt) aQ (l7 l6 aQ)) K wi (l4 K ur) (((l5 K).2 (l4 K ur)).2 aQ wi)
    ⟨w, y5 K (l4 K ur) w⟩

end GeneralLinearForms.Link.Y
