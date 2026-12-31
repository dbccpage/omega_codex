import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement
import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def St_patch : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) E (s₀ : ℂ) (σ₀ : ℝ) (P : Prop), s₀.re = 1 → 1 ≤ σ₀ →
  (∀ R, 1 < R → ∃ B, Good S E s₀ σ₀ R B P) → ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧
    (∀ s : ℂ, σ₀ < s.re → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H s / (s - s₀))) ∧ (H s₀ ≠ 0 → P) ∧
    ∀ R B, σ₀ < R → Good S E s₀ σ₀ R B P → ∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖H s‖ ≤ B
def St_I0 : Prop := ∀ (k : Type) [Field k] [NumberField k], IntegralPropertyForPairs k fun _ _ => True
def St_herm : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k) v a, Sat v f.φ a → a.map (fun z => (conj z)⁻¹) = a
def SatakeParameterPowerBound : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (k : Type) [Field k] [NumberField k] (f : Form k) v a, f.n = n → Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ q v ^ c
def ls {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) (p : PlaceExponentPair k) : ℂ :=
  if p.1 ∈ S then 0 else ps 1 γ p / (p.2 : ℕ) * (Qp p : ℂ) ^ (-s)
def St_log : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k),
  (∀ (n : ℕ) (c x : ℝ), (∀ v ∉ S, (γ v).card ≤ n ∧ ∀ z ∈ γ v, ‖z‖ ≤ q v ^ c) → c + 1 < x → Summable fun p => ‖ls S γ x p‖) ∧
  ∀ x : ℝ, Summable (fun p => ‖ls S γ x p‖) → (∀ v ∉ S, ∀ z ∈ γ v, ‖z‖ ≤ q v ^ x) ∧
    DifferentiableOn ℂ (fun s => ∑' p, ls S γ s p) {s | x < s.re} ∧
    ∀ s : ℂ, x < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (exp (∑' p, ls S γ s p))
def LandauLemmaExponential : Prop := ∀ (ι : Type) (Q f : ι → ℝ) (g : ℂ → ℂ) (σ : ℝ), (∀ p, 1 < Q p) → (∀ p, 0 ≤ f p) →
  (∀ x : ℝ, σ < x → AnalyticAt ℂ g x) → (∀ᶠ x : ℝ in atTop, Summable (fun p => f p * Q p ^ (-x)) ∧
    g x = (Real.exp (∑' p, f p * Q p ^ (-x)) : ℝ)) → ∀ x : ℝ, σ < x → Summable fun p => f p * Q p ^ (-x)
def St_lp : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a : Sys k) (n : ℕ), 0 < n → (∀ v ∉ S, (a v).card = n ∧ ‖(a v).prod‖ = 1) →
  ∃ x : ℝ, 0 < x ∧ ¬ Summable fun p => ‖ls S (fun v => ten (a v) (cj a v)) x p‖
def St_pos1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a : Sys k) (n : ℕ) (c σ σ₀ : ℝ) (g : ℂ → ℂ),
  (∀ v ∉ S, (a v).card ≤ n ∧ ∀ z ∈ a v, ‖z‖ ≤ q v ^ c) → (∀ x : ℝ, σ < x → AnalyticAt ℂ g x) →
  (∀ x : ℝ, σ₀ < x → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a v) (cj a v)) (qs v.1 x))⁻¹) (g x)) →
  ∀ x : ℝ, σ < x → Summable fun p => ‖ls S (fun v => ten (a v) (cj a v)) x p‖
def St_self : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a : Sys k), satakeSystemTheory.Cusp S a →
  (∀ x : ℝ, 1 < x → Summable fun p => ‖ls S (fun v => ten (a v) (cj a v)) x p‖) ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧
    H 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a v) (cj a v)) (qs v.1 s))⁻¹) (H s / (s - 1))
def SatakeTheoryBasicProperties : Prop := ∀ (k : Type) [Field k] [NumberField k], satakeSystemTheory.CuspClosureRules k
def St_G3 : Prop := ∀ (k : Type) [Field k] [NumberField k], SatakeSystemBackground.RankinSelbergContinuation k
def St_ok0 : Prop := satakeSystemTheory.Ok
def St_chi : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (e : Pl k → ℂ), satakeSystemTheory.Cusp S (ch e) →
  ∃ χ, IsChar χ ∧ (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) ∧ ∀ r : ℕ, (∀ v ∉ S, e v ^ r = 1) → χ ^ r = 1
def St_ext2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (n : ℕ) (γ : Sys k) (H : ℂ → ℂ) (s₀ : ℂ) (σ₀ : ℝ), Small S n γ → s₀.re = 1 →
  DifferentiableOn ℂ H {s | 0 < s.re} →
  (∀ s : ℂ, σ₀ < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (H s / (s - s₀))) →
  IsEuler S (fun v => eulerFactorPolynomial (γ v)) fun s => H s / (s - s₀)
def St_b1 : Prop := ∀ (k : Type) [Field k] [NumberField k], satakeSystemTheory.B1 k
def TwistedAsaiEulerProductOfLift : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → ∃ S₀ : Finset (Pl k), ∀ S₁ ⊇ S₀, ∀ (κ l : Pl k → ℂ)
  (S₁' : Finset (Pl k')) (a : Sys k), QuadLaw k' κ S₁ → Over S₁ S₁' → satakeSystemTheory.Cusp S₁ (ch κ) → satakeSystemTheory.Cusp S₁ a →
  satakeSystemTheory.Cusp S₁' (res k' a) → satakeSystemTheory.Cusp S₁ (ch l) → ∃ u : ℝ, ∀ (r : ℕ) (R : ℝ), 0 < r → 1 < R → ∃ C : ℝ, ∀ S ⊇ S₁, ∀ e : Pl k → ℂ,
    satakeSystemTheory.Cusp S (ch e) → (∀ v ∉ S, e v ^ r = 1) → ∀ ε : Bool, ∃ H : ℂ → ℂ, (DifferentiableOn ℂ H {s | 0 < s.re} ∧
      (∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖H s‖ ≤ Real.exp (C * lg S)) ∧
      IsEuler S (fun v => eulerFactorPolynomial (if ε then asP (a v) (l v * e v) (l v * e v * κ v) else asP (a v) (l v * e v * κ v) (l v * e v)))
        fun s => H s / (s - 1 - u * I)) ∧
      (H (1 + u * I) ≠ 0 → ∀ v ∉ S, κ v = 1 → a v = (a v).map fun z => (qs v (u * I))⁻¹ / (l v * e v) / z)
def St_alpha : Prop := satakeSystemTheory.Ok → ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (κ : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k')), Module.finrank k k' = 2 →
  QuadLaw k' κ S → Over S S' → ∃ α : Pl k' → ℂ, satakeSystemTheory.Cusp S' (ch α) ∧ (∀ w ∉ S', κ (w.under (𝓞 k)) ≠ 1 → α w = 1) ∧
    ∃ w ∉ S', ¬ IsOfFinOrder (α w)
def CuspSystemsEqOffCharacterKernel : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (A B : Sys k) (α : Pl k → ℂ) (u : ℝ), Θ.Cusp S A → Θ.Cusp S B →
  Θ.Cusp S (ch α) → (∃ w ∉ S, ¬ IsOfFinOrder (α w)) → (∀ w ∉ S, α w = 1 ∨ A w = tw B (fun v => qs v (u * I)) w) →
  EqOff S A (tw B fun v => qs v (u * I))
def St_g5 : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → satakeSystemTheory.G5 k k'
def SatakeSystemGrowth : Prop := satakeSystemTheory.GrowthBounds

end GeneralLinearForms.RankinSelbergIntegrals
