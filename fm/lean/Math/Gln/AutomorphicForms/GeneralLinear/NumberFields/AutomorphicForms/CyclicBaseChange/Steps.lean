import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank Big IsEntirePartialLFunction₃ Splits Eta)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)

structure IsStandard (D : ℕ) (B : Sys ℚ) (L : ℂ → ℂ) : Prop where
  roots : ∀ v, (B v).card ≤ D ∧ ∀ z ∈ B v, z ≠ 0 ∧ ‖z‖ ^ 2 < q v
  unit : ∀ᶠ v in cofinite, ∀ z ∈ B v, ‖z‖ ≤ 1
  euler : IsEntirePartialLFunction₃ ∅ B L
  growth : ∃ b : ℝ, ∀ a : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖L s‖ ≤ C * (1 + |s.im|) ^ N
  shift : ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree = 2 * D ∧ ∀ s, L (s - 2) * conj (L (conj (1 - s))) = P.eval s * L s * conj (L (conj (3 - s)))
def StandardFunctionRules : Prop := IsStandard 0 0 1 ∧ (∀ D B L D' B' L', IsStandard D B L → IsStandard D' B' L' → IsStandard (D + D') (B + B') (L * L')) ∧
  ∀ (k : Type) [Field k] [NumberField k] S (α : Sys k), ∀ m ≥ 2, IsCuspidalSystemOfRank S m α → ∃ L, IsStandard (m * finrank ℚ k) (inductionToRat (lr α)) L

def NearLine (L L' : ℂ → ℂ) : Prop := (∃ (F : ℂ → ℂ) (C : ℝ) (N : ℕ), DifferentiableOn ℂ F {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 1 / 2 < s.re → L s = F s * L' s ∧ ‖F s‖ ≤ C * (1 + (s.re - 1 / 2)⁻¹) ^ N) ∧
  ∀ᶠ y : ℝ in cofinite, analyticOrderAt L (1 / 2 + y * I) = analyticOrderAt L' (1 / 2 + y * I)
def InStrips (L L' : ℂ → ℂ) : Prop := ∀ R : ℝ, ∃ (F : ℂ → ℂ) (C Y : ℝ), DifferentiableOn ℂ F {s | |s.re| < R ∧ Y < s.im} ∧
  ∀ s : ℂ, |s.re| < R → Y < s.im → L s = F s * L' s ∧ ‖F s‖ ≤ C
def ForPairs (P : Sys ℚ → Sys ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop) : Prop := ∀ D B B' L L', IsStandard D B L → IsStandard D B' L' → P B B' L L'
def St_line : Prop := ForPairs fun B B' L L' => tr B =ᶠ[cofinite] tr B' → NearLine L L'
def St_strip : Prop := ForPairs fun _ _ L L' => NearLine L L' → InStrips L L'
def St_poly : Prop := ForPairs fun B B' L L' => InStrips L L' → InStrips L' L → B = B'
def First : Prop := ForPairs fun B B' _ _ => tr B =ᶠ[cofinite] tr B' → B = B'
theorem first_of (a : St_line) (b : St_strip) (d : St_poly) : First := fun D B B' L L' h h' e =>
  d D B B' L L' h h' (b D B B' L L' h h' (a D B B' L L' h h' e)) (b D B' B L' L h' h (a D B' B L' L h' h e.symm))

section
variable {k : Type} [Field k] [NumberField k]
def TestSys (S : Finset (Pl k)) (u : Pl k) (m : ℕ) (τ : Sys k) : Prop := u ∈ S ∧ IsCuspidalSystemOfRank S m τ ∧
  ∃ (α : Pl k → Fin m → ℂ) (φ : G k m → ℂ) (y : ℝ), TwistedTrace.IsSimpleSupercuspidalVector u α φ ∧ ∀ v ∉ S, Sat v φ ((τ v).map (· * qs v (y * I)))
def EtaOff (K : Type) [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (e : Pl k → ℂ) : Prop :=
  (∀ i : ℕ, IsCuspidalSystemOfRank S 1 (ch (e ^ i))) ∧ ∀ v ∉ S, ind K (ch 1) v = ∑ i ∈ Finset.range (finrank k K), ch (e ^ i) v
end
def CritAt : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (n e : ℕ) (a π' : Sys k) (π : Sys k') S₀ S₀' (u : Pl k), 1 ≤ e →
  (∀ᶠ v in cofinite, (a v).card = n * e ∧ ∀ z ∈ a v, ‖z‖ = 1) → IsCuspidalSystemOfRank S₀' n π → Big S₀ 0 e π' →
  (∀ m > n * e + 1, ∃ (M : ℕ) (P₀ : Finset (Pl ℚ)), ∀ P ⊇ P₀, ∀ (S : Finset (Pl k)) (S' : Finset (Pl k')), Over P S → Over P S' → ∀ τ, TestSys S u m τ →
    ∃ Y, Big S' n M Y ∧ ∀ p ∉ P, inductionToRat Y p = inductionToRat (tn π' τ) p ∧ inductionToRat (tn π Y) p = inductionToRat (tn a τ) p) → IsWeaklyAutomorphic a
def St_stages : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (α : Sys K), inductionToRat (ind K α : Sys k) = inductionToRat α

section
variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
def St_eta : Prop := (∃ (S : Finset (Pl k)) (e : Pl k → ℂ), EtaOff K S e) ∧ (∀ᶠ v : Pl k in cofinite, Splits K v → Eta K v) ∧
  (∃ᶠ v : Pl k in cofinite, Splits K v) ∧ ∀ v : Pl k, Splits K v ∨ {w : Pl K | w.under (𝓞 k) = v}.Subsingleton
def Force : Prop := ∀ (P : Finset (Pl ℚ)) (S : Finset (Pl k)) S' e τ (δ : Sys K), ∀ m ≥ 2, Over P S → EtaOff K S e → IsCuspidalSystemOfRank S m τ → IsCuspidalSystemOfRank S' m δ →
  (∀ᶠ w : Pl K in cofinite, Splits K (w.under (𝓞 k)) → δ w = τ (w.under (𝓞 k))) → ∀ v ∉ S, ind K (lr δ) v = ind K (res K τ) v
def St_force : Prop := StandardFunctionRules → First → St_stages → Force k K
def Lifted : Prop := ∃ (u : Pl k) (P₀ : Finset (Pl ℚ)), ∀ P ⊇ P₀, ∀ (S : Finset (Pl k)) (S' : Finset (Pl K)), Over P S → Over P S' →
  ∀ m ≥ 2, ∀ τ, TestSys S u m τ → IsCuspidalSystemOfRank S' m (res K τ)
def St_lift : Prop := TwistedTrace.St_all → St_eta k K → Force k K → Lifted k K
def St_down : Prop := CritAt → St_stages → St_eta k K → Lifted k K → WeakInduction k K
def Induced : Prop := ∃ (χ : Pl K → ℂ) (P₀ : Finset (Pl ℚ)), Chr χ ∧ ∀ P ⊇ P₀, ∀ (S : Finset (Pl k)) (S' : Finset (Pl K)), Over P S → Over P S' →
  ∀ u m τ, TestSys S' u m τ → IsCuspidalSystemOfRank S (finrank k K * m) (ind K (tw τ χ))
def St_mackey : Prop := St_eta k K → WeakInduction k K → Induced k K
def St_up : Prop := CritAt → St_stages → Induced k K → WeakBaseChange k K
end

def St_cyclic : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], (finrank k K).Prime →
  WeakInduction k K ∧ WeakBaseChange k K

theorem cyclic_of (all : TwistedTrace.St_all) (s : StandardFunctionRules) (f : First) (c : CritAt) (g : St_stages)
    (h : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], (finrank k K).Prime →
      St_eta k K ∧ St_force k K ∧ St_lift k K ∧ St_down k K ∧ St_mackey k K ∧ St_up k K) : St_cyclic := fun k K _ _ _ _ _ _ p =>
  have ⟨eta, force, li, down, mackey, up⟩ := h k K p
  have i := down c g eta (li all eta (force s f g))
  ⟨i, up c g (mackey eta i)⟩
theorem St_cyclic.primeSteps (h : St_cyclic) : PrimeSteps := fun k K _ _ _ _ _ _ _ p => h k K p

end GeneralLinearForms.Cyclic
