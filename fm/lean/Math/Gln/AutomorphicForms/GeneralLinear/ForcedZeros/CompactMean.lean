import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.ChangedEulerFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ForcedZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k)
def awayFromPlace (g : G k m) : G k m := g * (finitePlaceEmbedding v (gv v g))⁻¹
def InPrincipalCongruenceSubgroup₂ (M : (Ad k)ˣ) (x : GL (Fin m) (v.adicCompletion k)) : Prop := x ∈ KO v m ∧ ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv v M.val‖
def IsPermutedCompactFamily (M : (Ad k)ˣ) {J : Type} [Fintype J] (κ : J → GL (Fin m) (v.adicCompletion k)) : Prop :=
  Nonempty J ∧ (∀ j, κ j ∈ KO v m) ∧ ∀ x ∈ KO v m, ∃ σ : Equiv.Perm J, ∀ j, InPrincipalCongruenceSubgroup₂ v M ((κ (σ j))⁻¹ * (x * κ j))
def mv {J : Type} [Fintype J] (κ : J → GL (Fin m) (v.adicCompletion k)) (H : G k m → ℂ) (g : G k m) : ℂ :=
  (Fintype.card J : ℂ)⁻¹ * ∑ j, H (g * finitePlaceEmbedding v (κ j))
def ml {J : Type} [Fintype J] (κ : J → GL (Fin m) (v.adicCompletion k)) (C : GL (Fin m) (v.adicCompletion k) → ℂ)
    (x : GL (Fin m) (v.adicCompletion k)) : ℂ := (Fintype.card J : ℂ)⁻¹ * ∑ j, C (x * κ j)
def factoredIntegrandTerm (A : G k m → ℂ) (c : GL (Fin m) (v.adicCompletion k) → ℂ) (p : ℕ) (g : G k m) : ℂ := if p = 0 then A (awayFromPlace v g) * c (gv v g) else 0
structure Cv (c : GL (Fin m) (v.adicCompletion k) → ℂ) (B r₁ : ℝ) : Prop where
  inN : ∀ y x, Uni y → c (y * x) = c x
  inK : ∀ x, ∀ y ∈ KO v m, c (x * y) = c x
  bd : ∀ x, ‖c x‖ ≤ B
  sup : ∀ τ : Fin m → (v.adicCompletion k)ˣ, c (dg τ) ≠ 0 → ∀ i, ‖(rt τ i).val‖ ≤ 1
  one : 0 < r₁ ∧ c 1 = r₁
structure FactoredIntegrandData (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (ε ε' : ℝ) (M M' M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (W₀ : ℂ) (A : G k m → ℂ) : Prop where
  tv : ∀ i, pv v (t i).val = 1
  ga : ∀ N, 0 ≤ K N ∧ Ga 0 N M₀ (K N) A
  kin : ∀ y g, Near ((insert v S : Finset (Pl k)) : Set (Pl k))ᶜ 0 1 y → A (g * y) = A g
  supp : ∀ g, IsTrivialOff S g → A (dg t * g) = 0 ∨ ∃ u σ, ∃ r : ℝ, Uni u ∧ Near S ε M σ ∧ g = u * σ ∧ 0 ≤ r ∧ A (dg t * σ) = r * W₀
  low : ∀ σ, Near S ε' M' σ → ‖W₀‖ / 2 ≤ ‖A (dg t * σ)‖
end

def ExistsRepresentativeFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (m : ℕ) (M : (Ad k)ˣ), ∃ (J : Type) (_ : Fintype J) (κ : J → GL (Fin m) (v.adicCompletion k)), IsPermutedCompactFamily v M κ
def CompactMeanIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) (J : Type) [Fintype J] (κ : J → GL (Fin m) (v.adicCompletion k)) (H : G k m → ℂ) (κ₀ : ℝ) (s₀ P : ℂ) (K : ℝ),
  Nonempty J → (∀ j, κ j ∈ KO v m) → Measurable H → IsInvariantUnipotentTrivialColumns 0 H → (∀ s : ℂ, κ₀ + m < s.re → Integrable (fun g => H g * exp ((s - κ₀) * lnd g)) (qm k m 0)) →
  Cont H κ₀ s₀ P K → Cont (mv v κ H) κ₀ s₀ P K
def CompactMeanFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) (S : Finset (Pl k)) t ε ε' M M' M₀ K W₀ (A : G k m → ℂ) c B r₁, v ∉ S →
  FactoredIntegrandData v S t ε ε' M M' M₀ K W₀ A → Cv v c B r₁ → Fam S t ε ε' M M' M₀ (fun N => B * K N) (r₁ * W₀) (factoredIntegrandTerm v A c)
def CompactMeanLocalFactor : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (κ₀ : ℝ) (A b : G k m → ℂ) (J : Type) [Fintype J]
  (κ : J → GL (Fin m) (v.adicCompletion k)) C₀ B r₁ (E : Pl k → ℂ → ℂ) (Ev : ℂ → ℂ) ϖ, v ∉ S → (∀ i, pv v (t i).val = 1) → (∀ j, κ j ∈ KO v m) →
  (∀ y x, gv v y = 1 → A (y * finitePlaceEmbedding v x) * b (y * finitePlaceEmbedding v x) = C₀ x * (A y * b y)) → Cv v (ml v κ C₀) B r₁ →
  Loc (insert v S) t κ₀ (fun g => A g * b g) E → Unif v ϖ →
  (∀ X L : ℂ, X ≠ 0 → HasSum (fun l : Fin m → ℤ => ml v κ C₀ (dg fun j => ϖ ^ l j) / r₁ * (q v : ℂ) ^ twoRhoPairing l * (((q v ^ κ₀ : ℝ) : ℂ) * X) ^ ∑ j, l j) L → L * Ev X = 1) →
  (∀ g, factoredIntegrandTerm v A (ml v κ C₀) 0 g * b (awayFromPlace v g) = mv v κ (fun g => A g * b g) g) ∧
  Loc S t κ₀ (fun g => factoredIntegrandTerm v A (ml v κ C₀) 0 g * b (awayFromPlace v g)) (Function.update E v Ev)
def ContinuationOfFactoredIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (κ₀ R : ℝ), 0 < m → 0 ≤ κ₀ → 1 < R → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
  ∀ (v : Pl k) (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (ε₁ ε' Kb : ℝ) M M' M₀ K (W₀ s₀ : ℂ) (A b : G k m → ℂ) (b₀ : ℂ) (J : Type) [Fintype J]
  (κ : J → GL (Fin m) (v.adicCompletion k)) C₀ B r₁ (E : Pl k → ℂ → ℂ) (Ev : ℂ → ℂ) ϖ P K', v ∉ S → ε₁ ≤ ε → 0 < ε' → W₀ ≠ 0 → b₀ ≠ 0 → s₀.re = 1 → IsModulus₂ S M' →
  FactoredIntegrandData v S t ε₁ ε' M M' M₀ K W₀ A → (∀ g, ‖b g‖ ≤ Kb) → (∀ σ, Near S ε₁ M σ → ‖b (dg t * σ) - b₀‖ ≤ ‖b₀‖ / 4) →
  (∀ y g, Near ((insert v S : Finset (Pl k)) : Set (Pl k))ᶜ 0 1 y → b (g * y) = b g) → Measurable (fun g => A g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => A g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => ‖A g‖) →
  Nonempty J → (∀ j, κ j ∈ KO v m) → (∀ y x, gv v y = 1 → A (y * finitePlaceEmbedding v x) * b (y * finitePlaceEmbedding v x) = C₀ x * (A y * b y)) → Cv v (ml v κ C₀) B r₁ →
  Loc (insert v S) t κ₀ (fun g => A g * b g) E → Unif v ϖ →
  (∀ X L : ℂ, X ≠ 0 → HasSum (fun l : Fin m → ℤ => ml v κ C₀ (dg fun j => ϖ ^ l j) / r₁ * (q v : ℂ) ^ twoRhoPairing l * (((q v ^ κ₀ : ℝ) : ℂ) * X) ^ ∑ j, l j) L → L * Ev X = 1) →
  Cont (fun g => A g * b g) κ₀ s₀ P K' → ∃ B', Good S (Function.update E v Ev) s₀ (κ₀ + m) R B' (P ≠ 0)

end GeneralLinearForms.ForcedZeros
