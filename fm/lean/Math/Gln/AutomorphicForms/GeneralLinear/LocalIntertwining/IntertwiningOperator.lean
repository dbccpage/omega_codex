import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

def St_N : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (i : ℕ) (t : v.adicCompletion k) (g : GL (Fin n) (v.adicCompletion k)), M1 v μ → i + 1 < n → t ≠ 0 →
  ∃ j₀ : ℤ, ∀ (L : List ℂ) F, L.length = n → (0 : ℂ) ∉ L → IsInducedOfLevel v L t F → IsNormalisedIntertwiningValue v μ i (L.getD i 1 / L.getD (i + 1) 1) F g j₀ (NormalisedIntertwiningOperator v μ i (L.getD i 1 / L.getD (i + 1) 1) F g)
def IntertwinerMapsPrincipalSeries : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (A C : List ℂ) (a b : ℂ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ), M1 v μ →
  (A ++ a :: b :: C).length = n → (0 : ℂ) ∉ A ++ a :: b :: C → t ≠ 0 → IsInducedOfLevel v (A ++ a :: b :: C) t F → IsInducedOfLevel v (A ++ b :: a :: C) t (NormalisedIntertwiningOperator v μ A.length (a / b) F) ∧
  (∀ x, NormalisedIntertwiningOperator v μ A.length (a / b) (fun g => F (g * x)) = fun g => NormalisedIntertwiningOperator v μ A.length (a / b) F (g * x)) ∧
  ∀ (z : ℂ) F', IsInducedOfLevel v (A ++ a :: b :: C) t F' → NormalisedIntertwiningOperator v μ A.length (a / b) (z • F + F') = z • NormalisedIntertwiningOperator v μ A.length (a / b) F + NormalisedIntertwiningOperator v μ A.length (a / b) F'
def ReflectionMatrixIdentities : Prop := ∀ (K : Type) [Field K] (n i : ℕ) (y z : K), i + 1 < n → y ≠ 0 →
  (∀ τ : Fin n → Kˣ, (∀ j, (τ j).val = if j.val = i then -y⁻¹ else if j.val = i + 1 then y else 1) → (sI i * uI i y : GL (Fin n) K) = uI i y⁻¹ * dg τ * lI i y⁻¹ ∧ (sI i * uI i y * wl n : GL (Fin n) K) = uI i y⁻¹ * dg τ * wl n * uI (n - 2 - i) y⁻¹) ∧
  (wl n * uI (n - 2 - i) z : GL (Fin n) K) = lI i z * wl n ∧
  (1 + y * z ≠ 0 → ∀ τ : Fin n → Kˣ, (∀ j, (τ j).val = if j.val = i then (1 + y * z)⁻¹ else if j.val = i + 1 then 1 + y * z else 1) → (sI i * uI i y * lI i z : GL (Fin n) K) = uI i (z / (1 + y * z)) * dg τ * sI i * uI i (y / (1 + y * z)))
def AdditiveCharacterSphereIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (c : k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → c ≠ 0 → ∃ d : ℤ, ∀ l : ℤ,
  ∫ y in {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ l}, conj (psi (algebraMap k _ c * ev v y⁻¹)) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ = if d ≤ l then 1 - 1 / (q v : ℂ) else if l + 1 = d then -1 / (q v : ℂ) else 0
def St_Nu : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (L : List ℂ) (Λ : (GL (Fin n) (v.adicCompletion k) → ℂ) → ℂ), c ≠ 0 → L.length = n → (0 : ℂ) ∉ L →
  (∀ t F F' (z : ℂ), t ≠ 0 → IsInducedOfLevel v L t F → IsInducedOfLevel v L t F' → Λ (z • F + F') = z * Λ F + Λ F') → (∀ t F y, t ≠ 0 → IsInducedOfLevel v L t F → Uni y → Λ (fun x => F (x * y)) = psN v c y * Λ F) →
  ∃ m : ℂ, ∀ t F, t ≠ 0 → IsInducedOfLevel v L t F → Λ F = m * PrincipalSeriesWhittakerFunction v c F 1
def IntertwinerWhittakerTestVector : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → c ≠ 0 → ∃ d : ℤ, ∀ (A C : List ℂ) (a b : ℂ),
  (A ++ a :: b :: C).length = n → (0 : ℂ) ∉ A ++ a :: b :: C → ∃ (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 ∧ IsInducedOfLevel v (A ++ a :: b :: C) t F ∧ PrincipalSeriesWhittakerFunction v c F 1 ≠ 0 ∧
    PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) F) 1 = (a / b) ^ d * (1 - b / ((q v : ℂ) * a)) * PrincipalSeriesWhittakerFunction v c F 1
def IntertwinerWhittakerCoefficient : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → c ≠ 0 → ∃ d : ℤ, ∀ (A C : List ℂ) (a b : ℂ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ),
  (A ++ a :: b :: C).length = n → (0 : ℂ) ∉ A ++ a :: b :: C → t ≠ 0 → IsInducedOfLevel v (A ++ a :: b :: C) t F → ∀ g, PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) F) g = (a / b) ^ d * (1 - b / ((q v : ℂ) * a)) * PrincipalSeriesWhittakerFunction v c F g
def ExistsFlatFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (β₀ : Fin n → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 → ‖t‖ ≤ 1 → β₀ ∈ Tor n → IsInducedOfLevel v (List.ofFn β₀) t F →
  ∃ f, IsLaurentInducedFamily v t f ∧ f β₀ = F ∧ (∀ β, ∀ κ ∈ KO v n, f β κ = F κ) ∧ ∀ a b : Fin n, a.val + 1 = b.val → (∀ z g, F (lI a.val z * g) = F g) → ∀ β ∈ Tor n, β a * β₀ b = β b * β₀ a → ∀ z g, f β (lI a.val z * g) = f β g
def RieszRepresentationOnTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ (ℓ : (G k f.n → ℂ) → ℂ) (t : v.adicCompletion k), InCuspidalClass f φ → t ≠ 0 → (∀ u ∈ spn {v} φ, ∀ u' ∈ spn {v} φ, ∀ a : ℂ, ℓ (a • u + u') = a * ℓ u + ℓ u') →
  (∀ u ∈ spn {v} φ, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n t, ℓ (fun g => u (g * finitePlaceEmbedding v κ)) = ℓ u) → ∃ p ∈ spn {v} φ, ∀ u ∈ spn {v} φ, ip u p = ℓ u
def PrincipalSeriesPairingInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (L : List ℂ) (t : v.adicCompletion k) (F E : GL (Fin n) (v.adicCompletion k) → ℂ), (0 : ℂ) ∉ L → t ≠ 0 → IsInducedOfLevel v L t F → IsInducedOfLevel v (L.map fun z => (conj z)⁻¹) t E →
  ∀ x : GL (Fin n) (v.adicCompletion k), mK v (fun κ : GL (Fin n) (v.adicCompletion k) => F (κ * x) * conj (E (κ * x))) = mK v fun κ : GL (Fin n) (v.adicCompletion k) => F κ * conj (E κ)
def ExistsModelInDualPrincipalSeries : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (α : List ℂ) (t₁ : v.adicCompletion k), HasIwahoriExponents v f α → t₁ ≠ 0 → ‖t₁‖ < 1 →
  ∃ p, InCuspidalClass f p ∧ IsInducedModelOf v (IwahoriForms.chU v (α.map fun z => (conj z)⁻¹)) p (E0 v t₁ (IwahoriForms.chU v (α.map fun z => (conj z)⁻¹)))
def St_prj : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) p φ, InCuspidalClass f p → InCuspidalClass f φ → ∃ p' ∈ spn {v} φ, p' ≠ 0 ∧ ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, aJ v m p = 0 → aJ v m p' = 0

end GeneralLinearForms.LocalIntertwining
