import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def HasQuotientOrderFormula {k : Type} [Field k] [NumberField k] (v : Pl k) (o_f o_1 : ℂ → ℤ) {B : ℕ} (z' : Fin B → ℝ) (P Q : ℂ[X]) : Prop := P ≠ 0 ∧ Q ≠ 0 ∧
  ∀ t ≠ 0, (Q.rootMultiplicity t⁻¹ : ℤ) - P.rootMultiplicity t⁻¹ = o_f t + ∑ i, o_1 (t * (q v ^ z' i : ℝ))

def LocalOperatorUniformLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (t : u.adicCompletion k) (μ : GL (Fin n) (u.adicCompletion k) →₀ ℂ), t ≠ 0 → ∃ t', t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ ∀ w, IsCongruenceRightInvariant u t w → IsCongruenceRightInvariant u t' (act μ w)
def LocalOperatorPreservesFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (S : Finset (Pl k)) (a : Sys k) (Φ : G k n → ℂ) w κ (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ), v ∈ S → AA c S a Φ → WhittakerFactorsAtPlace₂ v c Φ w κ → act μ w 1 ≠ 0 →
  AA c S a (act (μ.mapDomain (finitePlaceEmbedding v)) Φ) ∧ WhittakerFactorsAtPlace₂ v c (act (μ.mapDomain (finitePlaceEmbedding v)) Φ) (act μ w) κ
def DualSeriesIdentitySingleParameter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (f e1 : Form k) (af : Sys k) (B : ℕ) (z' : Fin B → ℝ) (Ξ : G k m → ℂ) w' κ' o_f o_1 P Q
  (t₀ : v.adicCompletion k) μd μv V (β : Fin (m + 1) → ℂ) (z : Fin (m + 1) → ℝ) (Φ : G k (m + 1) → ℂ) w κ, 0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) → IsFactoredInducedModel v (-c) S f af z' Ξ w' κ' → HasRationalZetaIntegral v f o_f → e1.n = 1 → (∀ u, Sat u e1.φ {1}) → HasRationalZetaIntegral v e1 o_1 → HasQuotientOrderFormula v o_f o_1 z' P Q →
  (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → IsCongruenceRightInvariant v t₀ w' → (∀ j, β j = (((q v) ^ (-z j) : ℝ) : ℂ)) → AA c S (pw z) Φ → WhittakerFactorsAtPlace₂ v c Φ w κ → IsCongruenceRightInvariant v t₀ (act μd w) → act μd w 1 ≠ 0 →
  ∃ c₀, GammaPolynomialIdentity (√(q v) : ℂ)⁻¹ (LocalPairPowerSeries v (ϖ v) (act μv (act μd w) ∘ th) (w' ∘ th) fun _ => 1) (fun _ => P) (fun _ => Q) β c₀
def FamilyIdentityOnTorus : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (f e1 : Form k) (af : Sys k) (B : ℕ) (z' : Fin B → ℝ) (Ξ : G k m → ℂ) w' κ' o_f o_1 P Q
  (t₀ t₁ : v.adicCompletion k) μd μv V Wb (β₁ : Fin (m + 1) → ℂ), 0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) → IsFactoredInducedModel v (-c) S f af z' Ξ w' κ' → HasRationalZetaIntegral v f o_f → e1.n = 1 → (∀ u, Sat u e1.φ {1}) → HasRationalZetaIntegral v e1 o_1 → HasQuotientOrderFormula v o_f o_1 z' P Q →
  (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → IsCongruenceRightInvariant v t₀ w' → IsLaurentWhittakerFamily v c S Wb t₁ → (∀ β ∈ Tor (m + 1), IsCongruenceRightInvariant v t₀ (act μd (Wb β))) → β₁ ∈ Tor (m + 1) → act μd (Wb β₁) 1 ≠ 0 →
  ∀ β ∈ Tor (m + 1), Mgl v (act μd (Wb β)) → ∃ c₀, GammaPolynomialIdentity (√(q v) : ℂ)⁻¹ (LocalPairPowerSeries v (ϖ v) (act μv (act μd (Wb β)) ∘ th) (w' ∘ th) fun _ => 1) (fun _ => P) (fun _ => Q) β c₀

end GeneralLinearForms.GammaMultiplicativity
