import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.LaurentCoefficientDefs
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

def PreparedPairIntegralEvaluation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) r ϖ (Φ₁ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) μv V N T χ e ζ,
  IsPreparedPair v c S a b r ϖ Φ₁ Ξ w w' κ κ' t₀ → LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → m ≤ N → IsTwistingIdeleClassCharacter v S T N χ e ζ → ‖ζ‖ = 1 → ∃ E₁ E₂ E₃ op j j' σ,
  EvaluationsWithTiedConstants v (S ∪ T) (tn a b) e ζ (LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) fun _ => 1) (LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) fun _ => 1) (RamifiedPartIntegral (S.erase v) κ κ') (RamifiedPartIntegral (S.erase v) (κ ∘ th) (κ' ∘ th)) E₁ E₂ E₃ op j j' σ (V * w 1 * w' 1)
def PairLocalSeriesRelation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) μv V (Y : RealIsobaricSum k) (o' : Fin Y.r → ℂ → ℤ),
  0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) → AA c S a Φ → AA (-c) S b Ξ → WhittakerFactorsAtPlace₂ v c Φ w κ → WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ' → (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → IsCongruenceRightInvariant v t₀ w → IsCongruenceRightInvariant v t₀ w' →
  LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (a u) (b u))) → (∀ i, HasRationalZetaIntegral v (Y.f i) (o' i)) → ∃ (PΓ QΓ : ℂ[X]) (ρ : ℝ), PΓ ≠ 0 ∧ QΓ ≠ 0 ∧ 0 < ρ ∧
    (∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → QΓ.eval (x * √(q v))⁻¹ * LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) (fun _ => 1) x = PΓ.eval (x * √(q v))⁻¹) ∧
    (∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) (fun _ => 1) x * PΓ.eval (x / √(q v)) = (V * w 1 * w' 1) ^ 2 * QΓ.eval (x / √(q v))) ∧
    ∀ z ≠ 0, (PΓ.rootMultiplicity z⁻¹ : ℤ) - QΓ.rootMultiplicity z⁻¹ = ∑ i, o' i (z * (q v ^ Y.x i : ℝ))

end GeneralLinearForms.LocalIntertwining
