import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.WhittakerFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def GJi {k : Type} [Field k] [NumberField k] (v : Pl k) (S' : Finset (Pl k)) (a' : Sys k) (e : Pl k → ℂ) (ζ : ℂ) (Pg Qg : ℂ[X]) (A B Z : ℂ → ℂ) (c b : ℂ) (σ : ℝ) : Prop :=
  Differentiable ℂ Z ∧ Z ≠ 0 ∧ c ≠ 0 ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, LR S' a' e s L ∧ LR S' (iv a') (fun u => (e u)⁻¹) s L' ∧
    Qg.eval (ζ * qs v s) * Z s = Pg.eval (ζ * qs v s) * A s * L ∧ Z (1 - s) = c * exp (b * s) * B s * L'

def St_ev : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) r ϖ (Φ₁ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) μv V N T χ e ζ,
  IsPreparedPair v c S a b r ϖ Φ₁ Ξ w w' κ κ' t₀ → LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → m ≤ N → IsTwistingIdeleClassCharacter v S T N χ e ζ → ‖ζ‖ = 1 → ∃ E₁ E₂ E₃ op j j' σ,
  EntireGlobalIntegrals v (S ∪ T) (tn a b) e ζ (LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) fun _ => 1) (LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) fun _ => 1) (RamifiedPartIntegral (S.erase v) κ κ') (RamifiedPartIntegral (S.erase v) (κ ∘ th) (κ' ∘ th)) E₁ E₂ E₃ op j j' σ
def GodementJacquetEquationIsobaricSum : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (Y : RealIsobaricSum k) (a' : Sys k) (o' : Fin Y.r → ℂ → ℤ), v ∈ S → (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (a' u)) → (∀ i, HasRationalZetaIntegral v (Y.f i) (o' i)) →
  ∃ (Pg Qg : ℂ[X]) (A B : ℂ → ℂ), Pg ≠ 0 ∧ Qg ≠ 0 ∧ (∀ z ≠ 0, ∑ i, o' i (z * (q v ^ Y.x i : ℝ)) = (Qg.rootMultiplicity z⁻¹ : ℤ) - Pg.rootMultiplicity z⁻¹) ∧
    ∀ T N χ e ζ, IsTwistingIdeleClassCharacter v S T N χ e ζ → (∀ i, (Y.f i).n ≤ N) → ∃ Z c b σ, GJi v (S ∪ T) a' e ζ Pg Qg A B Z c b σ
def St_e1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (S' : Finset (Pl k)) (a' : Sys k) e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ Pg Qg A B Z c b σ', EntireGlobalIntegrals v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ → GJi v S' a' e ζ Pg Qg A B Z c b σ' → Qg ≠ 0 → ζ ≠ 0 →
  Differentiable ℂ bR → bR (1 / 2) ≠ 0 → E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ E₃ ≠ 0
def St_gl : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (S' : Finset (Pl k)) (a' : Sys k) e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ Pg Qg A B Z c b σ' (PΓ QΓ : ℂ[X]) (ρ : ℝ), EntireGlobalIntegrals v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ → GJi v S' a' e ζ Pg Qg A B Z c b σ' →
  ‖ζ‖ = 1 → E₁ ≠ 0 → E₂ ≠ 0 → 0 < ρ → (∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → QΓ.eval (x * √(q v))⁻¹ * Γ x = PΓ.eval (x * √(q v))⁻¹) →
  ∃ σ'', EntireFunctionIdentities (q v) σ'' Pg Qg PΓ QΓ A bR (fun s => B (1 - s)) (fun s => bL (1 - s)) ζ fun s => j (1 - s)
def SeriesRationalityNearZero : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (S' : Finset (Pl k)) (a' : Sys k) e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ Pg Qg A B Z c b σ' (K K' : ℕ) (ρ : ℝ) (f f' : ℂ → ℂ), EntireGlobalIntegrals v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ → GJi v S' a' e ζ Pg Qg A B Z c b σ' →
  ‖ζ‖ = 1 → E₁ ≠ 0 → E₃ ≠ 0 → 0 < ρ → DifferentiableOn ℂ f (Metric.ball 0 ρ) → DifferentiableOn ℂ f' (Metric.ball 0 ρ) → (∀ x, x ≠ 0 → ‖x‖ < ρ → f x = x ^ K * Γ x ∧ f' x = x ^ K' * Γ' x) →
  ∃ (PΓ QΓ : ℂ[X]) (ρ' : ℝ), PΓ ≠ 0 ∧ QΓ ≠ 0 ∧ 0 < ρ' ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ' → QΓ.eval (x * √(q v))⁻¹ * Γ x = PΓ.eval (x * √(q v))⁻¹
def St_pair : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) μv V (Y : RealIsobaricSum k) (o' : Fin Y.r → ℂ → ℤ),
  0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) → AA c S a Φ → AA (-c) S b Ξ → WhittakerFactorsAtPlace₂ v c Φ w κ → WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ' → (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → IsCongruenceRightInvariant v t₀ w → IsCongruenceRightInvariant v t₀ w' →
  LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (a u) (b u))) → (∀ i, HasRationalZetaIntegral v (Y.f i) (o' i)) → ∃ (PΓ QΓ : ℂ[X]) (ρ : ℝ), PΓ ≠ 0 ∧ QΓ ≠ 0 ∧ 0 < ρ ∧
    (∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → QΓ.eval (x * √(q v))⁻¹ * LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) (fun _ => 1) x = PΓ.eval (x * √(q v))⁻¹) ∧
    ∀ z ≠ 0, (PΓ.rootMultiplicity z⁻¹ : ℤ) - QΓ.rootMultiplicity z⁻¹ = ∑ i, o' i (z * (q v ^ Y.x i : ℝ))

end GeneralLinearForms.GammaMultiplicativity
