import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.MeanValueSeriesProperties
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

def Mono : Prop := ∀ B : Places, B.HasBoundedNormMultiplicity → (∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p ∧ pl (bar p) = pl p ∧ 2 ≤ nm p) ∧
  (∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite ∧ {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite) ∧
  (∀ x > (1 : ℝ), Summable fun p : B.P => (nm p : ℝ) ^ (-x)) ∧
  (∀ μ μ' : B.P →₀ ℕ, len (μ + μ') = len μ * len μ' ∧ 1 ≤ len μ ∧ ∀ a, mono a (μ + μ') = mono a μ * mono a μ') ∧
  (∀ (μ : B.P →₀ ℕ) a u, mono (sh a u) μ = mono a μ * (len μ : ℂ) ^ (-u)) ∧
  (∀ a a' : B.P → ℂ, pr a a' = pr a' a) ∧
  (∀ a a' : B.P → ℂ, Summable (fun p => ‖a p‖ ^ 2) → Summable (fun p => ‖a' p‖ ^ 2) →
    Summable (fun p => ‖a p * a' (bar p)‖) ∧ ‖pr a a'‖ ^ 2 ≤ nsq a * nsq a') ∧
  ∀ l : B.P → ℂ, Summable (fun p => ‖l p‖) → HasSum (fun μ : B.P →₀ ℕ => mono l μ / (fact μ : ℂ)) (exp (∑' p, l p)) ∧
    HasSum (fun μ : B.P →₀ ℕ => ‖mono l μ‖ / (fact μ : ℝ)) (Real.exp (∑' p, ‖l p‖))
def FormalExponentialProperties : Prop := ∀ (B : Places) (R : Type) [CommRing R] [Algebra ℂ R],
  (∀ L L' : MvPowerSeries B.P R, MvPowerSeries.coeff 0 L = 0 → MvPowerSeries.coeff 0 L' = 0 →
    powerSeriesExp (L + L') = powerSeriesExp L * powerSeriesExp L') ∧ powerSeriesExp (0 : MvPowerSeries B.P R) = 1 ∧
  (∀ (L : MvPowerSeries B.P R) μ (n : ℕ), MvPowerSeries.coeff 0 L = 0 → μ.sum (fun _ k => k) ≤ n →
    MvPowerSeries.coeff μ (powerSeriesExp L) = ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k)) ∧
  (∀ (l : B.P → R) μ, MvPowerSeries.coeff μ (powerSeriesExp (lin l)) = ((fact μ : ℂ)⁻¹) • μ.prod fun p k => l p ^ k) ∧
  ∀ (X : Type) (l : B.P → X → ℂ) μ (x : X),
    MvPowerSeries.coeff μ (QuadraticExpSeries l) x = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p x)
def Poly : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), B.toPlaces.HasBoundedNormMultiplicity → W.A3 c → IsProbabilityMeasure W.μK ∧ ∀ i,
  Monotone (W.LenK i) ∧ Monotone (W.Len i) ∧ (∀ p g, W.x i (bar p) g = conj (W.x i p g) ∧ ‖W.x i p g‖ ≤ W.N + 1) ∧
  (∀ l, ∀ f ∈ W.LenK i l, Measurable f ∧ (∃ M, ∀ g, ‖f g‖ ≤ M) ∧ star f ∈ W.LenK i l ∧ (fun z : W.Pt i => f z.2) ∈ W.Len i l ∧
    ∀ l', ∀ f' ∈ W.LenK i l', f * f' ∈ W.LenK i (l * l')) ∧
  (∀ l, ∀ f ∈ W.Len i l, Measurable f ∧ (∃ M, ∀ z, ‖f z‖ ≤ M) ∧ star f ∈ W.Len i l ∧ (∀ o, (fun g => f (o, g)) ∈ W.LenK i l) ∧
    (∀ p ≥ (1 : ℝ), ∀ o, W.integralLpNorm p (fun g => f (o, g)) ≤ W.nrm i p f) ∧ ∀ l', ∀ f' ∈ W.Len i l', f * f' ∈ W.Len i (l * l') ∧
      W.nrm i 2 (f + f') ≤ W.nrm i 2 f + W.nrm i 2 f' ∧ W.nrm i 2 (f * f') ≤ W.nrm i 4 f * W.nrm i 4 f') ∧
  (∀ l, Module.Finite ℂ (W.Len i l)) ∧
  ∀ l : B.P → W.Pt i → ℂ, (∀ p, pl p ∉ W.S → l p ∈ W.Len i (nm p)) → ∀ μ : B.P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ W.S) →
    MvPowerSeries.coeff μ (QuadraticExpSeries l) ∈ W.Len i (len μ)
def Triv : Prop := ∀ B : Places, B.HasBoundedNormMultiplicity → ∀ M x ε : ℝ, 0 ≤ x → 0 < ε → ∃ K, ∀ (l a : B.P → ℂ) (Y : ℝ) (s : Finset (B.P →₀ ℕ)), 1 ≤ Y →
  (∀ p, ‖l p‖ ≤ M ∧ ‖a p‖ ≤ M * (nm p : ℝ) ^ x) → (∀ μ ∈ s, (len μ : ℝ) ≤ Y) →
  ∑ μ ∈ s, ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤ K * Y ^ (1 + x + ε) ∧ ∑ μ ∈ s, ‖mono a μ‖ / fact μ ≤ K * Y ^ (1 + x + ε)
def Mean : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), B.toPlaces.HasBoundedNormMultiplicity → W.A3 c → 0 < c.ϑ ∧ ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l,
  (∀ a, (Function.support a).Finite → W.placewiseMean i f a = ∫ g, f g * W.NormalizedExponentialFunction i a g ∂W.μK) ∧ W.placewiseMean i f 0 = ∫ g, f g ∂W.μK ∧
  (∀ f' ∈ W.LenK i l, ∀ (s : ℂ) (M : ℝ) a, (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
    W.placewiseMean i (s • f + f') a = s * W.placewiseMean i f a + W.placewiseMean i f' a) ∧
  (∀ (Z : Type) [TopologicalSpace Z] (U : Set Z) (a : Z → B.P → ℂ) (M : ℝ), (∀ p, ContinuousOn (fun z => a z p) U) →
    (∀ z ∈ U, ∀ p, ‖a z p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → ContinuousOn (fun z => W.placewiseMean i f (a z)) U) ∧
  ∀ (U : Set ℂ) (a : ℂ → B.P → ℂ) (M : ℝ), IsOpen U → (∀ p, DifferentiableOn ℂ (fun z => a z p) U) →
    (∀ z ∈ U, ∀ p, ‖a z p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → DifferentiableOn ℂ (fun z => W.placewiseMean i f (a z)) U
def ContinuousOnLine {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ : ℝ) (Φ : List (Ptc B) → ℂ) : Prop :=
  ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → Continuous fun t : Fin k → ℝ => Φ (List.ofFn fun a => (π a, σ + t a * I))
def ComplexMeasureProperties : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ i, {π | W.Pool c i π}.Finite ∧
  Differentiable ℂ (W.χ c i) ∧ (∀ s : ℂ, |s.re| ≤ 1 / 2 → ‖W.χ c i s‖ ≤ 2 ∧ W.χ c i (conj s) = conj (W.χ c i s) ∧
    (5 / 2 * W.H c i ≤ |s.im| → ‖W.χ c i s‖ ≤ 8 * W.H c i * Real.exp (-(W.H c i) ^ 2 / 4))) ∧
  ∀ σ, 0 < σ → σ ≤ 2 * c.y →
    (∀ (Φ Ψ : List (Ptc B) → ℂ) (s : ℂ), ContinuousOnLine W c i σ Φ → ContinuousOnLine W c i σ Ψ →
      W.nu c i σ (fun cf => s * Φ cf + Ψ cf) = s * W.nu c i σ Φ + W.nu c i σ Ψ) ∧
    ∀ (U : Type) [MeasurableSpace U] (m : Measure U) [SigmaFinite m] (Φ : U → List (Ptc B) → ℂ) (b : U → ℝ), Integrable b m →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        Measurable (fun x : U × (Fin k → ℝ) => Φ x.1 (List.ofFn fun a => (π a, σ + x.2 a * I))) ∧
        ∀ u (t : Fin k → ℝ), k ≤ c.R → (∀ a, |t a| ≤ 3 * W.H c i) → ‖Φ u (List.ofFn fun a => (π a, σ + t a * I))‖ ≤ b u) →
      Integrable (fun u => W.nu c i σ (Φ u)) m ∧ ∫ u, W.nu c i σ (Φ u) ∂m = W.nu c i σ fun cf => ∫ u, Φ u cf ∂m
def Point : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ i, ∃ o₀ : W.Ω i, (∀ α cf o, W.Γs i α cf o = 1) ∧
  (∀ f : W.Ω i → ℂ, ∫ o, f o ∂W.μΩ i = f o₀) ∧ ∀ f : W.Pt i → ℂ, (∀ p, W.nrm i p f = W.integralLpNorm p fun g => f (o₀, g)) ∧
    (∀ l, f ∈ W.Len i l ↔ (fun g => f (o₀, g)) ∈ W.LenK i l) ∧ (∀ a, W.mean i f a = W.placewiseMean i (fun g => f (o₀, g)) a) ∧
    W.E₀ i f = ∫ g, f (o₀, g) ∂W.μK
def MeanValueBasicProperties : Prop := Mono ∧ FormalExponentialProperties ∧ Poly ∧ Triv ∧ Mean ∧ ComplexMeasureProperties ∧ Point
end ArtinGalois.MeanValueSeriesProperties
