import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def St_3l : Prop := ∀ (F : ℂ → ℂ) (R C : ℝ), 0 < R → DiffContOnCl ℂ F {z | |z.re| < R} → (∃ B, ∀ z : ℂ, |z.re| < R → ‖F z‖ ≤ B) →
  (∀ z : ℂ, |z.re| = R → ‖F z‖ ≤ C) → ∀ z : ℂ, |z.re| ≤ R → ‖F z‖ ≤ C
def St_strip : Prop := ∀ (X : Type) [TopologicalSpace X] (D : Set X) (R : ℝ) (G : ℂ → X → ℂ) (F : X → ℂ → ℂ), 0 < R → Dense D →
  (∀ g ∈ D, Differentiable ℂ (F g) ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖F g z‖ ≤ B) ∧ ∀ z : ℂ, |z.re| = R → F g z = G z g) →
  (∀ g₀, ∀ ε > 0, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, ∀ z : ℂ, |z.re| = R → ‖G z g - G z g₀‖ ≤ ε) →
  ∃ Θ : X → ℂ → ℂ, (∀ g, DiffContOnCl ℂ (Θ g) {z | |z.re| < R} ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖Θ g z‖ ≤ B) ∧ ∀ z : ℂ, |z.re| = R → Θ g z = G z g) ∧
    (∀ g ∈ D, ∀ z : ℂ, |z.re| ≤ R → Θ g z = F g z) ∧ ContinuousOn (fun p : X × ℂ => Θ p.1 p.2) {p | |p.2.re| ≤ R}

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
instance : MeasurableSpace (GL (Fin n) (EE k)) := borel _
instance : BorelSpace (GL (Fin n) (EE k)) := ⟨rfl⟩
def IsSmoothNormedVector {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (ρ : GL (Fin n) (EE k) →* (B →L[ℂ] B)) (φ : B) : Prop :=
  ∀ r : ℕ, ContDiffAt ℝ r (fun y : Matrix (Fin n) (Fin n) (EE k) => if h : IsUnit y then ρ h.unit φ else 0) 1
structure IsHolomorphicStripFamily (R : ℝ) (Θ : G k n → ℂ → ℂ) : Prop where
  cont : ContinuousOn (fun p : G k n × ℂ => Θ p.1 p.2) {p | |p.2.re| ≤ R}
  hol : ∀ g, DifferentiableOn ℂ (Θ g) {z | |z.re| < R}
  mg : ∃ (C : ℝ) (r : ℕ), ∀ g (z : ℂ), |z.re| ≤ R → ‖Θ g z‖ ≤ C * hh g ^ r
end

def FourierCoefficientsOfFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (R : ℝ) (Θ : G k n → ℂ → ℂ) (c : k) (p : ℕ), 0 < R → IsHolomorphicStripFamily R Θ → IsHolomorphicStripFamily R fun g z => co c p (fun h => Θ h z) g
def ArchimedeanHaarUnimodular : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), (∃ ν : Measure (GL (Fin n) (EE k)), ν.IsHaarMeasure) ∧
  ∀ ν : Measure (GL (Fin n) (EE k)), ν.IsHaarMeasure → ν.IsMulRightInvariant ∧ ν.IsInvInvariant ∧ SigmaFinite ν
def ArchimedeanKirillovLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (c : k) (ε : ℝ), c ≠ 0 → 0 < ε → ∃ a : GL (Fin m) (EE k) → ℂ, Continuous a ∧ a 1 = 1 ∧
  (∀ u h, Uni u → a (u * h) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * a h) ∧
  (∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t) ∧
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (ρ : GL (Fin (m + 1)) (EE k) →* (B →L[ℂ] B)) (C : ℝ) (r : ℕ) (φ : B),
   (∀ y, ‖ρ y‖ ≤ C * nm y ^ r) → IsSmoothNormedVector ρ φ → ∃ φ', IsSmoothNormedVector ρ φ' ∧ ∀ Λ : B →L[ℂ] ℂ,
    (∀ u w, Uni u → Λ (ρ u w) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * Λ w) → ∀ h, Λ (ρ (up m.le_succ h) φ') = a h * Λ φ
def GardingSmoothVectorDensity : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (ρ : GL (Fin n) (EE k) →* (B →L[ℂ] B))
  (v : B) (δ : ℝ), Continuous (fun g => ρ g v) → 0 < δ → ∃ w, IsSmoothNormedVector ρ w ∧ ∀ S : Set B, IsClosed S → Convex ℝ S → (∀ g, ‖g.val - 1‖ ≤ δ → ρ g v ∈ S) → w ∈ S
def SmoothVectorFiniteDifferenceBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] (ρ : GL (Fin n) (EE k) →* (B →L[ℂ] B)) (C : ℝ) (r : ℕ) (φ : B),
  (∀ y, ‖ρ y‖ ≤ C * nm y ^ r) → IsSmoothNormedVector ρ φ → ∀ N : ℕ, ∃ C' : ℝ, ∀ y, ‖y.val - 1‖ ≤ 1 / 2 → ‖((ρ y - 1) ^ N) φ‖ ≤ C' * ‖y.val - 1‖ ^ N
def St_l1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (n r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure],
  ∃ ρ : GL (Fin n) (EE k) →* (Lp ℂ 1 (ν.withDensity fun x => ENNReal.ofReal (nm x ^ r)) →L[ℂ] Lp ℂ 1 (ν.withDensity fun x => ENNReal.ofReal (nm x ^ r))),
   (∀ y f, ρ y f =ᵐ[ν.withDensity fun x => ENNReal.ofReal (nm x ^ r)] fun x => f (y⁻¹ * x)) ∧ (∀ y, ‖ρ y‖ ≤ nm y ^ r) ∧
   ∀ (b : GL (Fin n) (EE k) → ℂ) (hb : MemLp b 1 (ν.withDensity fun x => ENNReal.ofReal (nm x ^ r))), Continuous b → HasCompactSupport b → Continuous fun g => ρ g (hb.toLp b)
def St_kern : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (c : k) (r : ℕ) (ε : ℝ) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure], c ≠ 0 → 0 < ε →
  ∃ (β : GL (Fin (m + 1)) (EE k) → ℝ) (κ : GL (Fin (m + 1)) (EE k) → ℂ) (a : GL (Fin m) (EE k) → ℂ),
  Measurable β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x ≠ 0 → ‖x.val - 1‖ ≤ ε) ∧ ∫ x, β x ∂ν = 1 ∧ Measurable κ ∧
  (∀ N : ℕ, ∃ C : ℝ, ∀ y : GL (Fin (m + 1)) (EE k), ‖y.val - 1‖ ≤ 1 / 2 →
    ∫⁻ x, ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ENNReal.ofReal (C * ‖y.val - 1‖ ^ N)) ∧
  Continuous a ∧ a 1 = 1 ∧ (∀ u h, Uni u → a (u * h) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * a h) ∧
  (∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t) ∧
  ∀ (W : GL (Fin (m + 1)) (EE k) → ℂ) (C : ℝ), Continuous W → (∀ x, ‖W x‖ ≤ C * nm x ^ r) → (∀ u x, Uni u → W (u * x) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * W x) →
    ∀ h, ∫ x, W (up m.le_succ h * x) * κ x ∂ν = a h * ∫ x, W x * β x ∂ν

end GeneralLinearForms.EisensteinSums
