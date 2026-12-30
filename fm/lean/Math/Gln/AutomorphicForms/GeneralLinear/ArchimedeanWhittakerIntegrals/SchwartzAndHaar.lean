import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def PiSchwartzFourierInversion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (ι : Type) [Fintype ι] (Φ : 𝓢(ι → 𝕜, ℂ)), ∃ Φ' : 𝓢(ι → 𝕜, ℂ),
  (∀ y, Φ' y = ∫ x, Φ x * ek (∑ i, x i * y i) ∂Measure.pi fun _ => μ) ∧ ∀ x, ∫ y, Φ' y * ek (∑ i, y i * x i) ∂(Measure.pi fun _ => μ) = Φ (-x)
def PartialFourierRapidDecay₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (ι F : Type) [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Ψ : 𝓢((ι → 𝕜) × F, ℂ)), Continuous (fun p : (ι → 𝕜) × F => ∫ z, Ψ (z, p.2) * ek (∑ i, z i * p.1 i) ∂Measure.pi fun _ => μ) ∧
  ∀ N : ℕ, ∃ C, ∀ (v : ι → 𝕜) (w : F), ‖∫ z, Ψ (z, w) * ek (∑ i, z i * v i) ∂Measure.pi fun _ => μ‖ * (1 + ‖v‖ + ‖w‖) ^ N ≤ C
def TriangularShearPreservesHaar : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (ι : Type) [Fintype ι] (rk : ι → ℕ) (s : ι → 𝕜)
  (G : ι → (ι → 𝕜) → 𝕜), (∀ i, s i = 1 ∨ s i = -1) → (∀ i, Measurable (G i)) → (∀ i u u', (∀ k, rk k < rk i → u k = u' k) → G i u = G i u') →
  MeasurePreserving (fun u i => s i * u i + G i u) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)
def cN {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (g : GL (Fin n) 𝕜) (p : {p : Fin n × Fin n // p.1 < p.2}) : 𝕜 := g.val p.1.1 p.1.2
def UnipotentCoordinatesHaarInvariant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ n : ℕ, (∀ u, Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) ∧
  (∀ y : GL (Fin n) 𝕜, Uni y → nN (cN y) = y) ∧ Continuous (nN : _ → GL (Fin n) 𝕜) ∧ MeasurePreserving (fun u => cN (nN u : GL (Fin n) 𝕜)⁻¹) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧
  ∀ y : GL (Fin n) 𝕜, Uni y → MeasurePreserving (fun u => cN (nN u * y)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧
    MeasurePreserving (fun u => cN (y * nN u)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)
def St_hg : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ n : ℕ, ∃ ν : Measure (GL (Fin n) 𝕜), ν.IsHaarMeasure ∧
  ν.IsMulRightInvariant ∧ ν.IsInvInvariant ∧ ∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F ν) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂ν

def IwasawaDecompositionExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (g : GL (Fin n) 𝕜), ∃ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y ∧ IsUnitaryGL o ∧ g = y * dg t * o
def LowerTriangularMinorBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y → IsUnitaryGL o → X = y * dg t * o → (∀ a b, a < b → X.val a b = 0) → ∀ j : Fin n,
  ∏ l ∈ Finset.univ.filter (j ≤ ·), ‖X.val l l‖ ≤ n.factorial * ∏ l ∈ Finset.univ.filter (j ≤ ·), ‖(t l).val‖ ∧
  ∀ k < j, ‖X.val j k‖ * ∏ l ∈ Finset.univ.filter (j < ·), ‖X.val l l‖ ≤ n.factorial * ∏ l ∈ Finset.univ.filter (j ≤ ·), ‖(t l).val‖
def BlockLowerTriangularMinors : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y → IsUnitaryGL o → X = y * dg t * o → (∀ a b, a < b → X.val a b = 0) → ∀ j : ℕ,
  (∀ a b : Fin n, j ≤ a.val → b.val < j → X.val a b = 0) → ∏ l ∈ Finset.univ.filter (j ≤ ·.val), ‖(t l).val‖ = ∏ l ∈ Finset.univ.filter (j ≤ ·.val), ‖X.val l l‖
def St_cc : Prop := ∀ (n : ℕ) (τ : Fin n → ℝ) (ρ : ℝ) (q : Fin n), (∀ i, 0 < τ i) → 1 ≤ ρ → (∀ i j : Fin n, i.val + 1 = j.val → τ i ≤ ρ * τ j) → τ q = 1 → ∀ j : Fin n,
  ∏ l ∈ Finset.univ.filter (j ≤ ·), τ l ≤ ρ ^ (n * n) * ∏ l ∈ Finset.univ.filter (q < ·), τ l

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
