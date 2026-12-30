import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.DataExistence
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

section
variable {H : Type} [Group H]
def cv (μ μ' : H →₀ ℂ) : H →₀ ℂ := μ.sum fun y c => μ'.sum fun y' c' => Finsupp.single (y * y') (c * c')

theorem act_single (y : H) (c : ℂ) (φ : H → ℂ) (g : H) : act (Finsupp.single y c) φ g = c * φ (g * y) := by
  unfold act; rw [Finsupp.sum_single_index]; simp

theorem act_sum_apply {ι : Type} (s : Finset ι) (f : ι → H →₀ ℂ) (φ : H → ℂ) (g : H) :
    act (∑ i ∈ s, f i) φ g = ∑ i ∈ s, act (f i) φ g := by
  unfold act
  exact (Finsupp.sum_finset_sum_index (fun _ => by simp) (fun _ _ _ => by ring)).symm

theorem act_convolution_eq_act_act (μ μ' : H →₀ ℂ) (φ : H → ℂ) : act (cv μ μ') φ = act μ (act μ' φ) := by
  funext g
  unfold cv
  rw [Finsupp.sum, act_sum_apply, show act μ (act μ' φ) g = ∑ y ∈ μ.support, μ y * act μ' φ (g * y) from rfl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum, act_sum_apply, show act μ' φ (g * y) = ∑ y' ∈ μ'.support, μ' y' * φ (g * y * y') from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [act_single, mul_assoc g]; ring

theorem mem_support_convolution {μ μ' : H →₀ ℂ} {z : H} (hz : z ∈ (cv μ μ').support) : ∃ y ∈ μ.support, ∃ y' ∈ μ'.support, z = y * y' := by
  have h1 := Finsupp.support_sum hz
  rw [Finset.mem_biUnion] at h1
  obtain ⟨y, hy, h1⟩ := h1
  have h2 := Finsupp.support_sum h1
  rw [Finset.mem_biUnion] at h2
  obtain ⟨y', hy', h2⟩ := h2
  have h3 := Finsupp.support_single_subset h2
  exact ⟨y, hy, y', hy', by simpa using h3⟩
end

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem supportedInBlock_convolution_of_subset {S₁ S₂ S₃ : Finset (Pl k)} {μ μ' : G k (m + 1) →₀ ℂ} (h : IsSupportedOnEmbeddedSubgroup S₁ μ) (h' : IsSupportedOnEmbeddedSubgroup S₂ μ') (s₁ : S₁ ⊆ S₃) (s₂ : S₂ ⊆ S₃) :
    IsSupportedOnEmbeddedSubgroup S₃ (cv μ μ') := by
  intro z hz
  obtain ⟨y, hy, y', hy', rfl⟩ := mem_support_convolution hz
  obtain ⟨a, ha, rfl⟩ := h y hy
  obtain ⟨b, hb, rfl⟩ := h' y' hy'
  refine ⟨a * b, ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun v hv => ?_⟩, (map_mul _ _ _).symm⟩
  rw [map_mul, ha.2 v (fun e => hv (by exact_mod_cast s₁ (by exact_mod_cast e))), hb.2 v (fun e => hv (by exact_mod_cast s₂ (by exact_mod_cast e))), one_mul]

theorem supportedInBlock_mono {S₁ S₃ : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (h : IsSupportedOnEmbeddedSubgroup S₁ μ) (s₁ : S₁ ⊆ S₃) : IsSupportedOnEmbeddedSubgroup S₃ μ := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := h z hz
  exact ⟨a, ⟨ha.1, fun v hv => ha.2 v (fun e => hv (by exact_mod_cast s₁ (by exact_mod_cast e)))⟩, rfl⟩

def muQ (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) : G k (m + 1) →₀ ℂ :=
  ∑ j ∈ Q.support, Finsupp.single (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) (Q.coeff j)

theorem polynomialOperator_eq_act_measure (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) (F : G k (m + 1) → ℂ) : opQ u₁ ϖ₁ Q F = act (muQ u₁ ϖ₁ Q) F := by
  funext x
  unfold opQ muQ
  rw [act_sum_apply, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (act_single _ _ _ _).symm

theorem supportedInBlock_singleton_polynomialMeasure (c : St_cmp) (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) : IsSupportedOnEmbeddedSubgroup {u₁} (muQ (m := m) u₁ ϖ₁ Q) := by
  intro z hz
  have h1 := Finsupp.support_finset_sum hz
  rw [Finset.mem_biUnion] at h1
  obtain ⟨j, _, h1⟩ := h1
  have h2 := Finsupp.support_single_subset h1
  refine ⟨finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j), ⟨((c k m).jF u₁ _).1, fun w hw => ((c k m).jF u₁ _).2.2 w (by simpa using hw)⟩, by simpa using h2⟩

theorem modulus_mul_and_norm_le {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') :
    IsModulus₂ S (M * M') ∧ ∀ u, ‖pv u (M * M').val‖ ≤ ‖pv u M.val‖ ∧ ‖pv u (M * M').val‖ ≤ ‖pv u M'.val‖ := by
  have e : ∀ u, ‖pv u (M * M').val‖ = ‖pv u M.val‖ * ‖pv u M'.val‖ := fun u => by rw [Units.val_mul, map_mul, norm_mul]
  refine ⟨⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul], fun u => ?_, fun u hu => by rw [e, h.2.2 u hu, h'.2.2 u hu, one_mul]⟩, fun u => ⟨?_, ?_⟩⟩
  · rw [e]; exact mul_le_one₀ (h.2.1 u) (norm_nonneg _) (h'.2.1 u)
  · rw [e]; exact mul_le_of_le_one_right (norm_nonneg _) (h'.2.1 u)
  · rw [e]; exact mul_le_of_le_one_left (norm_nonneg _) (h.2.1 u)

end GeneralLinearForms.Proofs₂.TestVectorExistence
