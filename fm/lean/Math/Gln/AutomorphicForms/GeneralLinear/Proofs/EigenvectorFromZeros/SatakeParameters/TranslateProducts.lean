import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Extension
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

section
variable {H : Type} [Group H]
def cv (μ μ' : H →₀ ℂ) : H →₀ ℂ := μ.sum fun y c => μ'.sum fun y' c' => Finsupp.single (y * y') (c * c')

theorem act_single (y : H) (c : ℂ) (φ : H → ℂ) (g : H) : act (Finsupp.single y c) φ g = c * φ (g * y) := by
  unfold act; rw [Finsupp.sum_single_index]; simp

theorem act_finset_sum {ι : Type} (s : Finset ι) (f : ι → H →₀ ℂ) (φ : H → ℂ) (g : H) :
    act (∑ i ∈ s, f i) φ g = ∑ i ∈ s, act (f i) φ g := by
  unfold act
  exact (Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)).symm

theorem act_convolution₂ (μ μ' : H →₀ ℂ) (φ : H → ℂ) : act (cv μ μ') φ = act μ (act μ' φ) := by
  funext g
  unfold cv
  rw [Finsupp.sum, act_finset_sum, show act μ (act μ' φ) g = ∑ y ∈ μ.support, μ y * act μ' φ (g * y) from rfl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum, act_finset_sum, show act μ' φ (g * y) = ∑ y' ∈ μ'.support, μ' y' * φ (g * y * y') from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [act_single, mul_assoc g]; ring

theorem exists_mul_of_mem_support_convolution₂ {μ μ' : H →₀ ℂ} {z : H} (hz : z ∈ (cv μ μ').support) : ∃ y ∈ μ.support, ∃ y' ∈ μ'.support, z = y * y' := by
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

theorem supportedInBlock_convolution {S₁ S₂ S₃ : Finset (Pl k)} {μ μ' : G k (m + 1) →₀ ℂ} (h : IsSupportedOnEmbeddedSubgroup S₁ μ) (h' : IsSupportedOnEmbeddedSubgroup S₂ μ') (s₁ : S₁ ⊆ S₃) (s₂ : S₂ ⊆ S₃) :
    IsSupportedOnEmbeddedSubgroup S₃ (cv μ μ') := by
  intro z hz
  obtain ⟨y, hy, y', hy', rfl⟩ := exists_mul_of_mem_support_convolution₂ hz
  obtain ⟨a, ha, rfl⟩ := h y hy
  obtain ⟨b, hb, rfl⟩ := h' y' hy'
  refine ⟨a * b, ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun v hv => ?_⟩, (map_mul _ _ _).symm⟩
  rw [map_mul, ha.2 v (fun e => hv (by exact_mod_cast s₁ (by exact_mod_cast e))), hb.2 v (fun e => hv (by exact_mod_cast s₂ (by exact_mod_cast e))), one_mul]

def muQ (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) : G k (m + 1) →₀ ℂ :=
  ∑ j ∈ Q.support, Finsupp.single (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) (Q.coeff j)

theorem polynomialOperator_eq_act (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) (F : G k (m + 1) → ℂ) : opQ u₁ ϖ₁ Q F = act (muQ u₁ ϖ₁ Q) F := by
  funext x
  unfold opQ muQ
  rw [act_finset_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (act_single _ _ _ _).symm

theorem supportedInBlock_polynomialMeasure (c : St_cmp) (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) : IsSupportedOnEmbeddedSubgroup {u₁} (muQ (m := m) u₁ ϖ₁ Q) := by
  intro z hz
  have h1 := Finsupp.support_finsetSum hz
  rw [Finset.mem_biUnion] at h1
  obtain ⟨j, _, h1⟩ := h1
  have h2 := Finsupp.support_single_subset h1
  refine ⟨finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j), ⟨((c k m).jF u₁ _).1, fun w hw => ((c k m).jF u₁ _).2.2 w (by simpa using hw)⟩, by simpa using h2⟩

theorem blockCompact_invariant_act (c : St_cmp) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ) {u : Pl k} (hu : u ∉ S') {F : G k (m + 1) → ℂ}
    (h : IsSmallerCompactInvariant u F) : IsSmallerCompactInvariant u (act μ F) := fun κ hκ g => by
  have := GeneralLinearForms.Proofs₂.ClosurePreservation.c_tr c hμ (F := F) (uh (finitePlaceEmbedding u κ))
    (fun u' hu' => by rw [localComponent_adelicBlockEmbed₂, ((c k m).jF u κ).2.2 u' (fun e => hu (e ▸ hu')), map_one]) 1 (fun g => by rw [h κ hκ, one_mul]) g
  rwa [one_mul] at this

def nu (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) (g : G k (m + 1)) : G k (m + 1) →₀ ℂ :=
  ∑ j ∈ Q.support, Finsupp.single (g * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) (Q.coeff j)

theorem nu_sum (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) (g : G k (m + 1)) (F : G k (m + 1) → ℂ) (x : G k (m + 1)) :
    ((nu u₁ ϖ₁ Q g).sum fun y e => e * F (x * y)) = opQ u₁ ϖ₁ Q F (x * g) := by
  show act (nu u₁ ϖ₁ Q g) F x = _
  unfold nu opQ
  rw [act_finset_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => by rw [act_single, mul_assoc]

theorem nu_supp (c : St_cmp) {u₁ : Pl k} (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) {S : Finset (Pl k)} (h1 : u₁ ∉ S) {g : G k (m + 1)}
    (hg : g ∈ Y1 (insert u₁ S)) : ∀ y ∈ (nu u₁ ϖ₁ Q g).support, y ∈ Y1 S := by
  intro y hy
  have h2 := Finsupp.support_finsetSum hy
  rw [Finset.mem_biUnion] at h2
  obtain ⟨j, _, h2⟩ := h2
  have h3 := Finsupp.support_single_subset h2
  rw [Finset.mem_singleton] at h3
  subst h3
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul, archComponent_adelicBlockEmbed, ((c k m).jF u₁ _).1, map_one, mul_one]; exact hg.1
  · rw [map_mul, localComponent_adelicBlockEmbed₂, ((c k m).jF u₁ _).2.2 u (fun e => h1 (e ▸ hu)), map_one, mul_one]
    exact hg.2 u (Finset.mem_insert_of_mem hu)

end GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
