import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.HeckeOperatorBlocks

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem integrable_and_integral_finsum_mem {α Q : Type} [MeasurableSpace α] {μ : Measure α} (O : Set Q) (hO : O.Finite) (f : Q → α → ℂ)
    (hf : ∀ q ∈ O, Integrable (f q) μ) :
    Integrable (fun a => ∑ᶠ q ∈ O, f q a) μ ∧ ∫ a, ∑ᶠ q ∈ O, f q a ∂μ = ∑ᶠ q ∈ O, ∫ a, f q a ∂μ := by
  have e : (fun a => ∑ᶠ q ∈ O, f q a) = fun a => ∑ q ∈ hO.toFinset, f q a :=
    funext fun a => finsum_mem_eq_finite_toFinset_sum _ hO
  have hf' : ∀ q ∈ hO.toFinset, Integrable (f q) μ := fun q hq => hf q (hO.mem_toFinset.1 hq)
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hO]
  exact ⟨integrable_finsetSum _ hf', integral_finsetSum _ hf'⟩

theorem finsum_mem_comm_of_finite {Q R : Type} (O : Set Q) (P : Set R) (hO : O.Finite) (hP : P.Finite) (f : Q → R → ℂ) :
    ∑ᶠ q ∈ O, ∑ᶠ r ∈ P, f q r = ∑ᶠ r ∈ P, ∑ᶠ q ∈ O, f q r := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hP]
  exact Finset.sum_comm

theorem finsum_mem_mul_const {Q : Type} (O : Set Q) (hO : O.Finite) (f : Q → ℂ) (c : ℂ) :
    (∑ᶠ q ∈ O, f q) * c = ∑ᶠ q ∈ O, f q * c := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ hO, Finset.sum_mul]

theorem esymm_map_mul (s : Multiset ℂ) (c : ℂ) (p : ℕ) : (s.map (· * c)).esymm p = c ^ p * s.esymm p := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.sum_map_mul_left.symm]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  simp only [Function.comp_apply]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    (Multiset.mem_powersetCard.1 ht).2, mul_comm]

theorem expo (p1 p2 i l : ℕ) (h1 : p1 ≤ i) (h2 : p2 ≤ l) :
    2 * (p1 * (l - p2)) + p1 * (i - p1) + i * p2 + p2 * (l - p2) = l * p1 + (p1 + p2) * (i + l - (p1 + p2)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  have e1 : p1 + a + (p2 + b) - (p1 + p2) = a + b := by omega
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, e1]
  ring

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem hasModerateGrowthOfOrder_mul_right (hH : AdelicHeightRules k n) {r : ℕ} {Θ : G k n → ℂ} (h : HasModerateGrowthOfOrder r Θ) (x : G k n) : HasModerateGrowthOfOrder r (fun g => Θ (g * x)) := by
  obtain ⟨hc, C, hC⟩ := h
  refine ⟨hc.comp (continuous_mul_const x), max C 0 * hh x ^ r, fun g => ?_⟩
  calc ‖Θ (g * x)‖ ≤ C * hh (g * x) ^ r := hC _
    _ ≤ max C 0 * hh (g * x) ^ r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_trans zero_le_one (hH.one _).1) _)
    _ ≤ max C 0 * (hh g * hh x) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (hH.one _).1) ((hH.one g).2.2.2 x) r)
          (le_max_right _ _)
    _ = max C 0 * hh x ^ r * hh g ^ r := by rw [mul_pow]; ring

end

section
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem parabolicInvariant_tr {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ} (h : PP z c Θ) (x : G k (i + l)) :
    PP (i := i) (l := l) z c (fun g => Θ (g * x)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun u g => ?_, fun γ γ' g => ?_, fun g => ?_⟩
  · simp only; rw [mul_assoc, h1]
  · simp only; rw [mul_assoc, h2]
  · simp only; rw [mul_assoc, h3]

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
