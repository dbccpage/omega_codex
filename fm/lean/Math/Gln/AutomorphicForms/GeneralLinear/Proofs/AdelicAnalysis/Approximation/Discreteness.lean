import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.FundamentalDomain

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicStrongApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k]

theorem dense (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) :
    DenseRange (fun x : k × EE k => algebraMap k (Ad k) x.1 + infiniteInclusion x.2) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro t ht
  have hU : {d : Ad k | x - d ∈ t} ∈ 𝓝 (0 : Ad k) := by
    have hc : Continuous fun d : Ad k => x - d := continuous_const.sub continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa using ht)
  obtain ⟨ε, N, hε, hN, hU'⟩ := hb.nhd _ hU
  have hNu : IsUnit (N : Ad k) := by
    have : (N : Ad k) = algebraMap k (Ad k) (N : k) := by simp
    rw [this]; exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hN)).map _
  have hinv : (N : Ad k) * ↑hNu.unit⁻¹ = 1 := hNu.mul_val_inv
  obtain ⟨η, hη⟩ := exists_rational_add_integralAdele hb (↑hNu.unit⁻¹ * x)
  set z := algebraMap k (Ad k) η + ↑hNu.unit⁻¹ * x with hz
  set y := z - infiniteInclusion (pinf z) with hyd
  have hpy : pinf y = 0 := by rw [hyd, map_sub, (hb.infiniteEmbeddingComponents _).1, sub_self]
  have hy : y ∈ box ε := ⟨by rw [hpy, norm_zero]; exact hε.le, fun v => by
    rw [hyd, map_sub, (hb.infiniteEmbeddingComponents _).2 v, sub_zero]; exact hη v⟩
  have h1 := hU' y hy
  refine ⟨x - (N : Ad k) * y, h1, ⟨(-(N : k) * η, N • pinf z), ?_⟩⟩
  show algebraMap k (Ad k) (-(N : k) * η) + infiniteInclusion (N • pinf z) = x - (N : Ad k) * y
  rw [map_nsmul, nsmul_eq_mul, map_mul, map_neg, map_natCast, hyd, hz]
  linear_combination x * hinv

theorem fin (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (K : Set (Ad k)) (hK : IsCompact K) :
    {ξ : k | algebraMap k (Ad k) ξ ∈ K}.Finite := by
  have hcov : K ⊆ ⋃ n : ℕ, {x : Ad k | IsIntegralAdele₂ (((n + 1 : ℕ) : Ad k) * x)} := fun x _ => by
    obtain ⟨N, hN, h⟩ := hb.den x
    exact Set.mem_iUnion.mpr ⟨N - 1, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)]⟩
  have hop : ∀ n : ℕ, IsOpen {x : Ad k | IsIntegralAdele₂ (((n + 1 : ℕ) : Ad k) * x)} := fun n =>
    hb.opn.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hop hcov
  set M : ℕ := ∏ i ∈ t, (i + 1) with hMd
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i
  have itg_nat : ∀ n : ℕ, IsIntegralAdele₂ (n : Ad k) := fun n v => by
    rw [map_natCast, norm_le_one_iff_valued_le_one₅ hb]; exact val_nat_le v n
  have itg_mul : ∀ {a c : Ad k}, IsIntegralAdele₂ a → IsIntegralAdele₂ c → IsIntegralAdele₂ (a * c) := fun ha hc v => by
    rw [map_mul, norm_mul]; exact mul_le_one₀ (ha v) (norm_nonneg _) (hc v)
  have hKM : ∀ x ∈ K, IsIntegralAdele₂ ((M : Ad k) * x) := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ : ∃ i ∈ t, IsIntegralAdele₂ (((i + 1 : ℕ) : Ad k) * x) := by simpa using ht hx
    have : (M : Ad k) * x = ((∏ j ∈ t.erase i, (j + 1) : ℕ) : Ad k) * (((i + 1 : ℕ) : Ad k) * x) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ hi]
    rw [this]; exact itg_mul (itg_nat _) hx'
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hK.image hb.cont.1).isBounded
  have hfin := NumberField.Embeddings.finite_of_norm_le (K := k) (A := ℂ) ((M : ℝ) * R)
  refine (hfin.image (fun y : k => y / M)).subset ?_
  intro ξ hξ
  refine ⟨(M : k) * ξ, ⟨?_, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, ho⟩ := (hb.alg ((M : k) * ξ)).2.2.mp (by rw [map_mul, map_natCast]; exact hKM _ hξ)
    rw [← ho]; exact RingOfIntegers.isIntegral_coe o
  · rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have h1 : ‖φ ξ‖ = mixedEmbedding.normAtPlace (InfinitePlace.mk φ) (mixedEmbedding k ξ) := by
      rw [mixedEmbedding.normAtPlace_apply, InfinitePlace.apply]
    have h2 : mixedEmbedding.normAtPlace (InfinitePlace.mk φ) (mixedEmbedding k ξ) ≤ ‖mixedEmbedding k ξ‖ := by
      rw [mixedEmbedding.norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w (mixedEmbedding k ξ)) (Finset.mem_univ (InfinitePlace.mk φ))
    have h3 : ‖mixedEmbedding k ξ‖ ≤ R := by rw [← (hb.alg ξ).1]; exact hR _ ⟨_, hξ, rfl⟩
    gcongr
    linarith
  · show (M : k) * ξ / M = ξ
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM0)

end GeneralLinearForms.Proofs₂.AdelicStrongApproximation
