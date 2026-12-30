import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.TrivialityCriterion
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.nondeg
variable {K : Type} [Field K] [NumberField K]

theorem nat_le (v : AdelicSymplecticBasics.Pl K) (n : ℕ) : ‖AdelicSymplecticBasics.toV v (n : K)‖ ≤ 1 := by
  simpa using SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (n : 𝓞 K)

theorem fact_small (v : AdelicSymplecticBasics.Pl K) (k : ℕ) (hk : Ideal.absNorm v.asIdeal ≤ k) :
    ‖AdelicSymplecticBasics.toV v (k.factorial : K)‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hN hk
  have hm : ((k.factorial : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    rw [ht, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have := SymplecticTransfer.IteratedFiniteDifferences.norm_pow_ideal v 1 _ (by simpa using hm)
  simpa using this

theorem infinitePlace_apply_nonneg (w : InfinitePlace K) (a : K) : 0 ≤ w a :=
  (norm_nonneg (w.embedding a)).trans_eq (InfinitePlace.norm_embedding_eq w a)

theorem seq (ρ : K) (hρ : ρ ≠ 0) (P : InfinitePlace K → Prop) (hP : ∀ w, P w → w ρ < 1) :
    ∃ α : ℕ → K, (∀ k, α k ≠ 0) ∧ (∀ w, P w → Tendsto (fun k => w (α k)) atTop (𝓝 0)) ∧
      ∀ v : AdelicSymplecticBasics.Pl K, ‖AdelicSymplecticBasics.toV v ρ‖ ≤ 1 →
        (∀ k, ‖AdelicSymplecticBasics.toV v (α k)‖ ≤ 1) ∧ Tendsto (fun k => ‖AdelicSymplecticBasics.toV v (α k)‖) atTop (𝓝 0) := by
  have ex : ∀ k : ℕ, ∃ m : ℕ, ∀ w, P w → ((k.factorial ^ k : ℕ) : ℝ) * (w ρ) ^ m < 1 / ((k : ℝ) + 1) := by
    intro k
    have : ∀ᶠ m : ℕ in atTop, ∀ w, P w → ((k.factorial ^ k : ℕ) : ℝ) * (w ρ) ^ m < 1 / ((k : ℝ) + 1) := by
      rw [Filter.eventually_all]
      intro w
      by_cases hw : P w
      · have t : Tendsto (fun m : ℕ => ((k.factorial ^ k : ℕ) : ℝ) * (w ρ) ^ m) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (infinitePlace_apply_nonneg w ρ) (hP w hw)).const_mul
            ((k.factorial ^ k : ℕ) : ℝ)
        exact (t.eventually (gt_mem_nhds (by positivity))).mono fun m hm _ => hm
      · exact .of_forall fun m h => absurd h hw
    exact this.exists
  choose m hm using ex
  refine ⟨fun k => ((k.factorial ^ k : ℕ) : K) * ρ ^ m k, fun k => mul_ne_zero
    (Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.factorial_ne_zero _))) (pow_ne_zero _ hρ), fun w hw => ?_, fun v hv => ?_⟩
  · refine squeeze_zero (fun k => infinitePlace_apply_nonneg w _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [map_mul, map_pow, inf_nat]
    exact (hm k w hw).le
  · have b : ∀ k, ‖AdelicSymplecticBasics.toV v (((k.factorial ^ k : ℕ) : K) * ρ ^ m k)‖ ≤ ‖AdelicSymplecticBasics.toV v (k.factorial : K)‖ ^ k := by
      intro k
      rw [map_mul, norm_mul, map_pow, norm_pow, Nat.cast_pow, map_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hv)
    refine ⟨fun k => (b k).trans (pow_le_one₀ (norm_nonneg _) (nat_le v _)), ?_⟩
    refine squeeze_zero' (.of_forall fun k => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (SymplecticTransfer.inv_residueCard_pos₂ v).le (SymplecticTransfer.inv_residueCard_lt_one₂ v))
    filter_upwards [eventually_ge_atTop (Ideal.absNorm v.asIdeal)] with k hk
    exact (b k).trans (pow_le_pow_left₀ (norm_nonneg _) (fact_small v k hk) k)

end ArtinGaloisProofs.nondeg
