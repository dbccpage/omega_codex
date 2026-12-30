import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_eq_val_add (c : ℤ_[p]) (n : ℕ) :
    ∃ c' : ℤ_[p], c = (PadicInt.toZModPow n c).val + p ^ n • c' := by
  have : c - (PadicInt.toZModPow n c).val ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  obtain ⟨c', h⟩ := this
  exact ⟨c', by rw [nsmul_eq_mul, Nat.cast_pow, ← h, add_sub_cancel]⟩

variable (K : Type) {B : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [NormedCommRing B]
  [NormedAlgebra K B] {u v : ℕ → B} {b : B} {M : ℝ}

theorem norm_prime_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem norm_pow_nsmul_le (m n : ℕ) (h : ‖b‖ ≤ M) : ‖m ^ n • b‖ ≤ M * ‖(m : K)‖ ^ n := by
  rw [← Nat.cast_smul_eq_nsmul K, norm_smul, Nat.cast_pow, norm_pow, mul_comm]
  gcongr

include K

theorem tendsto_zero_of_norm_le (h : ∀ n, ‖u n‖ ≤ M) : Tendsto (fun n => p ^ n • u n) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => norm_pow_nsmul_le K p n (h n)) <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_prime_lt_one (p := p) K)).const_mul M

theorem tendsto_of_norm_sub_le (hu : Tendsto (fun n => p ^ n • u n) atTop (𝓝 b))
    (h : ∀ n, ‖v n - u n‖ ≤ M) : Tendsto (fun n => p ^ n • v n) atTop (𝓝 b) := by
  simpa only [← smul_add, sub_add_cancel, zero_add] using
    (tendsto_zero_of_norm_le (p := p) K h).add hu

theorem exists_additive_limit [IsUltrametricDist B] [CompleteSpace B] {T : Type} [AddCommGroup T]
    (Λ : ℕ → T → B) (h0 : ∀ t, Λ 0 t = Λ 0 0) (hsucc : ∀ n t, Λ (n + 1) (p • t) = Λ n t)
    (hadd : ∀ n s t, ‖Λ n (s + t) - (Λ n s + Λ n t)‖ ≤ M) :
    ∃ Φ : T →+ B, (∃ N, ∀ t, ‖Φ t‖ ≤ N) ∧ ∀ t, Tendsto (fun n => p ^ n • Λ n t) atTop (𝓝 (Φ t)) := by
  have hk (n t) (k : ℕ) : ‖Λ n (k • t) - k • Λ n t‖ ≤ M := by
    induction k with
    | zero => simpa using hadd n 0 0
    | succ k ih =>
      convert (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hadd n (k • t) t) ih) using 2
      rw [succ_nsmul, succ_nsmul]
      abel
  have hd (t n) : dist (p ^ n • Λ n t) (p ^ (n + 1) • Λ (n + 1) t) ≤ M * ‖(p : K)‖ ^ n := by
    rw [dist_eq_norm, pow_succ, mul_smul, ← smul_sub, ← hsucc n t]
    exact norm_pow_nsmul_le K p n (hk ..)
  choose Φ hΦ using fun t => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (norm_prime_lt_one K) (hd t))
  refine ⟨.mk' Φ fun s t => tendsto_nhds_unique (hΦ _) ?_,
    ⟨‖Λ 0 0‖ + M / (1 - ‖(p : K)‖), fun t => norm_le_norm_add_const_of_dist_le ?_⟩, hΦ⟩
  · exact tendsto_of_norm_sub_le K (by simpa only [smul_add] using (hΦ s).add (hΦ t)) (hadd · s t)
  · simpa [h0 t, dist_comm] using
      dist_le_of_le_geometric_of_tendsto₀ _ _ (norm_prime_lt_one K) (hd t) (hΦ t)

theorem map_smul_of_norm_le {T : Type} [AddCommGroup T] [Module ℤ_[p] T] (ι : ℤ_[p] →+* K)
    (hι : ∀ c, ‖ι c‖ ≤ 1) (Φ : T →+ B) (hΦ : ∀ t, ‖Φ t‖ ≤ M) (c : ℤ_[p]) (t : T) :
    Φ (c • t) = ι c • Φ t := by
  choose c' hc using exists_eq_val_add c
  have h n : ‖Φ (c' n • t) - ι (c' n) • Φ t‖ ≤ M + M := norm_sub_le_of_le (hΦ _) <| by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hι _)).trans (hΦ t)
  refine sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_zero_of_norm_le (p := p) K h).congr fun n => ?_))
  rw [hc n]
  simp only [add_smul, map_add, map_natCast, map_nsmul, smul_assoc, Nat.cast_smul_eq_nsmul, smul_sub]
  abel

theorem tendsto_val (ι : ℤ_[p] →+* K) (hι : ∀ c, ‖ι c‖ ≤ 1) (c : ℤ_[p]) :
    Tendsto (fun n => ((PadicInt.toZModPow n c).val : K)) atTop (𝓝 (ι c)) := by
  choose c' hc using exists_eq_val_add c
  rw [← sub_zero (ι c)]
  refine ((tendsto_zero_of_norm_le (p := p) K fun n => hι (c' n)).const_sub _).congr fun n => ?_
  rw [← map_nsmul, ← map_sub, sub_eq_of_eq_add (hc n), map_natCast]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
