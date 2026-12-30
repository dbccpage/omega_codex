import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField Filter Topology
section
variable (K : Type) [Field K] [NumberField K]

private theorem summable_and_tsum_card_fiber_mul {ι : Type} (N : ι → ℕ) (g : ℕ → ℝ) (hf : ∀ n, Finite {I // N I = n}) (h0 : ∀ n, 0 ≤ g n)
    (h1 : Summable fun n => Nat.card {I // N I = n} * g n) : Summable (fun I => g (N I)) ∧ ∑' n, Nat.card {I // N I = n} * g n = ∑' I, g (N I) := by
  have hs : ∀ n, HasSum (fun I : {I // N I = n} => g (N I.1)) (Nat.card {I // N I = n} * g n) := fun n => by
    have := Fintype.ofFinite {I // N I = n}
    have e : (fun I : {I // N I = n} => g (N I.1)) = fun _ => g n := funext fun I => by rw [I.2]
    simpa [e, Nat.card_eq_fintype_card] using hasSum_fintype fun _ : {I // N I = n} => g n
  have h2 : Summable ((fun I => g (N I)) ∘ Equiv.sigmaFiberEquiv N) :=
    (summable_sigma_of_nonneg fun x => h0 _).2 ⟨fun n => (hs n).summable, h1.congr fun n => (hs n).tsum_eq.symm⟩
  have h3 := (Equiv.summable_iff _).1 h2
  exact ⟨h3, ((((Equiv.sigmaFiberEquiv N).hasSum_iff).2 h3.hasSum).sigma hs).tsum_eq⟩

private theorem dedekindZeta_eq_tsum_absNorm_rpow (s : ℝ) (hs : 1 < s) (h : dedekindZeta K s ≠ 0) : Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∧
    dedekindZeta K s = (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) : ℝ) := by
  have e : dedekindZeta K s = (∑' n : ℕ, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} * (n : ℝ) ^ (-s) : ℝ) := by
    rw [Complex.ofReal_tsum, dedekindZeta, LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv]
      simp
  have h1 : Summable fun n : ℕ => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} * (n : ℝ) ^ (-s) := by
    by_contra h1
    rw [e, tsum_eq_zero_of_not_summable h1] at h
    simp at h
  have h2 := summable_and_tsum_card_fiber_mul (fun I : Ideal (𝓞 K) => Ideal.absNorm I) (fun n => (n : ℝ) ^ (-s)) (fun n => Ideal.finite_setOfPred_absNorm_eq n)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
  exact ⟨h2.1, e.trans (congrArg _ h2.2)⟩

private theorem natCast_rpow_neg_le_rpow_neg {s t : ℝ} (hs : 1 < s) (h : s ≤ t) (n : ℕ) : (n : ℝ) ^ (-t) ≤ (n : ℝ) ^ (-s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (show -s ≠ 0 by linarith), Real.zero_rpow (show -t ≠ 0 by linarith)]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
end

theorem dedekind_zeta_pole_estimate : DedekindZetaPoleEstimate := by
  intro K _ _
  have hρ := dedekindZeta_residue_pos K
  set ρ := dedekindZeta_residue K
  have h := Metric.tendsto_nhds.1 (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) (ρ / 2) (by positivity)
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  have hu : 1 < u := hu
  have key : ∀ s, 1 < s → s ≤ u → Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∧
      |(s - 1) * ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) - ρ| < ρ / 2 := fun s h1 h2 => by
    have h3 : dist (((s : ℂ) - 1) * dedekindZeta K s) (ρ : ℂ) < ρ / 2 := h ⟨h1, h2⟩
    have h4 : dedekindZeta K s ≠ 0 := fun e => by
      rw [e, mul_zero, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h3
      linarith
    obtain ⟨h5, h6⟩ := dedekindZeta_eq_tsum_absNorm_rpow K s h1 h4
    refine ⟨h5, ?_⟩
    rw [h6, dist_eq_norm] at h3
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast at h3 ⊢
    exact h3
  refine ⟨min (ρ / 2) (u - 1), max (2 * ρ) (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-u)), lt_min (by positivity) (by linarith), fun s h1 h2 => ?_⟩
  rcases le_total s u with h3 | h3
  · obtain ⟨h4, h5⟩ := key s h1 h3
    rw [abs_lt] at h5
    exact ⟨h4, (min_le_left _ _).trans (by linarith), le_max_of_le_left (by linarith)⟩
  · have h4 := (key u hu le_rfl).1
    have h0 : ∀ I : Ideal (𝓞 K), 0 ≤ (Ideal.absNorm I : ℝ) ^ (-s) := fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h5 := h4.of_nonneg_of_le h0 fun I => natCast_rpow_neg_le_rpow_neg hu h3 _
    have h6 := h5.tsum_le_tsum (fun I => natCast_rpow_neg_le_rpow_neg hu h3 _) h4
    have h7 := h5.le_tsum ⊤ fun I _ => h0 I
    simp only [Ideal.absNorm_top, Nat.cast_one, Real.one_rpow] at h7
    refine ⟨h5, (min_le_right _ _).trans (by nlinarith), le_max_of_le_right (by nlinarith)⟩
end ProPGrothendieck.MeasureValuedCocycles
