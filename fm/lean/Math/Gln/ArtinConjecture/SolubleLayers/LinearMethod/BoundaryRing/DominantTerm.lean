import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
open Filter Topology
namespace ArtinSoluble.L
variable {α S C A : Type} [CommRing S] [IsNoetherianRing S] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
  [IsUltrametricDist A]

theorem exists_dominant {N : ℤ → ℝ} {n₁ : ℤ} (h0 : ∀ n, 0 ≤ N n) (h1 : ∀ n, N n ≤ N n₁) (hS : 0 < N n₁) {r : ℝ} (r0 : 0 < r)
    (r1 : r < 1) (h : Tendsto (fun n => r ^ n * N n) cofinite (𝓝 0)) : ∃ m, N m = N n₁ ∧
    ∀ᶠ τ in 𝓝[<] (1 : ℝ), 0 < τ ∧ 2⁻¹ ≤ τ ^ m ∧ ∀ n ≠ m, τ ^ n * N n ≤ τ ^ (m + 1) * N m := by
  obtain ⟨k, hk⟩ := eventually_atBot.1 (((h.mono_left atBot_le_cofinite).eventually_le_const (half_pos hS)).and
    (eventually_le_atBot 0))
  have h2 {τ : ℝ} (hτ : r ≤ τ) n (hn : n ≤ k) : τ ^ n * N n ≤ N n₁ / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h0 n)) (hk n hn).1
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (hk n hn).2
    simp only [zpow_neg, zpow_natCast]; gcongr
  obtain ⟨m, hm, hl⟩ := Int.exists_least_of_bdd (P := fun m => N m = N n₁)
    ⟨k, fun n e => le_of_not_ge fun hn => by have := h2 r1.le n hn; rw [one_zpow] at this; linarith⟩ ⟨n₁, rfl⟩
  have T (n : ℤ) : Tendsto (fun τ : ℝ => τ ^ n) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuousAt_zpow₀ (1 : ℝ) n (.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
  have h3 := (Finset.Ico k m).eventually_all.2 fun n hn => ((T n).mul_const (N n)).eventually_lt ((T (m + 1)).mul_const (N m))
    (by rw [one_mul, one_mul, hm]; exact (h1 n).lt_of_ne fun e => (hl n e).not_gt (Finset.mem_Ico.1 hn).2)
  refine ⟨m, hm, ?_⟩
  filter_upwards [h3, Ioo_mem_nhdsLT r1, (T m).eventually_const_le two_inv_lt_one,
    (T (m + 1)).eventually_const_le two_inv_lt_one] with τ h3 hτ a b
  have τ0 := r0.trans hτ.1
  refine ⟨τ0, a, fun n hn => ?_⟩
  rcases le_total n k with e | e
  · exact (h2 hτ.1.le n e).trans (by rw [hm]; nlinarith)
  rcases hn.lt_or_gt with e' | e'
  · exact (h3 n (Finset.mem_Ico.2 ⟨e, e'⟩)).le
  · exact mul_le_mul (zpow_le_zpow_right_of_le_one₀ τ0 hτ.2.le e') (hm ▸ h1 n) (h0 n) (by positivity)

theorem norm_coeff_le_sum (e : S →+* A) {M : ℝ} (hM : ∀ s, ‖e s‖ ≤ M) (a : ℤ → S) {l : Filter α} {t : α → C} {v : α → A}
    (ht : Tendsto (‖t ·‖) l (𝓝[<] 1)) (h : ∀ᶠ i in l, HasSum (fun n => t i ^ n • e (a n)) (v i)) :
    ∀ᶠ i in l, ∀ n, ‖e (a n)‖ ≤ 2 * M * ‖v i‖ := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have M0 := (norm_nonneg _).trans (hM 0)
  obtain ⟨N, hN⟩ : ∃ N : ℤ → ℝ, ∀ n B, N n ≤ B ↔ ∀ r, ‖e r * e (a n)‖ ≤ B :=
    ⟨fun n => ⨆ r, ‖e r * e (a n)‖, fun n B => ciSup_le_iff ⟨M, Set.forall_mem_range.2 fun r => map_mul e _ _ ▸ hM _⟩⟩
  have N1 n := (hN n _).1 le_rfl
  have N2 n : ‖e (a n)‖ ≤ N n := by simpa using N1 n 1
  have N0 n := (norm_nonneg _).trans (N2 n)
  let J (n : ℤ) : Ideal S :=
    { carrier := {s | ∀ r, ‖e r * e s‖ ≤ N n}
      zero_mem' := by simp [N0]
      add_mem' := fun a b r => by rw [map_add, mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a r) (b r))
      smul_mem' := fun c _ a r => by simpa [mul_assoc] using a (r * c) }
  obtain ⟨n₁, -, hn₁⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True) J ⟨0, trivial⟩
  have h1 n : N n ≤ N n₁ := (le_total _ _).elim id fun k => (hN _ _).2 (hn₁ (j := n) trivial (fun s hs r => (hs r).trans k) (N1 n))
  rcases le_or_gt (N n₁) 0 with hS | hS
  · exact .of_forall fun i n => (((N2 n).trans (h1 n)).trans hS).trans (by positivity)
  obtain ⟨i, hi, r0, r1⟩ := (h.and (ht (Ioo_mem_nhdsLT one_pos))).exists
  obtain ⟨m, hm, H⟩ := exists_dominant N0 h1 hS r0 r1 <| by
    refine squeeze_zero (g := fun n => M * ‖t i ^ n • e (a n)‖) (fun n => mul_nonneg (by positivity) (N0 n)) (fun n => ?_)
      (by simpa only [norm_zero, mul_zero] using hi.summable.tendsto_cofinite_zero.norm.const_mul M)
    rw [norm_smul, norm_zpow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hN _ _).2 fun r => norm_mul_le_of_le (hM r) le_rfl) (by positivity)
  rw [← hm] at h1 hS
  filter_upwards [h, ht.eventually H, ht.eventually self_mem_nhdsWithin] with i hi ⟨t0, t2, H⟩ (t1 : ‖t i‖ < 1) n
  have : ‖t i‖ ^ m * N m ≤ max (M * ‖v i‖) (‖t i‖ ^ (m + 1) * N m) := by
    rw [← le_div_iff₀' (by positivity), hN]
    intro r
    rw [le_div_iff₀' (by positivity), ← norm_zpow, ← norm_smul, ← mul_smul_comm, ← sub_sub_cancel (e r * v i) (e r * _ • _), sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_mul_le_of_le (hM r) le_rfl) ?_)
    rw [norm_neg, ← (hasSum_ite_sub_hasSum (hi.mul_left (e r)) m).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
    split_ifs with k
    · rw [norm_zero]; positivity
    · rw [mul_smul_comm, norm_smul, norm_zpow]
      exact (mul_le_mul_of_nonneg_left (N1 n r) (by positivity)).trans (H n k)
  have := (le_max_iff.1 this).resolve_right
    (mul_lt_mul_of_pos_right (zpow_lt_zpow_right_of_lt_one₀ t0 t1 (lt_add_one m)) hS).not_ge
  nlinarith [N2 n, h1 n]

end ArtinSoluble.L
