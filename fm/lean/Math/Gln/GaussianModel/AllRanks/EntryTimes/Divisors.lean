import Gln.GaussianModel.AllRanks.EntryTimes.Main
import Gln.GaussianModel.AllRanks.Limit.Units

noncomputable section

namespace Grand.Entry

open Limit Filter Topology 𝔸 Set Real
open scoped SchwartzMap

variable {n : ℕ} {P : Type} [Places n P] {N : Window} {d : ℕ}

variable (P) in
theorem estimates : ∀ᶠ C in atTop, ∀ p : P, Estimates (chain p) C (majorant p) :=
  (eventually_estimates n (order P) 1).mono fun _ h p => h _ _ (majorant_pos p) fun φ => by simpa using abs_G_le φ p

theorem seminorm_translate_sub_le (φ : Test (Fin n) ℝ) (k : ℕ) (a : Euc (Fin n)) :
    (Test.translate (vec a 0) φ - φ).seminorm k ≤ (1 + ‖a‖) ^ (k + 1) * φ.seminorm (k + 1) * ‖a‖ := by
  refine Test.seminorm_le_iff.2 fun y => Schwartz.size_le_iff.2 fun j hj u => ?_
  have sm := (φ.slice y).smooth
  rw [show ⇑((Test.translate (vec a 0) φ - φ).slice y) = (fun u => φ.slice y (u - a)) - ⇑(φ.slice y) by ext; simp [← vec_sub],
    iteratedFDeriv_sub_apply (f := fun u => φ.slice y (u - a)) ((sm j).comp (by fun_prop)).contDiffAt (sm j).contDiffAt, iteratedFDeriv_comp_sub]
  grw [pow_le_pow_right₀ (a := 1 + ‖u‖) (by simp) k.le_succ, ← le_div_iff₀' (by positivity), mul_div_right_comm]
  refine ((convex_closedBall u ‖a‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => (sm ⊤).differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top j) x) (fun x m => ?_) (by simp) (by simp)).trans_eq
    (by rw [sub_sub_cancel_left, norm_neg])
  have : 1 + ‖u‖ ≤ (1 + ‖a‖) * (1 + ‖x‖) := by nlinarith [mem_closedBall_iff_norm.1 m, norm_le_insert x u, norm_nonneg a, norm_nonneg x]
  grw [norm_fderiv_iteratedFDeriv, le_div_iff₀' (by positivity), this, mul_pow, mul_assoc, Schwartz.le_size _ (by omega), φ.size_le_seminorm]

theorem eventually_G_gap (f : 𝓢(Euc (Fin n), ℝ)) (M y u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u' in 𝓝 u, SizeLE (fun p : P => (chain p).G (gap f M (vec u' y)) - (chain p).G (gap f M (vec u y))) ε := by
  set φ := bump f M (vec u y)
  have : Tendsto (fun u' => (φ.level : ℝ) ^ order P * ((1 + ‖u' - u‖) ^ (order P + 1) * φ.seminorm (order P + 1) * ‖u' - u‖)) (𝓝 u) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually_le_const hε] with u' h
  refine ((sizeLE_G _).mono ((Test.gauge_le (Test.level_sub_dvd (Test.level_translate_dvd dvd_rfl (zero_mem _)) dvd_rfl) φ.level_ne_zero
    (seminorm_translate_sub_le φ _ (u' - u))).trans h)).neg.congr fun p => ?_
  simp [φ, ← bump_add, ← vec_add, gap_eq]

theorem entry_mem_units (w x) : (fun p : P => entry (chain p) N 1 w x) ∈ units P := by simpa only [entry_one] using G_mem_units _

theorem isConvex_neg_G (φ) : IsConvex fun p : P => -(chain p).G φ := by simpa using isConvex_G (P := P) (-φ)

theorem isConvex_neg_entry (hd : d ≠ 0) (w x) : IsConvex fun p : P => -entry (chain p) N d w x := by
  obtain ⟨s, hs, H⟩ := exists_entry_eq hd x.2
  refine (IsConvex.sup' hs fun y _ => isConvex_neg_G (gap (round _ w) (d * N.mod) (vec x.1 y))).congr fun p => eq_of_forall_ge_iff fun t => ?_
  rw [neg_le, H, Finset.sup'_le_iff, Finset.le_inf'_iff]
  exact forall₂_congr fun _ _ => neg_le

theorem sizeContinuousOn_entry (hd : d ≠ 0) (w K) : SizeContinuousOn (fun x (p : P) => entry (chain p) N d w x) K := by
  rintro ⟨u, a⟩ - ε hε
  obtain ⟨s, hs, H⟩ := exists_entry_eq hd a
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  rw [nhds_prod_eq, nhds_discrete (N.Cell n), prod_pure, eventually_map]
  filter_upwards [s.eventually_all.2 fun y _ => eventually_G_gap (P := P) (round _ w) (d * N.mod) y u hε] with u' h p
  rw [norm_eq_abs, abs_sub_le_iff, H, H]
  constructor <;> rw [sub_le_comm] <;> refine Finset.le_inf' _ _ fun y m => ?_ <;> grw [Finset.inf'_le _ m, sub_le_comm]
  exacts [(abs_sub_le_iff.1 (h y m p)).1, (abs_sub_le_iff.1 (h y m p)).2]

theorem isConvex_neg_sInf {T : Type*} [TopologicalSpace T] {f : T → P → ℝ} {K : Set T} (h : ∀ t ∈ K, IsConvex fun p => -f t p)
    (hc : SizeContinuousOn f K) (hK : IsCompact K) : IsConvex fun p => -sInf ((f · p) '' K) := by
  refine (IsConvex.sSup h (fun t m ε hε => (hc t m ε hε).mono fun _ h => h.neg.congr fun _ => by ring) hK).congr fun p => ?_
  rw [← Real.sSup_neg, ← image_neg_eq_neg, image_image]

theorem isConvex_neg_least (hd : d ≠ 0) (w) {U} (hU : IsCompact U) : IsConvex fun p : P => -least (chain p) N d w U :=
  isConvex_neg_sInf (fun x _ => isConvex_neg_entry hd w x) (sizeContinuousOn_entry hd w U) hU

theorem least_le_entry (hd : d ≠ 0) (w) {U x} (hU : IsCompact U) (m : x ∈ U) (p : P) : least (chain p) N d w U ≤ entry (chain p) N d w x := by
  refine csInf_le (hU.bddBelow_image fun x m => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_) (mem_image_of_mem _ m)
  exact (sizeContinuousOn_entry hd w U x m _ (div_pos hε (majorant_pos p))).mono fun _ h => (h p).trans_eq (div_mul_cancel₀ _ (majorant_pos p).ne')

theorem isConvex_neg_across (N ε ξ) : IsConvex fun p : P => -across (chain p) N ε ξ :=
  isConvex_neg_sInf (fun _ _ => isConvex_neg_G _) (fun u _ _ h => eventually_nhdsWithin_of_eventually_nhds (eventually_G_gap _ _ 0 u h)) (isCompact_sphere 0 1)

variable (P) in
theorem exists_log_le_entry {U : Set (N.Point n)} (hU : IsCompact U) (h0 : 0 ∉ U) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ p : P, ∀ x ∈ U, -(C * log δ⁻¹ * majorant p) ≤ entry (chain p) N 1 δ x := by
  obtain ⟨C, E⟩ := (estimates P).exists
  obtain ⟨R, hR, le⟩ := (hU.bddAbove_image continuous_fst.norm.continuousOn).exists_ge (max 2 N.size : ℝ)
  obtain ⟨R2, NR⟩ := max_le_iff.1 hR
  obtain ⟨ρ, hρ, out⟩ := Metric.eventually_nhds_iff.1 (((Continuous.prodMk_left (0 : N.Cell n)).tendsto 0).eventually_mem (hU.isClosed.compl_mem_nhds h0))
  refine ⟨(R + 2) ^ C + C + (1 + C) * C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ), Ioo_mem_nhdsGT one_pos, (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop 1]
    with δ ⟨hδ, small⟩ ⟨_, δ1⟩ (L : 1 ≤ log δ⁻¹) p x m
  obtain ⟨A⟩ : Nonempty (Atoms (chain p) N) := inferInstance
  have hp := majorant_pos p
  have l₁ : -(((R + 2) ^ C + C) * majorant p) ≤ -((R + 2) ^ C * majorant p) := by gcongr; simp
  have l₂ : -(((R + 2) ^ C + C) * majorant p) ≤ -(C * majorant p) := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have miss {x : N.Point n} (h : ‖x.1‖ ≤ R) : A.Misses _ (2 * δ) x := fun a ne near =>
    l₁.trans ((E p).le_time A (by linarith) (by linarith) ne (by linarith [near.2, norm_le_insert' (A.addr a).1 x.1]))
  have h₁ := (E p).le_entry A one_ne_zero hδ (fun t l => (chain p).isLowerSet_times _ (l.le.trans l₁) ((E p).early_times (by linarith) (by linarith)))
    (miss (by simp; linarith)) (miss (le _ (mem_image_of_mem _ m))) fun ⟨e, near⟩ => out (y := x.1) (by simp at near ⊢; linarith) (by rwa [← show x.2 = 0 from e])
  grw [← sub_le_cap hδ δ1.le ((spread_mono _ l₂).trans (E p).early_spread), fibreWeight_one, add_zero, one_div, (E p).z_le, (E p).z_le] at h₁
  nlinarith [mul_nonneg (sub_nonneg.2 L) (by positivity : 0 ≤ ((R + 2) ^ C + C + C * C) * majorant p)]

end Grand.Entry
