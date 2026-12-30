import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.GenericIndependence
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.Main

noncomputable section

namespace FormsAsCovers.Boundary.Long

open Grand Grand.Limit NumberField Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global Metric Mirror
open _root_.FormsAsCovers.Graph (graph band graph_nonneg Pair step)
open scoped ContDiff

variable {n m : ℕ} {P : Type} {σ : ℝ} {ψ ψ' : ℝ → ℝ}

def broad (σ : ℝ) : ContDiffBump σ := ⟨3 / 10, 1 / 3, by norm_num, by norm_num⟩

def faint (σ : ℝ) : ℝ → ℝ := (min 0 (σ - 1)).exp • (broad σ : ℝ → ℝ)

def core (σ : ℝ) : ContDiffBump σ := ⟨1 / 4, 3 / 10, by norm_num, by norm_num⟩

def reach (σ : ℝ) (j : ℕ) : ContDiffBump σ := ⟨j + 1, j + 2, by positivity, by simp⟩

def outer (σ : ℝ) (j : ℕ) (s : ℝ) : ℝ := reach σ j s * (1 - core σ s)

structure IsSmooth (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  nonneg : 0 ≤ ψ
  le : ψ ≤ 1

theorem isShort_broad {a : ℝ} (l : a ≤ 1) : IsShort σ (a • (broad σ : ℝ → ℝ)) := ⟨(broad σ).contDiff.const_smul a, fun _ => (mul_le_of_le_one_left (broad σ).nonneg l).trans (broad σ).le_one,
  fun _ ne => (mem_ball.1 ((broad σ).support_eq.le (right_ne_zero_of_mul ne))).le.trans (show (1 / 3 : ℝ) ≤ 2 / 5 by norm_num)⟩

theorem isShort_faint : IsShort σ (faint σ) := isShort_broad (by simp)

theorem isShort_mirror : IsShort (-σ) (profile (faint σ)) := by
  simpa only [smul_smul, ← Real.exp_add, add_sub_cancel] using! (isShort_broad (σ := σ) (a := (min 0 (σ - 1) - (σ - 1)).exp) (Real.exp_le_one_iff.2 (sub_nonpos.2 (min_le_right ..)))).mirror

theorem faint_eq {s} (h : dist s σ ≤ 3 / 10) : faint σ s = (min 0 (σ - 1)).exp := by simp [faint, (broad σ).one_of_mem_closedBall h]

theorem isSmooth_broad : IsSmooth (broad σ) := ⟨(broad σ).contDiff, (broad σ).hasCompactSupport, (broad σ).nonneg', fun _ => (broad σ).le_one⟩

theorem isSmooth_faint : IsSmooth (faint σ) := ⟨isShort_faint.1, isShort_faint.compact, smul_nonneg (Real.exp_pos _).le isSmooth_broad.nonneg, isShort_faint.le⟩

theorem isSmooth_outer (j) : IsSmooth (outer σ j) := ⟨(reach σ j).contDiff.mul (contDiff_const.sub (core σ).contDiff), (reach σ j).hasCompactSupport.mul_right,
  fun _ => mul_nonneg (reach σ j).nonneg (sub_nonneg.2 (core σ).le_one), fun _ => (mul_le_of_le_one_right (reach σ j).nonneg (sub_le_self _ (core σ).nonneg)).trans (reach σ j).le_one⟩

theorem outer_le (j) : outer σ j ≤ outer σ (j + 1) := fun s => by
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (core σ).le_one)
  obtain l | l := le_total (dist s σ) (j + 2)
  · exact (reach σ j).le_one.trans ((reach σ _).one_of_mem_closedBall (l.trans (by simp [reach]; linarith))).ge
  exact ((reach σ j).zero_of_le_dist l).trans_le (reach σ _).nonneg

section

variable [NeZero m] [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))]

namespace IsSmooth

variable (h : IsSmooth ψ) {d : Chain m}
include h

theorem band_nonneg : 0 ≤ band d ψ := tsum_nonneg fun _ => mul_nonneg (graph_nonneg ..) (h.nonneg _)

theorem graph_mul_le_bandOrder (f : d.IsFixed) (s) : graph d s * ψ s ≤ band d ψ :=
  (summable_graph_mul f h.smooth.continuous h.compact).le_tsum s fun _ _ => mul_nonneg (graph_nonneg ..) (h.nonneg _)

theorem band_mono₂ (k : IsSmooth ψ') (f : d.IsFixed) (l : ψ ≤ ψ') : band d ψ ≤ band d ψ' :=
  (summable_graph_mul f h.smooth.continuous h.compact).tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (l s) (graph_nonneg ..)) (summable_graph_mul f k.smooth.continuous k.compact)

variable (m) in
theorem exists_count : ∀ᶠ K : ℝ in atTop, ∀ {d : Chain m} {V}, d.IsFixed → 0 ≤ V → K * V < band d ψ → ∃ s, ψ s ≠ 0 ∧ V < graph d s := by
  classical
  obtain ⟨L, b⟩ := h.compact.isCompact.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop ((Finset.Icc ⌊2 * -L⌋ ⌊2 * L⌋).card : ℝ)] with K big d V f p lt
  contrapose! lt
  refine tsum_le_of_sum_le' (mul_nonneg (le_trans (by positivity) big) p) fun I => ?_
  rw [← Finset.sum_filter_ne_zero]
  have ne {s} (m : s ∈ I.filter fun s => graph d s * ψ s ≠ 0) := mul_ne_zero_iff.1 (Finset.mem_filter.1 m).2
  refine (Finset.sum_le_card_nsmul _ _ V fun s m => (mul_le_of_le_one_right (graph_nonneg ..) (h.le s)).trans (lt s (ne m).2)).trans ?_
  grw [nsmul_eq_mul, ← big]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_injOn (⌊2 * ·⌋) (fun s m => ?_) fun s m t k e => Global.graph_apart f (ne m).1 (ne k).1 ?_)) p
  · have := abs_le.1 (b s (subset_tsupport _ (ne m).2))
    exact Finset.mem_Icc.2 ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor e)
  have := Real.log_two_gt_d9
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem flat [Divisors P] {Ω : Set P} {d : P → Chain m} (V : Graph.IsChains d) (fin : ∀ p ∈ Ω, Graph.IsFinite (d p)) :
    (fun p : Ω => band (d p) ψ) ∈ (space Ω).Convex ∧ (-fun p : Ω => band (d p) ψ) ∈ (space Ω).Convex :=
  have ⟨_, _, a, b, e⟩ := V.flatOn_finite_band h.smooth h.compact
  ⟨⟨_, a, funext fun p => (e p (fin p p.2)).1⟩, _, b, funext fun p => neg_eq_iff_eq_neg.2 (e p (fin p p.2)).2⟩

end IsSmooth

variable (σ) (c : P → Chain n) {d : P → Chain m} (f : ∀ p, (d p).IsFixed)

def ground : Ground P where
  τ p := band (d p) (faint σ)
  z j := 2 ^ j • (Boundary.Flat.fibres c j + fun p => band (d p) (outer σ j))
  band_nonneg _ := isSmooth_faint.band_nonneg
  nonneg j := nsmul_nonneg (add_nonneg (fun _ => legs_nonneg ..) fun _ => (isSmooth_outer j).band_nonneg) _
  grows j := by
    rw [← add_smul, ← mul_two, ← pow_succ]
    exact nsmul_le_nsmul_right (add_le_add (Boundary.Flat.fibres_mono j.le_succ) fun p => (isSmooth_outer j).band_mono₂ (isSmooth_outer _) (f p) (outer_le j)) _

theorem le_ground (j p) : Boundary.Flat.fibres c j p + band (d p) (outer σ j) ≤ (ground σ c f).z j p :=
  le_self_nsmul (add_nonneg (legs_nonneg ..) (isSmooth_outer j).band_nonneg) (by simp)

theorem ground_legs (N) (z : N ≠ 0) : ∃ j, ∀ p, legs (c p) N ≤ (ground σ c f).z j p :=
  ⟨N, fun p => (le_add_of_le_of_nonneg (Boundary.Flat.legs_le z p) (isSmooth_outer N).band_nonneg).trans (le_ground ..)⟩

theorem ground_graphs (B) : ∃ j : ℕ, ∀ p s, |s| ≤ B → graph (d p) s ≤ j * (ground σ c f).τ p + (ground σ c f).z j p := by
  obtain ⟨j, big⟩ := exists_nat_ge (max (B + |σ|) (min 0 (σ - 1)).exp⁻¹)
  refine ⟨j, fun p s le => ?_⟩
  obtain l | l := le_total (dist s σ) (3 / 10)
  · have := isSmooth_faint (σ := σ).graph_mul_le_bandOrder (f p) s
    rw [faint_eq l, ← le_inv_mul_iff₀' (Real.exp_pos _)] at this
    exact le_add_of_le_of_nonneg (this.trans (mul_le_mul_of_nonneg_right (le_of_max_le_right big) isSmooth_faint.band_nonneg)) ((ground σ c f).nonneg j p)
  refine le_add_of_nonneg_of_le (mul_nonneg j.cast_nonneg isSmooth_faint.band_nonneg) ((le_add_of_nonneg_of_le (legs_nonneg ..) ?_).trans (le_ground ..))
  simpa [outer, (core σ).zero_of_le_dist l, (reach σ j).one_of_mem_closedBall (x := s) ((abs_sub s σ).trans (by dsimp [reach]; linarith [le_of_max_le_left big]))]
    using (isSmooth_outer (σ := σ) j).graph_mul_le_bandOrder (f p) s

end

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)]

theorem small_zFin (x : P → Pair n) (v) : Small (fun p => (x p).chain) fun p => (x p).chain.zFin v := by
  have z : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  have lt : Real.log (FinitePlace.mk v (Ideal.absNorm v.asIdeal : Fld n)) < 0 := Real.log_neg (FinitePlace.pos_iff.2 (by simpa only [ne_eq, Nat.cast_eq_zero]))
    (by simpa using (FinitePlace.norm_lt_one_iff_mem (Fld n) v _).2 (Ideal.absNorm_mem v.asIdeal))
  refine ⟨_, z, _, (inv_pos.2 (neg_pos.2 lt)).le, fun p => ?_⟩
  rw [le_inv_mul_iff₀ (neg_pos.2 lt), abs_of_nonneg (Chain.zFin_nonneg ..)]
  obtain e | pos := ((x p).chain.zFin_nonneg v).eq_or_lt
  · simpa [← e] using legs_nonneg ..
  have sharp : (x p).chain.z = 0 := (not_lt.1 fun l => pos.ne' (Chain.zFin_of_z_pos _ l v)).antisymm (Chain.z_nonneg _)
  have e := (not_not.1 fun z => pos.ne' ((x p).chain.zFin_of_ne z)).symm
  have := Graph.Horoball.primeOrder_eq_neg_mul_log (x p).fixed sharp z
  rw [e] at this
  dsimp only [legs]
  linarith [(x p).chain.mirror.z_nonneg, (x p).chain.mirror.fibreWeight_nonneg (Ideal.absNorm v.asIdeal)]

theorem small_min (x : P → Pair n) (a : IsSmooth ψ) (b : IsSmooth ψ') (apart : ∀ s, ψ s ≠ 0 → ψ' s = 0) :
    Small (fun p => (x p).chain) fun p => min (band (x p).det ψ) (band (x p).det ψ') := by
  obtain ⟨L, bd⟩ := (a.compact.isCompact.union b.compact).isBounded.exists_norm_le
  obtain ⟨K, first, second⟩ := ((a.exists_count (Graph.base n)).and (b.exists_count (Graph.base n))).exists
  have fin := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Fld n)) ⌈(2 * L).exp⌉₊).preimage (f := IsDedekindDomain.HeightOneSpectrum.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext
  let Z := ∑ v ∈ fin.toFinset, |step v • fun p => (x p).chain.zFin v|
  have small : Small (fun p => (x p).chain) Z := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun v _ => ((small_zFin x v).smul _).abs
  have pos : 0 ≤ Z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (small.smul K).of_le fun p => abs_le_abs_of_nonneg (le_min a.band_nonneg b.band_nonneg) (not_lt.1 fun lt => ?_)
  have f := (x p).det_fixed
  obtain ⟨s, ms, ls⟩ := first f (pos p) (lt_min_iff.1 lt).1
  obtain ⟨t, mt, lt⟩ := second f (pos p) (lt_min_iff.1 lt).2
  have ne : t ≠ s := fun e => mt (e ▸ apart s ms)
  have zs := ((pos p).trans_lt ls).ne'
  have zt := ((pos p).trans_lt lt).ne'
  obtain ⟨v, i, j⟩ | ⟨-, alone⟩ := Graph.graph_cases f zs
  swap; · exact zt (alone t ne)
  have q := Graph.isProgression f i j
  have long : 0 < step v := lt_of_lt_of_le (by simp) (Graph.half_le_step v)
  have short : step v ≤ 2 * L := by
    obtain ⟨o, e⟩ := q.support
    obtain ⟨⟨k, rfl⟩, l, rfl⟩ := And.intro ((e s).1 zs) ((e t).1 zt)
    have := abs_le.1 (bd _ (.inl (subset_tsupport _ ms)))
    have := abs_le.1 (bd _ (.inr (subset_tsupport _ mt)))
    obtain h | h : (l + 1 : ℝ) ≤ k ∨ (k + 1 : ℝ) ≤ l := mod_cast show l + 1 ≤ k ∨ k + 1 ≤ l from lt_or_gt_of_ne fun e : l = k => ne (e ▸ rfl)
    all_goals nlinarith
  have le : (x p).det.zFin v * step v ≤ Z p := le_trans (by rw [mul_comm]; exact (congrArg (step v * ·) (Pair.zFin_det (n := n) v (x p))).trans_le (le_abs_self _))
    (Finset.single_le_sum (f := fun v => |step (n := n) v • fun p => (x p).chain.zFin v|) (a := v) (fun _ _ => abs_nonneg _)
      (fin.mem_toFinset.2 (Nat.cast_le (α := ℝ) |>.1 ((Real.le_exp_of_log_le short).trans (Nat.le_ceil _)))) p)
  exact ne (neg_injective (Real.exp_injective (mul_right_cancel₀ (mul_pos j long).ne'
    ((q.eq ((min_le_of_left_le le).trans_lt lt)).trans (q.eq ((min_le_of_left_le le).trans_lt ls)).symm))))

end FormsAsCovers.Boundary.Long
