import Gln.GaussianModel.AllRanks.Ball.GapLaplacian
import Gln.GaussianModel.AllRanks.Ball.Gaussians
import Gln.GaussianModel.AllRanks.Ball.Gap.Main

noncomputable section
namespace Grand.Ball
open Filter Topology Set MeasureTheory CompactlySupportedFunctions

variable {X : Type*} [Space X] {s t : ℝ} {φ : CompactlySupportedFunctions (Space.n X)} {σ : Meas X}

theorem CompactlySupportedFunctions.Nonneg.profile (p : φ.Nonneg) : IsProfile φ := ⟨φ.1.2, φ.2, p⟩

theorem linked_cluster {ι : Type*} {l : Filter ι} {S : ι → Meas X} {I : Set ι} (k : ∀ i ∈ I, S i ∈ Linked X)
    (c : ∀ i ∈ I, ∀ j ∈ I, Good (S i - S j) ∨ Good (S j - S i)) (w : Weakly S l σ) (f : ∃ᶠ i in l, i ∈ I ∧ len (S i) ∈ Icc s t) :
    σ ∈ Linked X ∧ len σ ∈ Icc s t ∧ ((∀ i ∈ I, Good (S i)) → Good σ) := by
  obtain ⟨u, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 f)
  have m : ∀ᶠ i in u, i ∈ I ∧ len (S i) ∈ Icc s t := le_principal_iff.1 (le_inf_iff.1 le).2
  obtain ⟨r, i, lim⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map fun i => len (S i)) (m.mono fun _ => And.right)
  obtain ⟨a, b, c⟩ := linked_limit (m.mono fun i m => k i m.1) ((m.prod_mk m).mono fun _ m => c _ m.1.1 _ m.2.1) (fun h => (w h).mono_left (le_inf_iff.1 le).1) lim
  exact ⟨a, b ▸ i, fun g => c (m.mono fun i m => g i m.1)⟩

theorem Under.mul {f : Idem X} (u : Under σ f) (o : σ 1 = 1) : σ ⊚ dirac f.1 = dirac f.1 := by ext h; simpa [o] using congr($(u.conv h) 0)

namespace Jump
variable (J : Jump X)

def E : Gap.Euclid J.motion := J.motion.euclid.some
def ι (x : Euc (Fin J.E.ℓ)) : X := (J.E.ι x).1

@[fun_prop] theorem continuous_ι : Continuous J.ι := Grp.continuous_val.comp J.E.continuous_ι
@[simp] theorem ι_zero : J.ι 0 = J.lo := by simp [ι]
theorem ι_add (x y) : J.ι (x + y) = J.ι x + J.ι y := by simp [ι]
theorem smul_ι (k : ℚˣ) (x) : k • J.ι x = J.ι ((k : ℝ) • x) := by simp [ι, Rat.cast_smul_eq_qsmul, val_smul]

theorem hi_add_ι (x) : J.hi.1 + J.ι x = J.hi := eq_of_forall fun h => D_induction h (isClosed_eq (by fun_prop) (by fun_prop)) fun h d => by
  simpa [ι] using J.E.liouville (f := J.res (T J.hi.1 h)) (fun _ => abs_le_norm h _) (fun g k => by
    obtain ⟨g, a, m, rfl⟩ := J.exists_res k
    exact (J.ΔQ_res k m _).trans ((Δ_symm a (T_mem _ d)).trans (J.hi.2.orth (T_mem _ d) (J.hi.2.T_T _) fun x => (m x).2))) x

theorem hi_mem_closure : J.hi.1 ∈ closure (range J.ι) := by
  by_contra n
  obtain ⟨x, k⟩ := J.E.escapes (Grp.isEmbedding_val.isInducing.isCompact_preimage' (isClosed_closure (s := range J.ι)).isCompact fun x m => by
    have a : J.hi.1 + x = J.hi := closure_minimal (range_subset_iff.2 J.hi_add_ι) (isClosed_eq (continuous_const_add J.hi.1) continuous_const) m
    exact J.exists_val (closure_minimal (range_subset_iff.2 fun x => (J.E.ι x).ball_add) (isClosed_eq (continuous_const_add J.lo.1) continuous_id) m)
      fun e => n (e.symm.trans a ▸ m))
  exact k (subset_closure ⟨x, rfl⟩)

def gauss (t : ℝ) : Meas X := dens (π := fun x => J.ι (√t • x)) (by fun_prop) (HeatKernel.integrable one_pos)

theorem gauss_def (t h) : J.gauss t h = ∫ x, gaussianDensity 1 x * h (J.ι (√t • x)) := rfl
theorem gauss_apply (p : 0 < t) (h) : J.gauss t h = ∫ x, gaussianDensity t x * h (J.ι x) := HeatKernel.normal p fun x => h (J.ι x)
theorem gauss_pos (t) : Pos (J.gauss t) := fun _ l => integral_nonneg fun x => mul_nonneg (HeatKernel.pos one_pos x).le (l _)
@[simp] theorem gauss_one (t) : J.gauss t 1 = 1 := by simp [gauss_def, HeatKernel.integral_eq]
theorem gauss_zero : J.gauss 0 = dirac J.lo.1 := by ext; simp [gauss_def, integral_mul_const, HeatKernel.integral_eq]
theorem norm_gauss (t) : ‖J.gauss t‖ ≤ 1 := (J.gauss_pos t).norm_le.trans_eq (J.gauss_one t)
theorem under_gauss (t) : Under (J.gauss t) J.hi := fun h z => by simp [gauss_def, z _ (J.hi_add_ι _)]
theorem lo_mul (t) : dirac J.lo.1 ⊚ J.gauss t = J.gauss t := by rw [mul_swap]; ext; simp [gauss_def, ι]
theorem mul_hi (t) : J.gauss t ⊚ dirac J.hi.1 = dirac J.hi.1 := (J.under_gauss t).mul (J.gauss_one t)

theorem weakly_gauss (t) : Weakly J.gauss (𝓝 t) (J.gauss t) := fun h =>
  (continuous_of_dominated (F := fun t x => gaussianDensity 1 x * h (J.ι (√t • x))) (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (h.norm_coe_le_norm _)) ((HeatKernel.integrable one_pos).norm.mul_const ‖h‖) (.of_forall fun _ => by fun_prop)).tendsto t

theorem weakly_lo : Weakly J.gauss (𝓝[>] 0) (dirac J.lo.1) := fun h => J.gauss_zero ▸ (J.weakly_gauss 0 h).mono_left nhdsWithin_le_nhds

theorem push_gauss (p : 0 < t) (k : ℚˣ) : push k (J.gauss t) = J.gauss ((k : ℚ) ^ 2 * t) := by
  have n : ((k : ℚ) : ℝ) ≠ 0 := by simp
  ext h; rw [push_apply, J.gauss_apply p, J.gauss_apply (by positivity), ← HeatKernel.scale p n]; simp [smul_ι]

theorem rev_gauss (p : 0 < t) : rev (J.gauss t) = J.gauss t := by simp [J.push_gauss p]

theorem gauss_mul (a : 0 < s) (b : 0 ≤ t) : J.gauss s ⊚ J.gauss t = J.gauss (s + t) := by
  obtain rfl | b := b.eq_or_lt
  · rw [gauss_zero, mul_swap, lo_mul, add_zero]
  ext h
  simpa [J.gauss_apply a, J.gauss_apply b, J.gauss_apply (add_pos a b), conv_apply, ι_add] using
    HeatKernel.semigroup a b (f := fun x => h (J.ι x)) (by fun_prop) fun _ => h.norm_coe_le_norm _

theorem gauss_T (t h) : J.gauss t (T J.hi.1 h) = h J.hi := by simpa using congr($(J.mul_hi t) h)

theorem weakly_hi : Weakly J.gauss atTop (dirac J.hi.1) := fun h => Metric.tendsto_nhds.2 fun ε e => by
  have : T J.hi.1 h ∈ closure {g | Tendsto (fun t => J.gauss t g - J.gauss t h) atTop (𝓝 0)} := by
    by_contra n
    obtain ⟨Λ, u, a, b⟩ := geometric_hahn_banach_closed_point (Convex.closure (s := {g | Tendsto (fun t => J.gauss t g - J.gauss t h) atTop (𝓝 0)})
      fun f (p : Tendsto ..) g (q : Tendsto ..) a b _ _ e => by
      obtain rfl := eq_sub_of_add_eq e
      show Tendsto ..
      convert (p.const_mul (1 - b)).add (q.const_mul b) using 2 <;> simp; ring) isClosed_closure n
    refine b.not_ge (closure_minimal (t := {x | Λ (T x h) ≤ u}) (range_subset_iff.2 fun v => (a (T (J.ι v) h) (subset_closure ?_)).le)
      (isClosed_le (continuous_apply_T Λ h) continuous_const) J.hi_mem_closure)
    simpa [gauss_def, ι_add] using HeatKernel.tendsto_shift (f := fun x => h (J.ι x)) (by fun_prop) (fun _ => h.norm_coe_le_norm _) v
  obtain ⟨g, k, d⟩ := Metric.mem_closure_iff.1 this _ (half_pos e)
  filter_upwards [Metric.tendsto_nhds.1 k _ (half_pos e)] with t l
  have := (J.gauss t).le_of_opNorm_le_of_le (J.norm_gauss t) (dist_eq_norm (T J.hi.1 h) g ▸ d.le)
  simp only [map_sub, gauss_T, dirac_apply, Real.dist_eq, Real.norm_eq_abs, abs_le, abs_lt] at this l ⊢
  constructor <;> linarith [this.1, this.2, l.1, l.2]

theorem gauss_ne (a : 0 < s) (l : s < t) : J.gauss s ≠ J.gauss t := fun e => by
  have per (k : ℕ) : J.gauss (s + k * (t - s)) = J.gauss s := by
    have := sub_pos.2 l
    induction k with
    | zero => simp
    | succ k i => rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← J.gauss_mul (by positivity) this.le, i, J.gauss_mul a this.le, add_sub_cancel, e]
  obtain ⟨g, -, i, inv, z, o⟩ := Idem.exists_between J.cov.lt
  have : g J.hi = J.gauss s g := tendsto_nhds_unique ((J.weakly_hi g).comp (tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 l))))
    (tendsto_const_nhds.congr (by simp [per]))
  rw [← add_zero J.hi.1, z, J.gauss_apply a] at this
  exact (integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) (integrable_dens J.continuous_ι (HeatKernel.integrable a) g)
    (fun x => mul_nonneg (HeatKernel.pos a x).le (i _).1) (mul_ne_zero (HeatKernel.pos a 0).ne' (by rw [← inv] at o; simp at o; simp [o]))).ne this

theorem mean_eq (p : 0 < t) (φ : CompactlySupportedFunctions (Space.n X)) (h) : J.motion.mean J.E.ι φ t (J.res h) = (avg φ ⊚ J.gauss t) h := by
  rw [mul_swap]; simp [Gap.Motion.mean, J.gauss_apply p, conv_apply, avg_apply, ι, show J.motion.j = J.j from rfl, add_comm (J.j _), ← add_assoc]

theorem P_gauss (p : φ.Nonneg) (a : 0 < s) (l : s ≤ t) :
    avg φ ⊚ (J.gauss s - J.gauss t) ∈ Ran X ∧ P (J.gauss s - J.gauss t) φ ∈ J.M ∧ J.res (P (J.gauss s - J.gauss t) φ) = J.E.pot φ s t := by
  obtain ⟨F, m, e⟩ := J.exists_mid (J.E.potential_tendsto_zero p.profile a l)
  suffices _ from let ⟨r, k⟩ := potential_eq_of_forall_laplacian (h := F) (σ := avg φ ⊚ (J.gauss s - J.gauss t)) this (by simpa using (m far).2); ⟨r, by rw [P_def, k]; exact ⟨m, e⟩⟩
  have key {h} (d : h ∈ D X) (mid : h ∈ J.M) : Δ h F = (avg φ ⊚ (J.gauss s - J.gauss t)) h := by
    obtain ⟨ε, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have k : Tendsto (fun i => shrink (ε i) h) atTop (𝓝 h) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_comm ..).trans_le (dist_shrink (pos i).le h)) lim)
    refine tendsto_nhds_unique (tendsto_Δ (fun i => deg_shrink d (ε i)) k tendsto_const_nhds) ((((avg φ ⊚ _).continuous.tendsto _).comp k).congr fun i => ?_)
    have ms : shrink (ε i) h ∈ J.M := fun x => by simp [shrink_apply, mid x]
    have c := Grp.isEmbedding_val.isInducing.isCompact_preimage' ((isClosed_eq (continuous_const_add J.lo.1) continuous_id).inter
      (isClosed_le (continuous_const (y := ε i)) h.continuous.abs)).isCompact fun x k => J.exists_val k.1 fun e => (pos i).not_ge (by simpa [e ▸ (mid x).2] using k.2)
    have mem := J.res_mem (deg_shrink d _).1 ms (.intro c fun y n => shrink_eq_zero (le_of_not_ge fun k => n ⟨y.ball_add, k⟩))
    rw [← J.ΔQ_res mem ms, e]
    exact ((J.E.potential_spec p.profile a l mem).trans (by rw [J.mean_eq a, J.mean_eq (a.trans_le l), mul_diff]; rfl)).symm
  intro h d
  have := key (sub_mem (T_mem _ d) (T_mem _ d)) (Mid.diff J.cov.le h)
  rw [map_sub, sub_apply, J.hi.2.orth (T_mem _ d) (J.hi.2.T_T _) fun x => (m x).2, Δ_T _ d, J.lo.2.neg, Mid.inv m, sub_zero] at this
  have lo (t) : conv (J.gauss t) (T J.lo.1 h) = conv (J.gauss t) h := by rw [← conv_dirac, ← conv_mul, mul_swap, lo_mul]
  simp [this, lo, (J.under_gauss _).conv]

theorem good_gauss (a : 0 < s) (l : s ≤ t) : Good (J.gauss s - J.gauss t) where
  linked φ := by
    obtain ⟨Φ, p, k⟩ := exists_dominate (root_nonneg _) (root_ne _) φ
    simpa [diff_mul] using sub_mem (J.P_gauss (p.cv (root_nonneg _)) a l).1 (J.P_gauss (φ := cv Φ (root _) - φ) (fun u => sub_nonneg.2 (le_of_abs_le (k u))) a l).1
  nonneg p := let ⟨_, m, e⟩ := J.P_gauss p a l; J.mid_induction m le_rfl (e ▸ J.E.potential_nonneg₂ p.profile a l :)
  even := by rw [map_sub, J.rev_gauss a, J.rev_gauss (a.trans_le l)]
  pos {h} d := by
    have e {t} (p : 0 < t) : Δ h (conv (J.gauss t) h) = en (conv (J.gauss (t / 2)) h) ^ 2 := by
      rw [energyNorm_sq (Ball.conv_mem _ d), Δ_conv _ d, J.rev_gauss (half_pos p), mul_apply, ← conv_mul, J.gauss_mul (half_pos p) (half_pos p).le, add_halves]
    rw [map_sub, sub_apply, map_sub, e a, e (a.trans_le l), sub_nonneg, ← add_sub_cancel (s / 2) (t / 2), ← J.gauss_mul (half_pos a) (by linarith), mul_swap, conv_mul]
    exact pow_le_pow_left₀ (energyNorm_nonneg _) ((energyNorm_conv_le _ (Ball.conv_mem _ d)).trans (mul_le_of_le_one_left (energyNorm_nonneg _) (J.norm_gauss _))) 2

theorem tame_gauss (a : 0 < t) : Tame (J.gauss t) := fun φ K b W p c w => by
  obtain ⟨i, N, C, cN, k⟩ := J.split w c
  obtain ⟨B, l⟩ := J.E.mean_le p.profile a cN C
  refine ⟨‖conv (avg φ ⊚ J.gauss t) (W i)‖ + max B 0, eventually_atTop.2 ⟨i, fun j le => (norm_le_insert' ..).trans (add_le_add le_rfl ?_)⟩⟩
  obtain ⟨m, d, q, s, v⟩ := k j le
  rw [← map_sub, ← J.lo_mul, mul_swap (dirac _), ← mul_mul, conv_mul, conv_dirac]
  generalize T J.lo.1 (W j - W i) = h at m d q s v
  refine norm_le (J.mid_induction (J.conv_mid _ m) (p := (|·| ≤ max B 0)) (by simp) fun y => le_max_of_le_left ?_)
  rw [abs_of_nonneg ((p.avg.mul (J.gauss_pos t)).conv (J.mid_induction m le_rfl q) _), conv_apply, ← J.mean_eq a]
  exact l _ d q s v y

theorem gauss_total (a : 0 < s) (b : 0 < t) : Good (J.gauss s - J.gauss t) ∨ Good (J.gauss t - J.gauss s) := (le_total s t).imp (J.good_gauss a) (J.good_gauss b)

theorem good_hi (n : J.hi ≠ ⊤) (a : 0 < s) : Good (J.gauss s - dirac J.hi.1) := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (0 : V X)
  obtain ⟨b, sep⟩ := exists_far n (c.union (root _).2)
  obtain ⟨C, k⟩ := (J.tame_gauss a).len_le (root_nonneg _) (root_ne _) m b 0
  refine (linked_cluster (S := fun t => J.gauss s - J.gauss t) (I := Ici s) (s := 0) (t := C) (fun t l => (J.good_gauss a l).linked)
    (fun i p j q => by simpa using J.gauss_total (a.trans_le q) (a.trans_le p)) (fun h => (J.weakly_hi h).const_sub _)
    ((eventually_ge_atTop s).frequently.mono fun t l => ⟨l, (J.good_gauss a l).len_nonneg, ?_⟩)).2.2 fun _ => J.good_gauss a
  have := k (dirac 0 - J.gauss (t - s)) ((norm_sub_le_of_le (norm_dirac_le (0 : X)) (J.norm_gauss _)).trans (by norm_num))
  rw [mul_diff, mul_unit, J.gauss_mul a (sub_nonneg.2 l), add_sub_cancel] at this
  exact this (J.good_gauss a l) fun u i => (((J.under_gauss s).sub (J.under_gauss t)).P_eq_zero (J.good_gauss a l).linked (by simp) fun v j => sep u (.inl i) v (.inr j)).le

theorem good_lo (n : J.lo ≠ ⊥) (a : 0 < t) : Good (dirac J.lo.1 - J.gauss t) := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (0 : V X)
  obtain ⟨Z, B, cZ, le⟩ := J.E.potential_far (root_nonneg _).profile
  obtain ⟨b, out⟩ := exists_cell c (((cZ.image Grp.continuous_val).isClosed.preimage (continuous_const_add J.lo.1)).compl_mem_nhds
    fun ⟨y, _, e⟩ => J.hi_add_ne y ((add_far _).trans (e.trans (add_far _)).symm))
  obtain ⟨C, k⟩ := (tame_ball n).len_le (root_nonneg _) (root_ne _) m b (max B 0)
  refine (linked_cluster (S := fun s => J.gauss s - J.gauss t) (I := Ioc 0 t) (s := 0) (t := C + len (J.gauss 1 - J.gauss t)) (fun s l => (J.good_gauss l.1 l.2).linked)
    (fun i p j q => by simpa using J.gauss_total p.1 q.1) (fun h => (J.weakly_lo h).sub_const _) (Eventually.frequently ?_)).2.2 fun _ l => J.good_gauss l.1 l.2
  filter_upwards [Ioc_mem_nhdsGT a, Ioc_mem_nhdsGT one_pos] with s l l'
  have := k (J.gauss s - J.gauss 1) ((norm_sub_le_of_le (J.norm_gauss _) (J.norm_gauss _)).trans (by norm_num))
  rw [mul_diff, lo_mul, lo_mul] at this
  obtain ⟨-, mid, e⟩ := J.P_gauss (root_nonneg _) l'.1 l'.2
  replace := this (J.good_gauss l'.1 l'.2) fun u i => (J.mid_cases _).elim (fun ⟨y, v⟩ => le_max_of_le_left (by
    rw [← (mid _).1, ← v, ← res_apply, e]; exact le s l' y fun z => out u i ⟨y, z, v⟩)) fun z => le_max_of_le_right (z _ mid).le
  exact ⟨l, (J.good_gauss l.1 l.2).len_nonneg, by simp only [map_sub] at this ⊢; linarith⟩

end Jump
end Grand.Ball
