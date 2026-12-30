import Gln.GaussianModel.AllRanks.Chart.Cuts
import Gln.GaussianModel.AllRanks.Chart.Linear

noncomputable section

namespace Grand.Series.Twist
open Limit Tube Ample Finset Filter
open scoped Classical

variable {n : ℕ} {P ι : Type} {N N' : Window} {j : ℤ} {R S K t : ℝ} {p : P}

abbrev Beyond (Q : ℝ → ℝ → Prop) : Prop := ∀ᶠ C : ℕ in atTop, ∀ R S, big R ^ C ≤ S → Q R S

theorem beyond_of {H : ℝ → ℝ} {Q : ℝ → ℝ → Prop} (b : Bounded (fun R => R) H) (h : ∀ R S, H R ≤ S → Q R S) : Beyond Q :=
  b.exists_le.elim fun C l => (eventually_ge_atTop C).mono fun _ o R S u => h R S ((l R).trans ((big_pow_le R o).trans u))

theorem omega_ne_zero {U : Chart n N} {F B} (h : U.weight F B ≠ 0) : U.ω B ≠ 0 := by
  obtain ⟨x, p, rfl, z⟩ := Datum.exists_of_sum_ne h
  rw [Chart.ω, Datum.ball, Datum.sum_ball]
  refine (lt_of_lt_of_le ?_ (single_le_finsum 1 ((U.box.finite_support p.1).subset fun γ z => ?_) fun γ => ite_nonneg (U.box.nonneg _) le_rfl)).ne'
  · simpa [p] using (U.box.nonneg x).lt_of_ne' (left_ne_zero_of_mul z)
  · simp_all

theorem smooth_stepAt {R r : ι → ℝ} {b : ι → Box n} {j : ι → ℤ} (hb : Bounded R fun i => (b i).height)
    (hj : Bounded R fun i => (11 / 10 : ℝ) ^ (j i).natAbs) (hr : Bounded R r) (pos : ∀ i, 0 ≤ r i) :
    Smooth R b fun i x => stepAt (j i) (r i * x.density) := by
  have one {y : ℝ} (h : y ≤ 2⁻¹) : step √y = 1 := step_eq_one ((Real.sqrt_le_left (by norm_num)).2 (by linarith))
  have s : (fun y => step √y).HasTemperateGrowth := by
    refine hasTemperateGrowth_of_ends (b := 0) (contDiff_iff_contDiffAt.2 fun y => ?_) le_rfl (fun y h => one (by linarith))
      fun y h => by simpa using step_eq_zero (Real.le_sqrt_of_sq_le (by linarith))
    rcases eq_or_ne y 0 with rfl | z
    · exact (contDiffAt_const (c := 1)).congr_of_eventuallyEq ((eventually_le_nhds (by norm_num)).mono fun _ => one)
    · exact contDiff_step.comp_contDiffAt y (Real.contDiffAt_sqrt z)
  obtain ⟨f, t, e⟩ := exists_temperate_density (n := n) ((Bounded.const 2).mul hb)
  have c : Bounded R fun i => r i / (11 / 10) ^ j i := hr.div (hj.of_nonneg (fun _ => by positivity) fun _ => (zpow_le_abs _).2)
  refine (((Temperate.fixed s).comp ((Temperate.const (c.pow 2)).mul t)).smoothOn hb).congr fun i x m => ?_
  have := Coord.density_pos (Box.proper m).posDef
  have := pos i
  rw [e i _ (Box.heightLE m).1, ← mul_pow, Real.sqrt_sq (by positivity), stepAt, div_mul_eq_mul_div]

theorem bounded_finite {T E : Type} [Finite T] [Norm E] {R : ι → ℝ} (f : T → E) (e : ι → T) : Bounded R fun i => f (e i) :=
  .of_exists (g := fun k _ => f k) (fun _ => .const _) fun i => ⟨e i, le_rfl⟩

structure Partner (c : P → Chain n) (N N' : Window) where
  time : P → ℝ → ℝ
  power : ℕ
  up {p : P} {t R : ℝ} : t ∈ (c p).times N'.mod → ((c p).ball N (time p t)).HeightLE R → ((c p).ball N' t).HeightLE (big R ^ power)
  down {p : P} {t R : ℝ} : t ∈ (c p).times N'.mod → ((c p).ball N' t).HeightLE R → ((c p).ball N (time p t)).HeightLE (big R ^ power)
  exists_ratio (d : Datum n N') : ∃ r > 0, ∀ p, ∀ t ∈ (c p).times N'.mod, ∀ x : Coord n, x.Proper → (c p).ball N' t = d.ball x →
    ((c p).ball N (time p t)).density = r * (d.ball x).density
  datum : Datum n N' → Datum n N
  lin : Datum n N' → Coord n →L[ℝ] Coord n
  loss : Datum n N' → ℝ
  ball_eq {p : P} {t R : ℝ} {d : Datum n N'} {x : Coord n} : t ∈ (c p).times N'.mod → x.ShapeLE R → (c p).ball N' t = d.ball x →
    (lin d x).ShapeLE (loss d * R) ∧ (c p).ball N (time p t) = (datum d).ball (lin d x)

namespace Partner
variable {c : P → Chain n} (σ : Partner c N N')

theorem exists_factor : ∃ ρ : AtomicBall n N' → ℝ, (∀ B, 0 < ρ B) ∧ (Set.range ρ).Finite ∧ (∀ d : Datum n N', ∃ r ≥ 0, ∀ x : Coord n, x.Proper → ρ (d.ball x) = r) ∧
    ∀ p, ∀ t ∈ (c p).times N'.mod, ((c p).ball N (σ.time p t)).density = ρ ((c p).ball N' t) * ((c p).ball N' t).density := by
  choose r pos e using σ.exists_ratio
  have : Nonempty (Datum n N') := ⟨⊥, 1⟩
  let Q (B : AtomicBall n N') (d : Datum n N') := ∃ x : Coord n, x.Proper ∧ B = d.ball x
  refine ⟨fun B => r (Classical.epsilon (Q B)), fun _ => pos _, (Set.finite_range r).subset (Set.range_comp_subset_range _ r),
    fun d => ⟨r (Classical.epsilon fun d' => ∃ γ, d'.atoms = (d.turn γ).atoms), (pos _).le, fun x p => ?_⟩, fun p t m => ?_⟩
  · exact congrArg (fun Q => r (Classical.epsilon Q)) <| funext fun d' => propext ⟨fun ⟨y, q, e⟩ => ((Datum.ball_eq_iff p q).1 e).imp fun _ => And.right,
      fun ⟨γ, e⟩ => ⟨_, p.act γ, (Datum.ball_eq_iff p (p.act γ)).2 ⟨γ, rfl, e⟩⟩⟩
  by_cases full : ((c p).ball N' t).rank = n
  · obtain ⟨x, q, b⟩ := Classical.epsilon_spec (p := Q _) (AtomicBall.exists_datum full)
    rw [e _ p t m x q b, ← b]
  · rw [AtomicBall.density_of_rank full, mul_zero]
    exact AtomicBall.density_of_rank fun r => full ((exists_heightLE r).elim fun _ h => (σ.up m h).rank_eq)

def factor : AtomicBall n N' → ℝ := σ.exists_factor.choose

theorem factor_pos (B) : 0 < σ.factor B := σ.exists_factor.choose_spec.1 B

def FactorLE (K : ℝ) : Prop := ∀ B, σ.factor B ≤ K ∧ 1 ≤ K * σ.factor B

theorem eventually_factorLE : ∀ᶠ K in atTop, σ.FactorLE K := by
  filter_upwards [σ.exists_factor.choose_spec.2.1.eventually_all.2 fun r _ => (eventually_ge_atTop r).and (eventually_ge_atTop (1 / r))] with K h B
  exact (h _ ⟨B, rfl⟩).imp_right (div_le_iff₀ (σ.factor_pos B)).1

def exact (j : ℤ) (B : AtomicBall n N') : ℝ := stepAt j (σ.factor B * B.density)

def cut (R : ℝ) (j : ℤ) (B : AtomicBall n N') : ℝ := Ample.cut (cutRadius n N' R) B - plateau N' R B + plateau N' R B * σ.exact j B

theorem exact_ball (m : t ∈ (c p).times N'.mod) (j) : σ.exact j ((c p).ball N' t) = exactCut N j 0 ((c p).ball N (σ.time p t)) := by
  rw [exactCut_zero, σ.exists_factor.choose_spec.2.2.2 p t m]; rfl

theorem cut_sub (R j j' B) : σ.cut R j' B - σ.cut R j B = plateau N' R B * (σ.exact j' B - σ.exact j B) := by unfold cut; ring

theorem cut_origin [NeZero n] (R j) : σ.cut R j 0 = 1 := by
  have : (0 : AtomicBall n N').density = 0 := AtomicBall.density_of_rank (by simpa using (NeZero.ne n).symm)
  simpa [cut, exact, basicCut, this] using basicCut_origin (N := N') (NeZero.ne n) R j 0

theorem exceptional_exact {R S : ι → ℝ} {j : ι → ℤ} (hS : Bounded R S) (hj : Bounded R fun i => (11 / 10 : ℝ) ^ (j i).natAbs) :
    Exceptional R (fun _ => N') fun i B => plateau N' (S i) B * σ.exact (j i) B := by
  have h := exceptional_plateau (n := n) (N := fun _ => N') (.const _) hS
  obtain ⟨r, u, v⟩ := h.height
  replace u := (Bounded.const 2).mul u
  choose ρ pos e using σ.exists_factor.choose_spec.2.2.1
  refine (h.mul (exceptional_cover_mul (W := fun i => σ.exact (j i)) h.size u ((smooth_stepAt
    ((u.comp _).of_nonneg (fun _ => (Box.height_pos _).le) fun p => mem_indices.1 p.2.2) (hj.comp Sigma.fst)
    (bounded_finite (fun d => ρ d * Nat.card d.tors) (·.2.1.2.1)) fun _ => mul_nonneg (pos _) (Nat.cast_nonneg _)).congr fun i x m => ?_)).weight).congr fun i B => ?_
  · rw [exact, factor, e _ x (Box.proper m), Datum.density_ball _ (Box.proper m), mul_assoc]
  · exact mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => by rw [cover_eq_one (v i B z) le_rfl, one_mul])

theorem basic_cut {R S : ι → ℝ} {j : ι → ℤ} (hS : Bounded R S) (hj : Bounded R fun i => (11 / 10 : ℝ) ^ (j i).natAbs) :
    Basic R (fun _ => N') fun i => σ.cut (S i) (j i) :=
  have hN : Bounded R fun _ => (N'.size : ℝ) := .const _
  ⟨hN, ((weight_cut hN hS).sub (exceptional_plateau hN hS).weight).add (σ.exceptional_exact hS hj).weight,
    fun i => 2 * cutRadius n N' (S i), (Bounded.const 2).mul ((bounded_reach hN hS).pow _), fun _ => mul_pos two_pos (zero_lt_one.trans_le one_le_cutRadius),
    fun _ _ z => moderate_of_cut fun e => z (by simp [cut, plateau, e])⟩

theorem basic_fixed (R j) : Basic id (fun _ => N') fun _ => σ.cut R j := σ.basic_cut (.const R) (.const _)

theorem beyond_cut : Beyond fun H R => ∀ U : Chart n N, U.height = H → ∀ j, U.Adapted j → ∀ p, c p ∈ U.patch → ∀ t ∈ (c p).times N'.mod,
    σ.cut R j ((c p).ball N' t) = exactCut N j 0 ((c p).ball N (σ.time p t)) := by
  obtain ⟨m, K⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (r := (11 / 10 : ℝ)) (by norm_num)).eventually σ.eventually_factorLE).exists
  obtain ⟨C, sub⟩ := exists_omega_subset n
  have := bounded_reach (n := n) (R := fun R => R) (N := fun _ => N) (.const _) .self
  refine beyond_of (H := fun H => max (reach n N H * (11 / 10) ^ m) (max (reach n N H) N'.size ^ C)) (by bounded) ?_
  rintro _ R l U rfl j A p mem t time
  have om : c p ∈ Omega N' (reach n N' R) := Omega_mono ((le_of_max_le_right l).trans le_reach) <| sub N N' _ (le_max_of_le_left two_le_reach)
    (le_max_of_le_left size_le_reach) (le_max_right ..) (Omega_mono (le_max_left ..) (Chart.mem_reach mem le_rfl))
  have e (k : ℤ) (o : k.natAbs ≤ j.natAbs + m) := (inReach_of_le (n := n) (N := N') (k := k) (R := R) <| (pow_le_pow_right₀ (by norm_num) o).trans <|
    le_trans (by rw [pow_add]; gcongr; exact (A.inReach le_rfl).1) (le_of_max_le_left l)).basicCut_eq om time
  rw [← σ.exact_ball time]
  generalize (c p).ball N' t = B at e
  have a := e (j + m) (by omega)
  have b := e (j - m) (by omega)
  have u : σ.exact j B ≤ stepAt (j + m) B.density := by
    rw [exact, ← stepAt_add j m, zpow_natCast]; exact stepAt_anti _ (by nlinarith [(K B).2, B.density_nonneg])
  have v : stepAt (j - m) B.density ≤ σ.exact j B := by
    rw [exact, ← stepAt_add (j - m) m, zpow_natCast, sub_add_cancel]; exact stepAt_anti _ (by nlinarith [(K B).1, B.density_nonneg])
  rw [basicCut, exactCut_zero] at a b
  have := plateau_le_one R B
  unfold cut; apply le_antisymm <;> nlinarith

def bound (R : ℝ) : ℝ := 2 * big (2 * R) ^ σ.power

theorem bounded_bound {R S : ι → ℝ} (h : Bounded R S) : Bounded R fun i => σ.bound (S i) := by unfold bound; bounded

def near (U : Chart n N) : Finset (Index n N') := (indices n N' (σ.bound U.height)).filter fun i => U.height ≤ σ.bound ((atlas n).box i.1).height

def coef (U : Chart n N) (V : Chart n N') (x : Coord n) : ℝ := ∑ γ ∈ turns n (σ.loss V.datum * (2 * V.height) * (2 * U.height)),
  (if ((σ.datum V.datum).turn γ).atoms = U.datum.atoms then 1 else 0) * U.box.ω ((σ.lin V.datum x).act γ)

def part (U : Chart n N) (V : Chart n N') : AtomicBall n N' → ℝ := V.weight (σ.coef U V)

theorem part_ball (m : t ∈ (c p).times N'.mod) (U V) : σ.part U V ((c p).ball N' t) = V.ω ((c p).ball N' t) * U.ω ((c p).ball N (σ.time p t)) := by
  refine (Datum.sum_congr fun x q b => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)).trans (Datum.sum_mul ..)
  obtain ⟨s, e⟩ := σ.ball_eq m (Box.heightLE (V.box.mem_of_ne q.1 z)).1 b
  rw [e, Chart.ω, Datum.ball, Datum.sum_ball]
  simp only [Datum.frame_datum, Datum.frame_forms, s.proper.coords_forms, coef, ite_mul, one_mul, zero_mul]
  exact (finsum_eq_sum_of_support_subset _ fun γ z => mem_turns s (Box.heightLE (U.box.mem_of_ne (s.1.act γ) (ite_ne_right_iff.1 z).2)).1).symm

theorem exceptional_part {R : ι → ℝ} {U : ι → Chart n N} {V : ι → Chart n N'} (u : Chart.IsBounded R U) (v : Chart.IsBounded R V) :
    Exceptional R (fun _ => N') fun i => σ.part (U i) (V i) := by
  have k := ((bounded_finite σ.loss fun i => (V i).datum).mul ((Bounded.const 2).mul v.height)).mul ((Bounded.const 2).mul u.height)
  refine v.exceptional (Temperate.smoothOn (.sum (bounded_turns k) ?_) v.height)
  let I := Σ i, turns n (σ.loss (V i).datum * (2 * (V i).height) * (2 * (U i).height))
  exact (Temperate.const ((Bounded.const 1).ite (.const 0))).mul <| (u.temperate.reindex (fun p : I => p.1) .self).comp <|
    (temperate_act (k.comp fun p : I => p.1) fun p => p.2.2).comp (.linear (bounded_finite σ.lin _))

variable (h : 3 ≤ N'.size)

def bit (R : ℝ) (j : ℤ) (U : Chart n N) (V : Chart n N') (B : AtomicBall n N') : ℝ := σ.part U V B * (σ.cut R (j + 1) B - σ.cut R j B)

def step (R : ℝ) (j : ℤ) (U : Chart n N) (B : AtomicBall n N') : ℝ := ∑ i ∈ σ.near U, σ.bit R j U (.of h i) B

theorem basic_bit {R S : ι → ℝ} {j : ι → ℤ} {U : ι → Chart n N} {V : ι → Chart n N'} (u : Chart.IsBounded R U) (v : Chart.IsBounded R V)
    (hS : Bounded R S) (hj : Bounded R fun i => (11 / 10 : ℝ) ^ (j i).natAbs) : Basic R (fun _ => N') fun i => σ.bit (S i) (j i) (U i) (V i) :=
  ((σ.exceptional_part u v).mul ((σ.basic_cut hS ((hj.mul (.const (11 / 10))).of_nonneg (fun _ => by positivity) fun i => by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega))).weight.sub (σ.basic_cut hS hj).weight)).basic

theorem basic_pair (R j U V) : Basic id (fun _ => N') fun _ => σ.bit R j U V := σ.basic_bit (Chart.isBounded U) (Chart.isBounded V) (.const R) (.const _)

theorem step_origin [NeZero n] (R j U) : σ.step h R j U 0 = 0 := by simp [step, bit, cut_origin]

theorem step_ball (m : t ∈ (c p).times N'.mod) (R j) (h₀ : 3 ≤ N.size) (i) : σ.step h R j (.of h₀ i) ((c p).ball N' t) =
    (Chart.of h₀ i).ω ((c p).ball N (σ.time p t)) * (σ.cut R (j + 1) ((c p).ball N' t) - σ.cut R j ((c p).ball N' t)) := by
  simp only [step, bit, σ.part_ball m, ← sum_mul]
  by_cases z : (Chart.of h₀ i).ω ((c p).ball N (σ.time p t)) = 0
  · simp [z]
  rw [near, sum_filter_of_ne, ← cover_eq_sum, cover_eq_one (R' := σ.bound _) (σ.up m (Box.heightLE_of_sum _ z)) le_rfl, one_mul]
  exact fun i' _ z' => (height_lt z (σ.down m (Box.heightLE_of_sum _ z'))).le

theorem beyond_step (h₀ : 3 ≤ N.size) : Beyond fun R S => ∀ j p, ∀ t ∈ (c p).times N'.mod,
    σ.cut R (j + 1) ((c p).ball N' t) - σ.cut R j ((c p).ball N' t) = ∑ i ∈ indices n N S, σ.step h R j (.of h₀ i) ((c p).ball N' t) :=
  beyond_of (σ.bounded_bound (bounded_coverHeight (n := n) (N := fun _ => N') (.const _) .self)) fun R S l j p t m => by
    simp only [σ.step_ball h m, ← sum_mul, ← cover_eq_sum, cut_sub]
    by_cases z : plateau N' R ((c p).ball N' t) = 0
    · simp [z]
    · rw [cover_eq_one (σ.down m (heightLE_of_plateau z)) l, one_mul]

end Partner
end Grand.Series.Twist
