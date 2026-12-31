import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height

noncomputable section
namespace FiniteCoverTheory.Shadows.Raise
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz MeasureTheory Set Filter Topology
open scoped ENNReal
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {S : Super α} {θ G : α → ℝ} {a b η s t B M : ℝ} {X Y Z : α}

theorem second_order {D r : ℝ → ℝ} (l : a ≤ b) (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → D s - D t ≤ (t - s) * (r s - r t)) : D a ≤ D b := by
  have key (n : ℕ) : ∀ s t, a ≤ s → s ≤ t → t ≤ b → D s - D t ≤ 2⁻¹ ^ n * ((t - s) * (r s - r t)) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro s t x y z
      have p := ih s ((s + t) / 2) x (by linarith) (by linarith)
      have q := ih ((s + t) / 2) t (by linarith) (by linarith) z
      rw [pow_succ]; linarith
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_const _)
    fun n => key n a b le_rfl l le_rfl
  linarith

theorem integral_steps {A : GaussianFoundations.Flag α} {φ : α → ℝ} {c v : ℝ} (h : Integrates (fun t => φ (A t) - if t ≤ 0 then c else 0) v) (l : a ≤ b)
    (k : A.LawSupportedIn (Icc a b)) (bot : φ ⊥ = 0) :
    IntegrableOn (fun t => φ (A t)) (Ioc a b) ∧ ∫ t in Ioc a b, φ (A t) = v - a * c := by
  have i (x y : ℝ) : Integrates ((Ioc x y).indicator fun _ => c) (max (y - x) 0 * c) :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (by simp), by simp⟩
  obtain ⟨p, q⟩ := lawSupportedIn_Icc_iff.1 k
  have low {t} (x : t ≤ a) : A t = ⊤ := top_unique (p.ge.trans (A.step_le x))
  have top : φ ⊤ = c := by
    simpa [sub_eq_zero] using (h.integrable.integrableOn (s := Iic (min a 0))).congr_fun (g := fun _ => φ ⊤ - c)
      (fun t (x : t ≤ min a 0) => by simp [low (le_inf_iff.1 x).1, (le_inf_iff.1 x).2]) measurableSet_Iic
  refine ((h.sub ((i 0 a).sub (i a 0))).congr (fun _ => rfl) (by simp [← sub_mul])).on measurableSet_Ioc fun t => ?_
  have lo (x : t ≤ a) : φ (A t) = c := by rw [low x, top]
  have hi (x : b < t) : φ (A t) = 0 := by rw [q t x, bot]
  simp only [indicator_apply, mem_Ioc]; grind only

def restrict (S : Super α) (Q : α → Prop) (n : ∃ x, Q x ∧ S.P x) (h : ∀ x y, Q x → Q y → Q (x ⊔ y) ∧ Q (x ⊓ y)) (c : IsClosed {x | Q x}) :
    Super α where
  P x := Q x ∧ S.P x
  d := S.d
  nonempty := n
  sup x y := ⟨(h _ _ x.1 y.1).1, S.sup x.2 y.2⟩
  inf x y := ⟨(h _ _ x.1 y.1).2, S.inf x.2 y.2⟩
  super x y := S.super x.2 y.2
  bounded := S.bounded.imp fun _ k x p => k x p.2
  closed a := by simpa only [and_assoc] using c.and (S.closed a)

structure Best (S : Super α) (θ : α → ℝ) (η t : ℝ) (X : α) : Prop where
  mem : S.P X
  le {Z : α} : S.P Z → θ Z + η * S.d Z - t * rk Z ≤ θ X + η * S.d X - t * rk X

def Induced (S : Super α) (θ G : α → ℝ) : Prop := ∀ ⦃X Y⦄ (c : ℝ), S.P X → S.P Y → X ≤ Y →
  (∀ Z, S.P Z → X ≤ Z → Z ≤ Y → S.d Z - S.d X ≤ c * (rk Z - rk X)) → G Y - G X ≤ c * (θ Y - θ X)

section
variable (h : Supermodular θ 0 B) (pos : 0 < η)
include h pos

theorem Best.above (x : Best S θ η t X) (m : t ≤ η * M) (z : S.P Z) (l : X ≤ Z) : S.d Z - S.d X ≤ M * (rk Z - rk X) :=
  le_of_mul_le_mul_left (by linarith [x.le z, h.ge l, mul_le_mul_of_nonneg_right m (sub_nonneg.2 (rk_mono l))]) pos

theorem Best.below (x : Best S θ η t X) (m : B - t ≤ η * M) (z : S.P Z) (l : Z ≤ X) : S.d Z - S.d X ≤ M * (rk X - rk Z) :=
  le_of_mul_le_mul_left (by linarith [x.le z, h.le l, mul_le_mul_of_nonneg_right m (sub_nonneg.2 (rk_mono l))]) pos

variable [CompleteSpace α]

theorem exists_best (S : Super α) : ∃ X : ℝ → α, Antitone X ∧ ∀ t, Best S θ η t (X t) := by
  let T : Super α :=
    { P := S.P, d := fun x => θ x + η * S.d x, nonempty := S.nonempty, sup := S.sup, inf := S.inf
      super := fun {x y} p q => by linarith [h.add_le x y, mul_le_mul_of_nonneg_left (S.super p q) pos.le]
      bounded := S.bounded.elim fun C k => ⟨θ ⊤ + η * C, fun x p => by linarith [h.ge (le_top (a := x)), mul_le_mul_of_nonneg_left (k x p) pos.le]⟩
      closed := fun c => isClosed_iff_frequently.2 fun x f => by
        simp only [mem_ofPred_eq, ← sub_le_iff_le_add', ← div_le_iff₀' pos] at f ⊢
        exact S.of_tendsto tendsto_id (((h.continuous.tendsto x).const_sub c).div_const η) f }
  refine ⟨fun t => T.best (-t), fun s t l => T.best_mono (neg_le_neg l), fun t => ⟨T.best_mem _, fun z => ?_⟩⟩
  simpa only [neg_mul, ← sub_eq_add_neg] using (T.le_H z (-t)).trans (T.H_eq _).le

theorem piece (g : Induced S θ G) (m : B ≤ η * M) (M0 : 0 ≤ M) (x : Best S θ η t X) (y : Best S θ η s Y) (l : X ≤ Y) (s0 : 0 ≤ s) (tB : t ≤ B) :
    G Y - s * S.d Y ≤ G X - s * S.d X + (M + 1) * ((t - s) * (rk Y - rk X)) := by
  obtain ⟨b, mono, mem, top⟩ : ∃ b : ℝ → α, Monotone b ∧ (∀ w, b w ∈ Icc X Y ∧ S.P (b w)) ∧
      ∀ w Z, Z ∈ Icc X Y ∧ S.P Z → S.d Z + w * rk Z ≤ S.d (b w) + w * rk (b w) :=
    let T := restrict S (· ∈ Icc X Y) ⟨X, ⟨le_rfl, l⟩, x.mem⟩
      (fun a b p q => ⟨⟨le_sup_of_le_left p.1, sup_le p.2 q.2⟩, le_inf p.1 q.1, inf_le_of_left_le p.2⟩) isClosed_Icc
    ⟨T.best, T.best_mono, T.best_mem, fun w Z z => (T.le_H z w).trans (T.H_eq w).le⟩
  have lo : X = b (-(M + 1)) := eq_of_le_of_rk_le (mem _).1.1 <| by
    linarith [top (-(M + 1)) X ⟨⟨le_rfl, l⟩, x.mem⟩, x.above h pos (tB.trans m) (mem (-(M + 1))).2 (mem _).1.1]
  have hi : b (M + 1) = Y := eq_of_le_of_rk_le (mem _).1.2 <| by
    linarith [top (M + 1) Y ⟨⟨l, le_rfl⟩, y.mem⟩, y.below h pos (M := M) (by linarith) (mem (M + 1)).2 (mem _).1.2]
  have key := second_order (a := -(M + 1)) (b := M + 1) (r := fun w => -((s + η * (M + 1)) * rk (b w)))
    (D := fun w => s * S.d (b w) - G (b w) + w * (θ Y + η * S.d Y - s * rk Y - (θ (b w) + η * S.d (b w) - s * rk (b w)))) (by linarith)
    fun v w i j _ => by
      have e := g (-v) (mem v).2 (mem w).2 (mono j) fun Z z p q => by linarith [top v Z ⟨⟨(mem v).1.1.trans p, q.trans (mem w).1.2⟩, z⟩]
      linarith [mul_le_mul_of_nonneg_left (top w _ (mem v)) (by positivity : 0 ≤ s + η * (M + 1)),
        mul_le_mul_of_nonneg_left (top v _ (mem w)) (mul_nonneg pos.le (sub_nonneg.2 i)),
        mul_le_mul_of_nonneg_left (y.le (mem w).2) (sub_nonneg.2 j), mul_le_mul_of_nonneg_left (rk_mono (mono j)) (by positivity : 0 ≤ η * v ^ 2)]
  simp only [← lo, hi] at key
  linarith [mul_le_mul_of_nonneg_left (x.le y.mem) (by positivity : 0 ≤ M + 1)]

theorem le_integral (g : Induced S θ G) (B0 : 0 ≤ B) (top : S.P ⊤) (first : ∀ Y, S.P Y → (∀ Z, S.P Z → Z ≤ Y → S.d Z ≤ S.d Y) → G Y ≤ B * S.d Y)
    {X : ℝ → α} (anti : Antitone X) (x : ∀ t, Best S θ η t (X t)) :
    IntervalIntegrable (fun t => S.d (X t)) volume 0 B ∧ G ⊤ ≤ ∫ t in (0 : ℝ)..B, S.d (X t) := by
  obtain ⟨M, M0, m⟩ : ∃ M ≥ 0, B ≤ η * M := ⟨B / η, by positivity, (mul_div_cancel₀ _ pos.ne').ge⟩
  have slope {s t} (p : 0 ≤ s) (l : s ≤ t) := (x s).below h pos (M := M) (by linarith) (x t).mem (anti l)
  have r : Antitone fun t => M * rk (X t) := fun s t l => mul_le_mul_of_nonneg_left (rk_mono (anti l)) M0
  have int {s t} (p : 0 ≤ s) (l : s ≤ t) : IntervalIntegrable (fun t => S.d (X t)) volume s t := by
    have : AntitoneOn (fun t => S.d (X t) + M * rk (X t)) (uIcc s t) := fun u i v _ k => by
      rw [uIcc_of_le l] at i; linarith [slope (p.trans i.1) k]
    simpa using (this.intervalIntegrable (μ := volume)).sub r.intervalIntegrable
  have key := second_order (D := fun t => G (X t) - t * S.d (X t) + ∫ u in (0 : ℝ)..t, S.d (X u)) (r := fun t => (2 * M + 1) * rk (X t)) B0
    fun s t p l q => by
      have e := intervalIntegral.integral_mono_on l (intervalIntegrable_const (c := S.d (X t) - M * (rk (X s) - rk (X t)))) (int p l) fun u i => by
        linarith [slope (p.trans i.1) i.2, r i.1]
      rw [intervalIntegral.integral_const, smul_eq_mul] at e
      linarith [piece h pos g m M0 (x t) (x s) (anti l) p q, intervalIntegral.integral_add_adjacent_intervals (int le_rfl p) (int p l)]
  have lo := g 0 (x 0).mem top le_top fun Z z l _ => (x 0).above h pos (by simp) z l
  have hi := first _ (x B).mem fun Z z l => by linarith [(x B).below h pos (M := 0) (by simp) z l]
  rw [intervalIntegral.integral_same] at key
  exact ⟨int le_rfl B0, by linarith⟩

end

theorem tendsto_step {Ω : α → Prop} {E : GaussianFoundations.Flag α} {X : ℕ → α} (h : Supermodular θ a b) (lat : IsLat Ω) (e : IsShadow Ω θ E) (m : ∀ n, Ω (X n))
    (c : ContinuousAt (fun t => rk (E t)) t) (k : ∀ ε > 0, ∀ᶠ n in atTop, θ (E t) - t * rk (E t) - ε ≤ θ (X n) - t * rk (X n)) :
    Tendsto X atTop (𝓝 (E t)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (Metric.tendsto_nhds.1 c (ε / 4) (by positivity))
  filter_upwards [k (δ * (ε / 4)) (by positivity)] with n k
  have u : exc (X n) (E (t - δ)) ≤ ε / 4 := le_of_mul_le_mul_left (by
    rw [exc]
    linarith [h.add_le (X n) (E (t - δ)), e.max (t - δ) (lat.sup (m n) (e.mem (t - δ))), e.max t (lat.inf (m n) (e.mem (t - δ))),
      congrArg (t * ·) (rk_sup_add_inf (X n) (E (t - δ)))]) d
  have v : exc (E (t + δ)) (X n) ≤ ε / 4 := le_of_mul_le_mul_left (by
    rw [excess_eq_rank_sub_rank_inf₂]
    linarith [h.add_le (E (t + δ)) (X n), e.max t (lat.sup (e.mem (t + δ)) (m n)), e.max (t + δ) (lat.inf (e.mem (t + δ)) (m n)),
      congrArg (t * ·) (rk_sup_add_inf (E (t + δ)) (X n))]) d
  rw [dist_eq_excess_add_excess]
  linarith [excess_triangle₄ (X n) (E (t - δ)) (E t), excess_triangle₄ (E t) (E (t + δ)) (X n), excess_of_ge₂ (E.step_le (sub_le_self t d.le)),
    excess_of_ge₂ (E.step_le (le_add_of_nonneg_right (a := t) d.le)), (abs_lt.1 (near (x := t - δ) (by simp [abs_of_pos d]))).2,
    (abs_lt.1 (near (x := t + δ) (by simp [abs_of_pos d]))).1]

open Classical in
def loss (S : Super α) (X : α) : ℝ≥0∞ := if S.P X then .ofReal (-S.d X) else ∞

theorem lowerSemicontinuous_loss (S : Super α) : LowerSemicontinuous (loss S) := lowerSemicontinuous_iff_isClosed_preimage.2 fun c => by
  obtain rfl | n := eq_or_ne c ∞
  · simp
  convert S.closed (-c.toReal) using 1
  ext X; by_cases x : S.P X <;> simp [loss, x, n, ENNReal.ofReal_le_iff_le_toReal n, neg_le]

theorem measurable_step {f : α → ℝ≥0∞} (h : LowerSemicontinuous f) (A : GaussianFoundations.Flag α) : Measurable fun t => f (A t) :=
  measurable_of_Ioi fun c => A.measurableSet_step (h.isOpen_preimage c)

def HasSteps (Ω P : α → Prop) (d : α → ℝ) : Prop := ∀ ⦃X Y⦄ (w m : ℝ), Ω X → Ω Y → P X → P Y →
  (∀ Z, Ω Z → P Z → X ≤ Z → Z ≤ Y → d Z + w * rk Z ≤ m) → ∀ Z, P Z → X ≤ Z → Z ≤ Y → d Z + w * rk Z ≤ m

theorem lintegral_shadow_le [CompleteSpace α] {Ω : α → Prop} {A E : GaussianFoundations.Flag α} (neg : ∀ X, S.P X → S.d X ≤ 0) (bot : S.P ⊥) (top : S.P ⊤)
    (lat : IsLat Ω) (cl : IsClosed {X | Ω X}) (dense : ∀ X, Ω X → ∃ᶠ Y in 𝓝 X, Ω Y ∧ S.P Y) (steps : HasSteps Ω S.P S.d) (B0 : 0 ≤ B)
    (sc : A.LawSupportedIn (Icc 0 B)) (e : IsShadow Ω A.meanOn E) : ∫⁻ t in Ioc 0 B, loss S (E t) ≤ ∫⁻ t in Ioc 0 B, loss S (A t) := by
  by_cases fin : ∫⁻ t in Ioc 0 B, loss S (A t) = ∞
  · simp [fin]
  have lsc := lowerSemicontinuous_loss S
  have h := supermodular_meanOn sc
  have ae : ∀ᵐ t ∂volume.restrict (Ioc 0 B), S.P (A t) := (ae_lt_top (measurable_step lsc A) fin).mono fun t l => by
    by_contra n; simp [loss, n] at l
  have real {X} (x : S.P X) : (loss S X).toReal = -S.d X := by simp [loss, x, neg X x]
  have int {Y} (y : S.P Y) : IntegrableOn (fun t => S.d (A t ⊓ Y)) (Ioc 0 B) := by
    refine ((integrable_toReal_of_lintegral_ne_top (measurable_step lsc A).aemeasurable fin).sub' (integrable_const (S.d Y))).mono'
      ((measurable_step (lsc.comp (g := (· ⊓ Y)) (by fun_prop)) A).ennreal_toReal.neg.aestronglyMeasurable.congr
        (ae.mono fun t p => by simp [real (S.inf p y)])) (ae.mono fun t p => ?_)
    rw [Real.norm_of_nonpos (neg _ (S.inf p y)), real p]; linarith [S.super p y, neg _ (S.sup p y)]
  have mean (Y : α) := integral_steps (φ := fun X => rk (X ⊓ Y)) (A.integrates_meanOn Y) B0 sc (by simp [rk_bot])
  let R := restrict S Ω ⟨⊥, lat.bot, bot⟩ (fun _ _ x y => ⟨lat.sup x y, lat.inf x y⟩) cl
  have g : Induced R A.meanOn fun Y => ∫ t in Ioc 0 B, S.d (A t ⊓ Y) := fun X Y c x y l k => by
    have := integral_mono_ae ((int y.2).sub' (int x.2)) (((mean Y).1.sub' (mean X).1).const_mul c) <| ae.mono fun t p => by
      have i := steps (-c) (S.d X - c * rk X) x.1 y.1 x.2 y.2 (fun Z o z i j => by have : S.d Z - S.d X ≤ _ := k Z ⟨o, z⟩ i j; linarith)
        (A t ⊓ Y ⊔ X) (S.sup (S.inf p y.2) x.2) le_sup_right (sup_le inf_le_right l)
      have j := S.super (S.inf p y.2) x.2
      have r := congrArg (c * ·) (rk_sup_add_inf (A t ⊓ Y) X)
      rw [inf_assoc, inf_eq_right.2 l] at j r
      linarith
    rw [integral_const_mul, integral_sub (int y.2) (int x.2), integral_sub (mean Y).1 (mean X).1, (mean Y).2, (mean X).2] at this
    linarith
  choose X anti best using fun n : ℕ => exists_best h (Nat.one_div_pos_of_nat (n := n)) R
  have lint {X : ℝ → α} (p : ∀ᵐ t ∂volume.restrict (Ioc 0 B), S.P (X t)) (i : IntegrableOn (fun t => S.d (X t)) (Ioc 0 B)) :
      ∫⁻ t in Ioc 0 B, loss S (X t) = .ofReal (-∫ t in Ioc 0 B, S.d (X t)) := by
    rw [← integral_neg, ofReal_integral_eq_lintegral_ofReal (f := fun t => -S.d (X t)) i.neg (p.mono fun t p => neg_nonneg.2 (neg _ p))]
    exact lintegral_congr_ae (p.mono fun t p => by simp [loss, p])
  have key (n) := le_integral h Nat.one_div_pos_of_nat g B0 ⟨lat.top, top⟩ (fun Y y k => by
    refine (integral_mono_ae (int y.2) (integrable_const (S.d Y)) <| ae.mono fun t p => ?_).trans_eq (by simp [B0, R, restrict])
    simpa using steps 0 (S.d Y) lat.bot y.1 bot y.2 (fun Z o z _ l => by rw [zero_mul, add_zero]; exact k Z ⟨o, z⟩ l) _ (S.inf p y.2) bot_le
      inf_le_right) (anti n) (best n)
  have lim : ∀ᵐ t, Tendsto (X · t) atTop (𝓝 (E t)) := by
    have : Antitone fun t => rk (E t) := fun _ _ l => rk_mono (E.step_le l)
    filter_upwards [this.countable_not_continuousAt.ae_notMem volume] with t c
    refine tendsto_step h lat e (fun n => (best n t).mem.1) (not_not.1 c) fun ε p => ?_
    obtain ⟨Y, y, l⟩ := ((dense _ (e.mem t)).and_eventually
      (((h.continuous.tendsto _).sub ((continuous_rk.tendsto _).const_mul t)).eventually_const_lt (sub_lt_self _ p))).exists
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (S.d Y)).eventually_const_lt ((sub_neg.2 l).trans_eq (zero_mul _).symm)] with n k
    have i : A.meanOn Y + 1 / ((n : ℝ) + 1) * S.d Y - _ ≤ _ + _ * S.d (X n t) - _ := (best n t).le y
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.one_div_pos_of_nat (n := n)).le (neg _ (best n t).mem.2)]
  calc _ ≤ ∫⁻ t in Ioc 0 B, liminf (fun n => loss S (X n t)) atTop :=
        lintegral_mono_ae (ae_restrict_of_ae (lim.mono fun t k => (le_liminf_iff).2 fun c l => k.eventually (lsc _ c l)))
    _ ≤ _ := lintegral_liminf_le' fun n => (key n).1.1.aemeasurable.neg.ennreal_ofReal.congr (.of_forall fun t => by
        simp [loss, (best n t).mem.2, R, restrict])
    _ ≤ _ := liminf_le_of_frequently_le' <| .of_forall fun n => by
        have k := (key n).2
        simp only [inf_top_eq, intervalIntegral.integral_of_le B0] at k
        rw [lint (.of_forall fun t => (best n t).mem.2) (key n).1.1, lint ae (by simpa using int top)]
        exact ENNReal.ofReal_le_ofReal (neg_le_neg k)

end FiniteCoverTheory.Shadows.Raise
