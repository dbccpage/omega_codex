import Gln.GaussianModel.FiniteCovers.GenericPrime.Strips.RoundedFlags
import Gln.GaussianModel.FiniteCovers.GenericPrime.Twist
import Gln.GaussianModel.FiniteCovers.CostFunction.FlagApproximation
import Gln.GaussianModel.FiniteCovers.Cells.Energy

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Real Isolation Probes
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Cost.Target P) {ℓ ξ R γ η : ℝ} {S : Finset Nat.Primes}
  {𝓕 : Z → ℕ → L.SubspaceFlag} {z : Z}

structure Wide (ξ : ℝ) (S : Finset Nat.Primes) : Prop where
  subset : S ⊆ window ξ
  ge : 1 / 200 ≤ weight S
  le : weight (window ξ) ≤ 1

theorem Wide.nonempty (h : Wide ξ S) : S.Nonempty := Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (by norm_num) h.ge).ne'

theorem Wide.le_one (h : Wide ξ S) : weight S ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg h.1 fun q _ _ => (log_div_pos q).le).trans h.le

variable {T} in
theorem BoundedHeightApproximants.weaken {R' ε} (h : BoundedHeightApproximants T ξ R ε 𝓕) (l : R ≤ R') : BoundedHeightApproximants T ξ R' ε 𝓕 :=
  let ⟨y, c, ⟨Y, d, b⟩, f⟩ := h; ⟨y, c, ⟨Y, d, fun t => ⟨(b t).1, (b t).2.trans l⟩⟩, f⟩

structure Twistable (ξ R ε : ℝ) (𝓕 : Z → ℕ → L.SubspaceFlag) : Prop where
  const (z : Z) (q : ℕ) : (𝓕 z q).In (P.Const ·)
  normal (z : Z) : |Z.pos z| ≤ 1 → ∀ q ∈ window ξ, IsNormal (𝓕 z q) ∧ 1 / 2 ≤ ‖𝓕 z q‖
  boundedHeightApproximants₂ (u) : Z.pos u = 0 → BoundedHeightApproximants T ξ R ε fun z => 𝓕 (z * u)

theorem real_mem (t) : Z.real t ∈ T.H := by_contra fun n => by simpa using (T.zero n).symm.trans (T.real t) |>.symm

theorem exists_side (p : Prop) : ∃ u, Z.pos u = 0 ∧ ∀ z, z * u⁻¹ ∈ T.H ↔ (z ∈ T.H ↔ p) := by
  have m (x y : Z) : x * y ∈ T.H ↔ (x ∈ T.H ↔ y ∈ T.H) := Subgroup.mul_mem_iff_of_index_two T.index
  obtain ⟨g, h⟩ : ∃ g, g ∈ T.H ↔ p := by
    by_cases h : p
    · exact ⟨1, by simp [h]⟩
    · simpa [h, Subgroup.eq_top_iff'] using mt (Subgroup.index_eq_one (H := T.H.toSubgroup)).2 (by simp [T.index])
  exact ⟨(Z.real (-Z.pos g) * g)⁻¹, by simp [Z.pos_mul], fun z => by simp only [inv_inv, m, real_mem, true_iff, h]⟩

def side (p : Prop) : Z := (exists_side T p).choose

@[simp] theorem pos_side (p) : Z.pos (side T p) = 0 := (exists_side T p).choose_spec.1

@[simp] theorem mul_side_mem {p} : z * (side T p)⁻¹ ∈ T.H ↔ (z ∈ T.H ↔ p) := (exists_side T p).choose_spec.2 z

theorem stepwise_mem : Stepwise (· ∈ T.H) := Stepwise.mem ((congrArg volume T.H.isClopen.frontier_eq).trans measure_empty)

def half (ℓ : ℝ) : Z → ℝ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 0 ℓ ∩ T.H)

theorem half_ne : half T ℓ z ≠ 0 ↔ Z.pos z ∈ Ioo 0 ℓ ∧ z ∈ T.H := by simp [half, constIndicatorProfile, and_assoc]

theorem isOpen_between (a b : ℝ) : IsOpen (Z.pos ⁻¹' Ioo a b) := isOpen_Ioo.preimage (by fun_prop)

theorem half_eq (l : ℓ ≤ 1 / 2) : half T ℓ = (Z.pos ⁻¹' Ioo 0 ℓ).indicator T.B.ψ := by
  rw [half, constIndicatorProfile, ← indicator_indicator]
  refine indicator_congr fun z m => ?_
  by_cases h : z ∈ T.H
  · simp [h, Cost.targetProfileOn_eq_one h ⟨m.1.le, m.2.le.trans l⟩]
  · simp [h, Cost.targetProfileOn]

theorem bdl_K_half (w ℓ) : Bdl (P.K w (half T ℓ)) := P.isBundle_K w (P.energy_ne_top.1 (P.M.energy_clopen 0 ℓ one_pos T.H.isClopen))

theorem nearBdl_smooth {y : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW y) (h : NearBoundedHeightFlag R (γ ^ 2 / 200) (T.B.cells y)) (p : 0 < γ) (s)
    (l : ∀ z, T.B.ψ z ≠ 0 → ∀ t ∈ Icc s (s + γ), dist (smooth (1 / 2) (y z s)) (y z t) ≤ 23 * γ) :
    NearBoundedHeightSubbundle R (24 * γ) (cellwise (P.K T.B.w) T.B.ψ fun z => smooth (1 / 2) (y z s)) := by
  obtain ⟨Y, d, b⟩ := h
  obtain ⟨t, m, -, e⟩ := exists_small (Q := fun _ => True) (c := γ) (integrates_dist _ Y) p.le (d.trans_lt (by nlinarith [mul_pos p p])) (by simp) s
  have f := T.B.fibred
  refine ⟨_, (b t).1, (b t).2, (dist_triangle _ (T.B.cells y t).1 _).trans ((add_le_add (b := 23 * γ) (d := 1 * γ) ?_ ?_).trans_eq (by ring))⟩
  · refine le_of_mul_le_mul_left ?_ f.pos
    rw [f.val_cellFlag c, f.dist_cellwise (c.1.comp fun y => smooth (1 / 2) (y s)) (fun z => on_smoothing (c.2 z s) ..) (c.1.comp (· t)) (c.2 · t)]
    refine (integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (f.profile.nonneg z) dist_nonneg)
      (f.profile.profile.integrable.mul_const (23 * γ)) (.of_forall fun z => ?_)).trans ?_
    · by_cases n : T.B.ψ z = 0
      · simp only [n, zero_mul, le_rfl]
      · exact mul_le_mul_of_nonneg_left (l z n t m) (f.profile.nonneg z)
    · rw [integral_mul_const]; gcongr; exact T.B.lt.le
  · rw [← Jets.corank_mul_dist]; gcongr; simp [cork]

theorem exists_half (l : ℓ ≤ 1 / 2) (p : 0 < γ) (r : 0 ≤ R) (w : Wide ξ S) (h : Twistable T ξ R (γ ^ 2 / 200) 𝓕) {u} (o : Z.pos u = 0) (b : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ A : Z → L.SubspaceFlag, Stepwise A ∧ (∀ z, Tidy P b (1 / 2) (1400 * γ) (A z)) ∧ (∀ z, half T ℓ z = 0 → A z = 0) ∧
      (∀ z, half T ℓ z ≠ 0 → Fitted P S b (1400 * γ) 1 (A z) fun q => bar b (ρ • 𝓕 (z * u) q)) ∧
      ∀ t, NearBoundedHeightSubbundle (R + ht (P.K T.B.w (half T ℓ))) (24 * γ) (cellwise (P.K T.B.w) (half T ℓ) (A · t)) := by
  obtain ⟨y, c, cheap, fit⟩ := h.boundedHeightApproximants₂ u o
  have sub {z} (n : half T ℓ z ≠ 0) : T.B.ψ z ≠ 0 := by rw [half_eq T l] at n; exact (indicator_apply_ne_zero.1 n).2
  replace fit (z) (n : T.B.ψ z ≠ 0) : Fits P S 1 (γ ^ 2) (y z) fun ω => 𝓕 (z * u) ω.1 :=
    ((fit z n).restrict w.1 w.nonempty).mono ((div_le_iff₀ (weight_pos w.nonempty)).2 (by nlinarith [w.2, w.3, sq_nonneg γ]))
  have normal (z) (n : T.B.ψ z ≠ 0) (q) (m : q ∈ S) := h.normal (z * u)
    (by have := (Cost.targetProfileOn_ne_zero.1 n).2; rw [Z.pos_mul, o]; grind) q (w.1 m)
  have f := T.B.fibred.restrict (isOpen_between (Z := Z) 0 ℓ)
  rw [← half_eq T l] at f
  have k : NearBoundedHeightSubbundle _ 0 _ := .of_isBundle_of_height_le (bdl_K_half T T.B.w ℓ) le_rfl le_rfl
  let g (y : L.SubspaceFlag) := (bar b (ρ • y)).through (smooth (1 / 2))
  have e (y) : ∀ t, g y t = smooth (1 / 2) (bar b (ρ • y) t) := (bar_few ..).through_apply
    ((monotone_smooth one_half_pos).comp_antitone (Flag.antitone _)) (smooth_neutral one_half_pos (Class.bot _)) (smooth_neutral one_half_pos (Class.top _))
  have key (t) : (∀ z, P.IsSubspaceOfW (g (y z) t)) ∧ NearBoundedHeightSubbundle (R + ht (P.K T.B.w (half T ℓ))) (24 * γ) (cellwise (P.K T.B.w) (half T ℓ) fun z => g (y z) t) ∧
      ∀ z, T.B.ψ z ≠ 0 → P.Sloped (1 / 2) (g (y z) t) ∧ ht (g (y z) t) ≤ 1400 * γ ∧
        Agrees P S (1400 * γ) 1 (g (y z) t) fun q => bar b (ρ • 𝓕 (z * u) q) t := by
    rcases bar_smul_step (L.Sub Unit) b hρ t with ⟨X, m, x⟩ | ⟨s, x⟩
    · have c : P.ConstW X := by rcases m with rfl | rfl; exacts [⟨Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _⟩]
      have n := P.neutral_of_const c.1
      simp only [e, x, smooth_neutral one_half_pos n, f.cellwise_const]
      exact ⟨fun _ => c.2, ((NearBoundedHeightSubbundle.of_isBundle_of_height_le n.1 (n.2.trans_le r) le_rfl).sup k).mono le_rfl (by linarith),
        fun _ _ => ⟨sloped_const c one_half_pos, n.2.trans_le (by positivity), .self w.nonempty (by positivity) c.1⟩⟩
    simp only [e, x]
    have i (z) : P.IsSubspaceOfW (smooth (1 / 2) (y z s)) := on_smoothing (c.2 z s) ..
    have a (z n) := (fit z n).smooth_step p (normal z n) w.le_one s
    refine ⟨i, ?_, fun z n => ⟨sloped_smooth one_half_pos ((fit z n).rat s) (c.2 z s), (a z n).1.trans (by linarith),
      (fit z n).agrees p (normal z n) w.le_one w.2 (h.const _) s⟩⟩
    have := T.B.fibred.cellwise_restrict (c.1.comp fun y => smooth (1 / 2) (y s)) i (isOpen_between 0 ℓ)
    rw [← half_eq T l] at this
    rw [this, ← add_zero (24 * γ)]
    exact (nearBdl_smooth T c cheap p s fun z n t m => (dist_triangle_right _ _ (y z s)).trans
      (by linarith [(a z n).2, (fit z n).dist_steps p (normal z n) m])).sup k
  classical
  let A z := if half T ℓ z ≠ 0 then g (y z) else 0
  have step : Stepwise A := .ite (by simpa only [half_ne] using (Stepwise.pos_mem 0 ℓ).map₂ (stepwise_mem T) And) (c.1.comp g) (.const 0)
  have tidy (z) : Tidy P b (1 / 2) (1400 * γ) (A z) := by
    unfold A; split
    · exact ⟨(rounded_bar b (ρ • y z)).of_steps (finite_barFun b).isClosed fun s t k => by rw [e, e, k],
        fun t => ((key t).2.2 z (sub ‹_›)).1, fun t => ((key t).2.2 z (sub ‹_›)).2.1⟩
    · exact .zero one_half_pos (by positivity)
  have eq {z} (n : half T ℓ z ≠ 0) : A z = g (y z) := by simp [A, n]
  refine ⟨A, step, tidy, fun z n => by simp [A, n], fun z n => ⟨(tidy z).hasFiniteBoundedLaw_rounded, fun _ => bar_few .., (tidy z).inW,
    fun t => eq n ▸ ((key t).2.2 z (sub n)).2.2⟩, fun t => ?_⟩
  rw [f.cellwise_congr (step.comp (· t)) (fun z => (tidy z).inW t) (c.1.comp (g · t)) (key t).1 (.of_forall fun z n => by rw [eq n])]
  exact (key t).2.1

theorem exists_unit (l : ℓ ∈ Ioc 0 (1 / 2)) (b : ℕ) {ε : ℝ} (e : 0 < ε) : ∃ ε' > 0, ∀ R ≥ 1, ∃ R' ≥ 1, ∀ ξ S (𝓕 : Z → ℕ → L.SubspaceFlag), Wide ξ S → Twistable T ξ R ε' 𝓕 →
    ∀ ρ ≥ (0 : ℝ), ∃ A : Z → L.SubspaceFlag, Stepwise A ∧ (∀ z, Tidy P b (1 / 2) ε (A z)) ∧ (∀ z, Z.pos z ∉ Ioo 0 ℓ → A z = 0) ∧
      (∀ z, Z.pos z ∈ Ioo 0 ℓ → Fitted P S b ε (side T (z ∈ T.H)) (A z) fun q => bar b (ρ • 𝓕 z q)) ∧
      NearBoundedHeightFlag R' ε (P.onStrip T.B.w 1 0 ℓ A) := by
  let K := P.K T.B.w (strip 1 0 ℓ)
  obtain ⟨γ, p, small, small'⟩ : ∃ γ > 0, 1400 * γ < ε ∧ 2 * b * (2 * (2 * (2 * (24 * γ))) / cork K) < ε :=
    ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))).exists_gt
  have k : Bdl K := P.isBundle_K _ (P.energy_ne_top.1 (P.M.energy_band _ _ one_pos))
  have := ht_nonneg k
  have := ht_nonneg (bdl_K_half T T.B.w ℓ)
  refine ⟨γ ^ 2 / 200, by positivity, fun R r => ⟨2 * (2 * (2 * (R + ht (P.K T.B.w (half T ℓ))))) + ht K, by linarith, fun ξ S 𝓕 w h ρ hρ => ?_⟩⟩
  choose A step tidy zero fit cheap using fun i => exists_half T l.2 p (by linarith) w h (pos_side T i) b hρ
  let B i z := trFlag P (side T i) (A i (z * (side T i)⁻¹))
  have s (i) : Stepwise (B i) := ((step i).mul_right _).comp _
  have t (i z) : Tidy P b (1 / 2) ε (B i z) := ((tidy i _).tr _).mono (by simp [Flow.exp]) (by simp [Flow.exp, small.le])
  have c : CellIn P.IsSubspaceOfW fun z => B (z ∈ T.H) z := ⟨(stepwise_mem T).bind s, fun z => (t _ z).inW⟩
  refine ⟨_, c.1, fun z => t _ z, fun z n => ?_, fun z m => ?_, ?_⟩
  · simp only [B]; rw [zero _ _ (by_contra fun e => n (by simpa [Z.pos_mul] using ((half_ne T).1 e).1)), trFlag_zero]
  · simpa using ((fit (z ∈ T.H) (z * (side T (z ∈ T.H))⁻¹) ((half_ne T).2 (by simpa [Z.pos_mul] using m))).tr (side T (z ∈ T.H))).mono small.le
  have four : (4 : ℝ) ≤ T.B.w := mod_cast T.le_w
  have f := P.fibred (w := T.B.w) (Cells.isOpenProfile_strip zero_le_one 0 (0 + ℓ)) (by rw [Cells.mass_strip (by linarith [l.1])]; linarith [l.2])
  refine (nearBoundedHeightFlag_of_steps (R := 2 * (2 * (R + ht (P.K T.B.w (half T ℓ))))) (ε := 2 * (2 * (24 * γ)))
    (few_of_lawSupportedIn_range_barFun (f.cellFlag_lawSupportedIn c fun z => (t _ z).rounded)) k (by linarith) (by positivity) fun x => ?_).imp fun _ h => ⟨h.1.trans small'.le, h.2⟩
  have o (i : Prop) : IsOpen {z | z * (side T i)⁻¹ ∈ T.H} := T.H.isOpen.preimage (by fun_prop)
  rw [f.val_cellFlag c, f.cellwise_eq_inf (c.1.comp (· x)) (c.2 · x) (s := .univ)
    ⟨o, fun i _ j _ n => disjoint_left.2 fun z a b => n (propext (((mul_side_mem T).1 a).symm.trans ((mul_side_mem T).1 b))),
      .of_forall fun z _ => ⟨z ∈ T.H, by simp [-Fintype.univ_Prop]⟩⟩]
  refine (NearBoundedHeightSubbundle.finsetInf (R := 2 * (R + ht (P.K T.B.w (half T ℓ)))) (ε := 2 * (24 * γ)) fun i _ => ?_).mono (by simp) (by simp)
  have g := T.B.fibred.restrict (isOpen_between (Z := Z) 0 ℓ)
  have m : mass (half T ℓ) < T.B.w := half_eq T l.2 ▸ (integral_mono g.profile.profile.integrable T.B.profile.profile.integrable
    (indicator_le_self' fun z _ => T.B.profile.nonneg z)).trans_lt T.B.lt
  obtain ⟨a, e⟩ := Cost.tr_cellwise P (half_eq T l.2 ▸ g.profile) m (side T i) ((step i).comp (· x)) (fun z => (tidy i z).rat x)
    (fun z => (tidy i z).inW x) (fun z => (t i z).inW x) fun z => by simp [B, trFlag_apply (tidy i z).hasFiniteBoundedLaw_rounded (tidy i z).rat]
  rw [(f.restrict (o i)).cellwise_congr (c.1.comp (· x)) (c.2 · x) ((s i).comp (· x)) (fun z => (t i z).inW x)
    (.of_forall fun z n => by rw [(mul_side_mem T).1 (indicator_apply_ne_zero.1 n).1])]
  convert e ▸ nearBdl_tr (cheap i x) a (by linarith) (by positivity) (pos_side T i) using 2
  classical
  ext z; simp [Flow.shift, half, constIndicatorProfile, indicator_apply, Z.pos_mul, ← ite_and, and_comm]

end FiniteCoverTheory.Generic
