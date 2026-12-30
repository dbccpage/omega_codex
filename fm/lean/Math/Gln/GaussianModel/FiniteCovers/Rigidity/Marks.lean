import Gln.GaussianModel.FiniteCovers.Rigidity.RandomReals
import Gln.GaussianModel.FiniteCovers.Entropy.Digits
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Marks
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Criteria

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {L : Lin} [World L] {ℓ N n n' m μ μ' d : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} {α : Type} {g g' h : State ℓ → UnitAddCircle}
  {S S' : Set SlidingFunctions.Digit} {y y' : L.SubspaceFlag} {ε : ℝ}

variable (R) in
def LiesOn (S : Set SlidingFunctions.Digit) (y : L.SubspaceFlag) : Prop := y.In (On (R.site '' S) ·)

section
omit [Fact ℓ.Prime]

theorem LiesOn.mono (h : LiesOn R S y) (l : S ⊆ S') : LiesOn R S' y := fun t => On.mono (h t) (Set.image_mono l)

theorem LiesOn.compl (h : LiesOn R S y) (l : Disjoint S S') : y.In (On (R.site '' S')ᶜ ·) := fun t =>
  On.mono (h t) (R.disjoint_sites l).subset_compl_right

theorem LiesOn.add (h : LiesOn R S y) (k : LiesOn R S y') : LiesOn R S (y + y') :=
  In.add h k (isLat_class _) (R.factors (disjoint_compl_right (a := S))).closed_left

theorem LiesOn.smul (h : LiesOn R S y) (t : ℝ) : LiesOn R S (t • y) := In.smul h (isLat_class _) t

theorem liesOn_ones (R : Digits L ℓ) (S : Finset SlidingFunctions.Digit) : LiesOn R S (R.q (ones S)) := by simpa [LiesOn] using R.on_q (ones S)

end

variable (ℓ) in
def snap (m : ℕ) (t : UnitAddCircle) : UnitAddCircle := (lead (ℓ ^ m) t).toAddCircle

theorem dist_snap_le_inv_pow (m t) : dist (snap ℓ m t) t ≤ ((ℓ : ℝ) ^ m)⁻¹ := by
  have a := BesselInequality.dist_centre (ℓ ^ m) t
  have b := norm_coe_le (2 * (ℓ ^ m : ℕ) : ℝ)⁻¹
  have c := dist_triangle_right (snap ℓ m t) t (snap ℓ m t + ↑(2 * (ℓ ^ m : ℕ) : ℝ)⁻¹)
  rw [abs_of_nonneg (by positivity)] at b; rw [dist_self_add_right] at c
  exact (c.trans (add_le_add b a)).trans_eq (by push_cast; ring)

variable (c : Leads R)

def mark (N n μ : ℕ) (g : State ℓ → UnitAddCircle) : L.SubspaceFlag := c.flag N fun x => phase (N + n) μ x + g x

def perturbationRadius (ε : ℝ) : ℝ := c.C * ε ^ (3⁻¹ : ℝ)

def slack (n : ℕ) : ℝ := perturbationRadius c ((ℓ : ℝ) ^ n)⁻¹

section
omit [Fact ℓ.Prime]

theorem wobble_nonneg (p : 0 ≤ ε) : 0 ≤ perturbationRadius c ε := mul_nonneg c.C_pos.le (by positivity)
theorem slack_nonneg (n) : 0 ≤ slack c n := wobble_nonneg c (by positivity)
@[simp] theorem perturbationRadius_zero : perturbationRadius c 0 = 0 := by simp [perturbationRadius]
@[fun_prop] theorem continuous_perturbationRadius : Continuous (perturbationRadius c) := continuous_const.mul (Real.continuous_rpow_const (by norm_num))
@[gcongr] theorem perturbationRadius_mono {ε' : ℝ} (p : 0 ≤ ε) (l : ε ≤ ε') : perturbationRadius c ε ≤ perturbationRadius c ε' := by have := c.C_pos; unfold perturbationRadius; gcongr

theorem tendsto_perturbationRadius {l : Filter α} {e : α → ℝ} (h : Tendsto e l (𝓝 0)) : Tendsto (fun a => perturbationRadius c (e a)) l (𝓝 0) :=
  ((continuous_perturbationRadius c).tendsto' 0 0 (by simp)).comp h

end

theorem tendsto_base_pow : Tendsto (fun n => (ℓ : ℝ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le two_le_base)
theorem slack_arbitrarily_small : Tendsto (slack c) atTop (𝓝 0) := tendsto_perturbationRadius c tendsto_base_pow.inv_tendsto_atTop

theorem neutral_mark (N n μ g) : (mark c N n μ g).In (Neutral ·) := c.neutral _ _
@[simp] theorem mean_mark (N n μ g) : (mark c N n μ g).mean = 0 := c.mean_eq ..
theorem norm_mark_le (N n μ g) : ‖mark c N n μ g‖ ≤ 1 := c.toLead.norm_le ..
theorem d2_mark_le_two (N n μ g g') : d2 (mark c N n μ g) (mark c N n μ g') ≤ 2 :=
  (d2_triangle _ 0 _).trans (by rw [d2_zero, d2_comm, d2_zero]; linarith [norm_mark_le c N n μ g, norm_mark_le c N n μ g'])
theorem momentLE_mark (N n μ g) : (mark c N n μ g).MomentLE gauss4 := by simpa [mark] using c.toLead.momentLE_smul N _ zero_le_one

theorem liesOn_mark (s : DependsOn g S) (p : ∀ e, digit 1 μ e ∈ S) : LiesOn R S (mark c N n μ g) := c.on N fun x y e => by
  refine congrArg₂ (· + ·) (dependsOn_phase _ _ fun i k => e i ?_) (s e)
  obtain ⟨_, _, _, rfl⟩ := mem_reg.1 k; exact p _

variable (N n μ) in
def turn (h : State ℓ → UnitAddCircle) : Gate SlidingFunctions.Digit (Fin ℓ) := (dial ℓ (N + n) μ).move fun x => lead _ (h x)

theorem Plain.turn {k : State ℓ → α} (p : Plain k) (x) : k (pull (turn N n μ h) x) = k x := (p.off ..).move ..

theorem phase_turn (p : Plain h) (x) :
    phase (N + n) μ' (pull (turn N n μ h) x) = phase (N + n) μ' x + if μ' = μ then snap ℓ (N + n) (h x) else 0 := phase_move (p.map _) ..

theorem gate_turn_smul_mark (a : Plain g) (p : Plain h) :
    R.gate (turn N n μ h) • mark c N n μ' g = mark c N n μ' fun x => g x + if μ' = μ then snap ℓ (N + n) (h x) else 0 := by
  simp only [mark, c.toLead.digits_lemma1, phase_turn p, a.turn]; congr 1; ext; abel

variable [NeZero N]

theorem Plain.variesOn {k : State ℓ → α} (a : Plain g) (b : Plain k) : VariesOn N k fun x => phase (N + n) μ x + g x := by
  refine ⟨NeZero.pos N, ?_, ((dial ℓ (N + n) μ).move fun _ => (ℓ ^ n : ℕ))⁻¹, fun x => ⟨(b.off ..).move .., ?_⟩⟩
  · obtain ⟨S, s⟩ := a.finitary
    exact ⟨(dial ℓ (N + n) μ).digits ∪ S, fun x y e =>
      congrArg₂ (· + ·) (dependsOn_phase _ _ fun i k => e i (by simp_all)) (s fun i k => e i (by simp_all))⟩
  · change phase _ _ (pull _ x) + g (pull _ x) = _
    rw [phase_move (.const _), (a.off ..).move, ite_eq_left rfl, ZMod.toAddCircle_natCast, add_right_comm]
    congr 2; have := base_pos (ℓ := ℓ); push_cast; rw [pow_add]; field_simp

theorem Plain.isVariable (a : Plain g) : IsVariable N fun x => phase (N + n) μ x + g x := a.variesOn (.const _)

theorem d2_mark_le (a : Plain g) (b : Plain g') (l : ∀ x, ℓ ^ N * dist (g x) (g' x) ≤ ε) : d2 (mark c N n μ g) (mark c N n μ g') ≤ perturbationRadius c ε :=
  c.d2_le a.isVariable b.isVariable fun x => by rw [dist_add_left, le_div_iff₀' (pow_pos base_pos _)]; exact l x

theorem d2_mark_slack (a : Plain g) (b : Plain g') (l : ∀ x, dist (g x) (g' x) ≤ ((ℓ : ℝ) ^ (N + n))⁻¹) :
    d2 (mark c N n μ g) (mark c N n μ g') ≤ slack c n :=
  c.d2_le a.isVariable b.isVariable fun x => by rw [dist_add_left]; exact (l x).trans_eq (by ring)

theorem d2_mark_level (a : Plain g) (l : n ≤ n') : d2 (mark c N n' μ g) (mark c N n μ g) ≤ slack c n :=
  c.d2_le a.isVariable a.isVariable fun x => by rw [dist_add_right]; exact (dist_phase (by omega) μ x).trans_eq (by ring)

theorem d2_turn (a : Plain g) (p : Plain h) : d2 (R.gate (turn N n μ h) • mark c N n μ g) (mark c N n μ fun x => g x + h x) ≤ slack c n := by
  simp only [gate_turn_smul_mark c a p, ite_true]
  exact d2_mark_slack c (a.add (p.map _)) (a.add p) fun x => by rw [dist_add_left]; exact dist_snap_le_inv_pow ..

theorem tendsto_mark {l : Filter α} {f : α → State ℓ → UnitAddCircle} {e : α → ℝ} (a : ∀ i, Plain (f i)) (b : Plain g) (t : Tendsto e l (𝓝 0))
    (k : ∀ i x, dist (f i x) (g x) ≤ e i) : Tendsto (fun i => Sq.mk (mark c N n μ (f i))) l (𝓝 (.mk (mark c N n μ g))) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun i => d2_mark_le c (a i) b fun x =>
    mul_le_mul_of_nonneg_left (k i x) (by positivity)) (tendsto_perturbationRadius c (by simpa using t.const_mul ((ℓ : ℝ) ^ N)))

omit [NeZero N] in
theorem reads_restrict (S : Finset SlidingFunctions.Digit) : Reads (S.restrict : State ℓ → _) S.card :=
  Boxes.Register.reads ⟨S, S.restrict, by simp [funext_iff, Set.EqOn], fun v => ⟨fun i => if h : i ∈ S then v ⟨i, h⟩ else 0, by simp [funext_iff]⟩⟩

theorem pair_mark_nonneg {S : Finset SlidingFunctions.Digit} (a : Plain g) (s : ∀ l e, digit 1 l e ∉ S) : 0 ≤ pair (mark c N n μ g) (R.q (ones S)) := by
  simpa [mark] using c.pair_nonneg (reads_restrict S) (a.variesOn (N := N) (n := n) (μ := μ) ⟨S, s, S.dependsOn_restrict⟩)

theorem d2_carry {S : Finset SlidingFunctions.Digit} {t : ℝ} (a : Plain g) (s : ∀ l e, digit 1 l e ∉ S) (o : DependsOn g (↑S)ᶜ) (k : DependsOn h S)
    (l : (√N)⁻¹ ≤ t) : d2 (mark c N n μ (fun x => g x + h x) + t • R.q (ones S)) (mark c N n μ g + t • R.q (ones S)) ≤ slack c n := by
  have p : Plain h := ⟨S, s, k⟩
  have r : Plain (S.restrict : State ℓ → _) := ⟨S, s, S.dependsOn_restrict⟩
  obtain ⟨f, e⟩ := dependsOn_iff_exists_comp.1 k
  have v := c.carry (S := (↑S)ᶜ) (γ := (turn N n μ h)⁻¹) (fun v => snap ℓ (N + n) (f v)) (reads_restrict S) (a.isVariable (N := N) (n := n) (μ := μ))
    (fun x y e => congrArg₂ (· + ·) (dependsOn_phase _ _ fun i k => e i (by obtain ⟨_, _, _, rfl⟩ := mem_reg.1 k; exact s _ _)) (o e))
    (by simpa using S.dependsOn_restrict) (fun x => ⟨r.turn x, by
      change phase _ _ (pull _ x) + g (pull _ x) = _
      rw [phase_turn p, a.turn, ite_eq_left rfl, add_right_comm, e]; rfl⟩) l
  rw [map_inv, inv_smul_eq_iff, aut_add, aut_smul, R.digits_lemma1 (reads_restrict S)] at v
  simp only [r.turn, R.flag_digits] at v
  rw [d2_comm, mark, v]; exact (d2_add_le ..).trans (d2_turn c a p)

theorem d2_push {v : State ℓ → Fin d → ℤ} {B : ℕ} (r : Fin d → ℝ) (o : (box ℓ d n).Off v) (s : ∀ x l, |v x l| ≤ B) (a : Plain g)
    (f : (box ℓ d n).Off g) (b : Plain g') (k : d * (2 * B / (ℓ : ℝ) ^ (2 * n)) ≤ ε)
    (l : ∀ x, ℓ ^ N * dist (↑(r ⬝ᵥ (vec d n x + fun l => v x l / (ℓ : ℝ) ^ n)) + g x) (g' x) ≤ ε) :
    d2 (R.gate (push d n v) • mark c N m μ fun x => ↑(r ⬝ᵥ vec d n x) + g x) (mark c N m μ g') ≤ perturbationRadius c ε := by
  obtain ⟨E, e, w⟩ := exists_border ℓ d n B
  rw [mark, c.toLead.digits_lemma1]
  refine c.d2_le_rare ((((plain_part d _ _).map fun v => ((r ⬝ᵥ v : ℝ) : UnitAddCircle)).add a).isVariable.comp _) b.isVariable
    ((measureReal_mono fun x h => by_contra fun m => ?_).trans (e.trans k))
  simp only [Set.mem_ofPred, phase_push, dist_add_left, w v o x m (s x), f.move] at h
  exact (l x).not_gt ((div_lt_iff₀' (pow_pos base_pos _)).1 h)

abbrev nudge (d n : ℕ) (e : State ℓ → Fin d → ℝ) : Gate SlidingFunctions.Digit (Fin ℓ) := push d n fun x l => round ((ℓ : ℝ) ^ n * e x l)

omit [NeZero N] in
theorem abs_dot_le (r v : Fin d → ℝ) : |r ⬝ᵥ v| ≤ d * ‖r‖ * ‖v‖ :=
  (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (norm_le_pi_norm r l) (norm_le_pi_norm v l)).trans_eq (by simp [mul_assoc])

theorem d2_nudge {e : State ℓ → Fin d → ℝ} {V : ℝ} (r : Fin d → ℝ) (o : (box ℓ d n).Off e) (one : 1 ≤ V) (s : ∀ x, ‖e x‖ ≤ V) (a : Plain g)
    (f : (box ℓ d n).Off g) (b : Plain g') (k : 6 * d * V / ℓ ^ n ≤ ε)
    (l : ∀ x, ℓ ^ N * (d * ‖r‖ / ℓ ^ n + dist (↑(r ⬝ᵥ (vec d n x + e x)) + g x) (g' x)) ≤ ε) :
    d2 (R.gate (nudge d n e) • mark c N m μ fun x => ↑(r ⬝ᵥ vec d n x) + g x) (mark c N m μ g') ≤ perturbationRadius c ε := by
  have p : (1 : ℝ) ≤ ℓ ^ n := one_le_pow₀ (one_le_two.trans two_le_base)
  refine d2_push c (B := ⌈ℓ ^ n * V + 1⌉₊) r (o.comp fun e l => _root_.round ((ℓ : ℝ) ^ n * e l)) (fun x i => ?_) a f b (le_trans ?_ k) fun x => le_trans ?_ (l x)
  · have u := abs_le.1 (abs_sub_round (ℓ ^ n * e x i)); have w := abs_le.1 ((norm_le_pi_norm _ i).trans (s x))
    have : |(round (ℓ ^ n * e x i) : ℝ)| ≤ ℓ ^ n * V + 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    exact_mod_cast this.trans (Nat.le_ceil _)
  · calc _ ≤ d * (2 * (3 * (ℓ ^ n * V)) / (ℓ : ℝ) ^ (2 * n)) := by gcongr; nlinarith [Nat.ceil_lt_add_one (a := ℓ ^ n * V + 1) (by positivity)]
      _ = _ := by rw [pow_mul']; field_simp; ring
  · have t {a b c : UnitAddCircle} {s} (h : dist a b ≤ s) : dist a c ≤ s + dist b c := by linarith [dist_triangle a b c]
    refine mul_le_mul_of_nonneg_left (t ?_) (by positivity)
    rw [dist_add_right]; refine (dist_coe_le ..).trans ?_
    rw [← dotProduct_sub, add_sub_add_left_eq_sub, div_eq_mul_inv]; refine (abs_dot_le ..).trans ?_
    gcongr; refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, div_sub' (by positivity), norm_div, Real.norm_of_nonneg (zero_le_one.trans p), ← one_div, norm_sub_rev]
    gcongr; exact (abs_sub_round _).trans (by norm_num)

end FiniteCoverTheory.Rigid
