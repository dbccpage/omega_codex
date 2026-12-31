import Gln.GaussianModel.FiniteCovers.Rigidity.BlindCoherenceContinuity
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Carries

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function
open Entropy (Leads)

variable {L : Lin} [World L] {ℓ N n k : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Leads R) {y y' : L.SubspaceFlag} {g : State ℓ → UnitAddCircle}
  (U : Register ℕ (Fin ℓ) (ZMod (ℓ ^ N))) {Ω : Finset SlidingFunctions.Digit}

theorem snap_toAddCircle_eq (u : ZMod (ℓ ^ N)) : snap ℓ (N + n) u.toAddCircle = u.toAddCircle := by
  have e : u.toAddCircle = ((ℓ ^ n * u.val : ℕ) : ZMod (ℓ ^ (N + n))).toAddCircle := by
    rw [ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]; congr 1; have := base_pos (ℓ := ℓ)
    simp only [Nat.cast_pow, Nat.cast_mul, pow_add]; field_simp
  rw [e, snap, lead_toAddCircle]

theorem dist_add_snap_add_le (p g : UnitAddCircle) {a b : UnitAddCircle} (l : dist a b ≤ ((ℓ : ℝ) ^ N)⁻¹) :
    dist (p + (g + a)) (p + (snap ℓ (N + n) g + b)) ≤ (ℓ : ℝ) ^ 1 / ℓ ^ N := by
  have two := two_le_base (ℓ := ℓ)
  have h := (dist_snap_le_inv_pow (ℓ := ℓ) (N + n) g).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (N.le_add_right n)))
  have k := _root_.dist_add_add_le g a (snap ℓ (N + n) g) b
  rw [dist_comm] at h; rw [dist_add_left]; refine (k.trans (add_le_add h l)).trans ?_
  rw [← two_mul, pow_one, div_eq_mul_inv]; gcongr

variable (N n k) in
def hidden (g : State ℓ → UnitAddCircle) (x : State ℓ) : ZMod (ℓ ^ N) := lead _ (phase (N + n) k x + snap ℓ (N + n) (g x))

variable (R n k) in
def coarse (g : State ℓ → UnitAddCircle) : L.SubspaceFlag := R.flag fun x => U.read (x ∘ .inr) + hidden N n k g x

theorem coarse_eq_lead : coarse n k R U g =
    R.flag fun x => lead (ℓ ^ N) (phase (N + n) k x + (snap ℓ (N + n) (g x) + (U.read (x ∘ .inr)).toAddCircle)) := by
  simp only [coarse, hidden, ← add_assoc, lead_add_toAddCircle, add_comm (U.read _)]

theorem dependsOn_hidden (d : DependsOn g Ω) (o : (dial ℓ (N + n) k).digits ⊆ Ω) : DependsOn (hidden N n k g) Ω := fun _ _ e => by
  simp only [hidden, d e, dependsOn_phase _ _ fun i m => e i (o m)]

omit [Fact ℓ.Prime] in
theorem disjoint_lift (r : ∀ j, .inr j ∉ Ω) : Disjoint U.lift.digits Ω := by simp [Finset.disjoint_left, r]

section
variable (d : DependsOn (hidden N n k g) Ω) (r : ∀ j, .inr j ∉ Ω)
include d r

theorem off_hidden : U.lift.Off (hidden N n k g) := ⟨Ω, Finset.disjoint_right.1 (disjoint_lift U r), d⟩

theorem coarse_eq_gate_smul : coarse n k R U g = R.gate (U.lift.move (hidden N n k g)) • R.q (ones U.lift.digits) := by
  rw [← R.flag_of_digits U.lift.read_eq, R.digits_lemma1 U.lift.reads]; simp only [Boxes.Register.read_move (off_hidden U d r)]; rfl

theorem coarse_add : coarse n k R U g + R.q (ones Ω) = R.q (ones U.lift.digits + ones Ω) := by
  have o : U.lift.Off (Ω.restrict : State ℓ → _) := ⟨Ω, Finset.disjoint_right.1 (disjoint_lift U r), Ω.dependsOn_restrict⟩
  have e := R.digits_lemma1 (reads_restrict Ω) (U.lift.move (hidden N n k g))
  simp only [o.move, R.flag_digits] at e
  rw [coarse_eq_gate_smul U d r, ← e, ← aut_add, ← R.q_add, ← ones_union (disjoint_lift U r)]
  exact R.gate_smul_q_of_const_on (T := ↑(U.lift.digits ∪ Ω)) (Boxes.Register.move_on (d.mono (by simp)) (by simp)) fun _ a _ b => by
    rw [ones_of_mem a, ones_of_mem b]

end

variable [NeZero N]

theorem d2_coarse {δ : Controls ℓ → UnitAddCircle} (p : Plain g) (f : Finitary δ) (l : ∀ u, dist (δ u) (U.read u).toAddCircle ≤ ((ℓ : ℝ) ^ N)⁻¹) :
    d2 (mark c N n k fun x => g x + δ (x ∘ .inr)) ((√N)⁻¹ • coarse n k R U g) ≤ (c.C + 4) / √N := by
  have v := (p.add (plain_controls f)).isVariable (N := N) (n := n) (μ := k)
  have o {a : ℝ} {f : State ℓ → ℝ} (h : ∀ x, f x ≤ a) : unif.real {x | a < f x} ≤ 0 := by simp [(h _).not_gt]
  rw [coarse_eq_lead]
  have w := R.d2_lead_le (a := 1) (ε := 0) v (((p.map (snap ℓ (N + n))).add ((plain_controls U.finitary).map ZMod.toAddCircle)).isVariable (n := n) (μ := k))
    (o fun x => dist_add_snap_add_le (phase (N + n) k x) (g x) (l (x ∘ .inr)))
  refine c.toLead.d2_le_of_lead v (w.trans ?_)
  linarith only [(Real.sqrt_le_left zero_le_two (x := (1 : ℕ) + 3 + 0 * N)).2 (by norm_num)]

variable [Sheaves L] [Places L]

theorem Ignores.response_smul_coarse_eq_zero (h : Ignores N n k R y) (p : Plain g) {t : ℝ} (l : 0 ≤ t) (v a) : response v a (t • coarse n k R U g) y = 0 := by
  let F (f : State ℓ → UnitAddCircle) := response v a (t • R.flag fun x => lead (ℓ ^ N) (phase (N + n) k x + f x)) y
  have s {f g} (a : Plain f) (b : Plain g) : (F fun x => snap ℓ (N + n) (g x) + f x) = F f := by
    refine .trans ?_ (rampPairing_aut _ _ (R.gate (Rigid.turn N n k g)) ..)
    simp only [F, h.turn b, aut_smul, R.digits_lemma1 a.isVariable.reads_lead, phase_turn b, a.turn, ite_true, add_assoc]
  have u := (plain_controls U.finitary).map ZMod.toAddCircle
  have e := s (.const 0) u
  simp only [snap_toAddCircle_eq, add_zero] at e
  rw [coarse_eq_lead]; refine (s u p).trans (e.trans ?_)
  have r := ((Plain.const (ℓ := ℓ) 0).isVariable (N := N) (n := n) (μ := k)).reads_lead
  refine (LiesOn.smul (R.on_flag r fun x y e => ?_) t).response_eq_zero_of_disjoint h.lies disjoint_compl_right ?_ v a
  · simp only [dependsOn_phase (N + n) k fun i m => e i (let ⟨j, _, _, e⟩ := mem_reg.1 m; ⟨j, e⟩)]
  · rw [mean_smul _ l, R.mean_flag r, mul_zero]

theorem Ignores.mark_response_le_coarse_add (h : Ignores N n k R y') (p : Plain g) {f} (q : Plain f) {t : ℝ} (l : 0 ≤ t) (y v a) : response v a (mark c N n k f) y ≤
    response v a (t • coarse n k R U g) y + (d2 (mark c N n k f) (t • coarse n k R U g) * d2 y y' + slack c n * ‖y'‖) := by
  have w := (response_four_point v a (mark c N n k f) (t • coarse n k R U g) y y').trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (d2_nonneg ..))
  linarith [le_of_abs_le w, le_of_abs_le (h.abs_response_mark_le c q v a), h.response_smul_coarse_eq_zero U p l v a]

end FiniteCoverTheory.Rigid
