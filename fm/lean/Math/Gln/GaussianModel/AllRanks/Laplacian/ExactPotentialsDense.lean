import Gln.GaussianModel.AllRanks.Laplacian.DirichletEnergyPositive

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise Space CappedLatticeSystems Stage UniformSpace

theorem exists_near_form {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    {S : Set E} (c : Convex ℝ S) {M ε : ℝ} (bd : ∀ s ∈ S, B s s ≤ M) (l : E →ₗ[ℝ] ℝ) (h : ∀ x r, (∀ s ∈ S, B s x ≤ r) → l x ≤ r) (p : 0 < ε) :
    ∃ s ∈ S, ∀ t ∈ S, |l t - B t s| ≤ ε := by
  let core : PreInnerProductSpace.Core ℝ E := ⟨⟨fun x y => B x y⟩, fun x y => symm y x, pos, by simp, by simp⟩
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let := InnerProductSpace.ofCore core
  have e (x y : E) : B x y = inner ℝ (x : Completion E) y := (Completion.inner_coe x y).symm
  have n (s) (m : s ∈ S) : ‖s‖ ≤ √M := Real.sqrt_le_sqrt (bd s m)
  have k (x) : l x ≤ √M * ‖x‖ := h x _ fun s m => (real_inner_le_norm s x).trans (by gcongr; exact n s m)
  obtain ⟨ξ, r⟩ : ∃ ξ : Completion E, ∀ x : E, l x = inner ℝ ↑x ξ :=
    ⟨(InnerProductSpace.toDual ℝ _).symm ((l.mkContinuous √M fun x => abs_le'.2 ⟨k x, by simpa using k (-x)⟩).extend Completion.toComplL), fun x => by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact (ContinuousLinearMap.extend_eq (e := Completion.toComplL) (l.mkContinuous √M _) Completion.denseRange_coe (Completion.isUniformInducing_coe E) x).symm⟩
  have : ξ ∈ closure ((↑) '' S) := by
    by_contra m
    obtain ⟨f, u, a, b⟩ := geometric_hahn_banach_closed_point (c.is_linear_image ⟨Completion.coe_add, Completion.coe_smul⟩).closure isClosed_closure m
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ _).surjective f
    have (z : Completion E) : inner ℝ z ξ ≤ u + ‖z - y‖ * √M := Completion.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun x =>
      r x ▸ h x _ fun s m => by
        have := (real_inner_le_norm (↑x - y) (s : Completion E)).trans (mul_le_mul_of_nonneg_left ((Completion.norm_coe s).trans_le (n s m)) (norm_nonneg _))
        rw [inner_sub_left, ← e, symm] at this
        linarith [show inner ℝ y ↑s < u from a _ (subset_closure ⟨s, m, rfl⟩)]
    exact b.not_ge (by simpa using this y)
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p √M
  obtain ⟨_, ⟨s, m, rfl⟩, d⟩ := Metric.mem_closure_iff.1 this δ q
  refine ⟨s, m, fun t i => ?_⟩
  grw [r, e, ← inner_sub_right, abs_real_inner_le_norm, Completion.norm_coe, n t i, ← dist_eq_norm, d, small]

theorem Stage.exact_le {Ω : Stage} {p h : C(Ω.X, ℝ)} {d e μ U} (A : Ω.W.Bound d p μ) (odd : ∀ g, μ (-g) = -μ g) (B : Ω.W.Bound e h U) : μ h ≤ U p := by
  refine le_of_forall_pos_le_add fun ε q => ?_
  obtain ⟨c, c0, l⟩ := exists_pos_mul_lt q (U h + U (-h))
  have := A.neg.path B c0.le
  simp only [odd, neg_neg] at this
  exact le_of_mul_le_mul_left (by nlinarith [mul_lt_mul_of_pos_left l c0]) c0

namespace Setting
variable {Ω : Setting} {p h : C(Ω.X, ℝ)} {P Q : Ω.Op} {c c' d ε δ : ℝ} {F : Finset C(Ω.X, ℝ)}

def mass : Ω.Op →ₗ[ℝ] C(Ω.X, ℝ) →L[ℝ] ℝ := ⟨⟨fun P => ContinuousMap.evalCLM ℝ Ω.zero ∘L P.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem mass_apply : mass P h = (P • h) Ω.zero := rfl

theorem charge_le {U} (c : IsExactPotential P p) (B : Ω.W.Bound d h U) : (P • h) Ω.zero ≤ U p :=
  (charge_bound c).elim fun _ A => exact_le A (by simp) B

theorem exists_near_square (c : IsExactPotential P p) (m : P ∈ Ω.means) (self : star P = P) (D : Ω.W.Deg h d) (d0 : 0 < d) (q : 0 < ε) :
    ∃ Q f, IsExactPotential (Q * (P * P)) f ∧ (∀ g : C(Ω.X, ℝ), ‖Q • g‖ ≤ 2 * d * ‖g‖) ∧ ‖P • P • h - f‖ ≤ ε := by
  let B : Ω.means →ₗ[ℝ] Ω.means →ₗ[ℝ] ℝ := .mk₂ ℝ (fun Q R => (star Q.1 • P • R.1 • p) Ω.zero) (by simp [add_smul]) (by simp)
    (by simp [add_smul]) (by simp [smul_comm _ (_ : ℝ)])
  have e (Q R) : B Q R = (star Q.1 • P • R.1 • p) Ω.zero := rfl
  have le (Q R) : B Q R ≤ B R Q := (charge_bound (c.mul R.2)).elim fun _ b => by simpa only [e, mul_smul] using charge_le (c.mul Q.2) b
  let S : Set Ω.means := {Q | ∀ g : C(Ω.X, ℝ), Q.1 • g ∈ Metric.closedBall 0 ‖g‖ ∧ star Q.1 • g ∈ Metric.closedBall 0 ‖g‖}
  have T (a) : ⟨Ω.T a, T_mem a⟩ ∈ S := fun g => by simp [(mean_T (mem_univ _)).norm_le]
  let L : Ω.means →ₗ[ℝ] ℝ := ⟨⟨fun Q => (star Q.1 • P • P • h) Ω.zero, by simp [add_smul]⟩, by simp⟩
  obtain ⟨s, i, near⟩ := exists_near_form B (fun Q R => (le ..).antisymm (le ..)) (fun Q => by
      have := charge_nonneg (c.mul Q.2) (-‖Q.1 • p‖)
      rw [sup_eq_left.2 (ContinuousMap.le_def.2 fun x => sub_nonneg.2 (ContinuousMap.neg_norm_le_apply _ x)), sub_eq_add_neg, smul_add] at this
      simpa [e, mul_smul] using this.trans (add_le_add le_rfl (charge_le (c.mul Q.2) (deg_const _).neg)))
    (S := S) (fun Q a R b s t u v o g => by
      simpa [add_smul] using And.intro (convex_closedBall _ _ (a g).1 (b g).1 u v o) (convex_closedBall _ _ (a g).2 (b g).2 u v o))
    (M := ‖P • p‖) (fun s i => by
      rw [e, smul_comm P]; exact (ContinuousMap.apply_le_norm ..).trans ((mem_closedBall_zero_iff.1 (i _).2).trans (mem_closedBall_zero_iff.1 (i _).1)))
    ((2 * d)⁻¹ • L) (fun Q r l => by
      refine (inv_mul_le_iff₀ (by positivity)).2 (le_trans (by simp [L, self, mul_smul, smul_comm P (star Q.1)])
        ((charge_le ((c.mul Q.2).mul m) D).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))))
      refine ContinuousMap.norm_le_of_abs fun x => le_of_forall_pt (f := fun x => |(P • Q.1 • p) x|) (fun a => abs_le'.2 ⟨?_, ?_⟩) x
      · simpa [e] using l _ (T (-a))
      simpa [e] using l (-⟨_, T_mem (-a)⟩) fun g => by simpa using T (-a) g)
    (show 0 < (2 * d)⁻¹ * ε by positivity)
  refine ⟨(2 * d) • star s.1, _, by simpa [self] using (c.mul m).mul (Ω.means.smul_mem s.2 (2 * d)), fun g => ?_, ContinuousMap.norm_le_of_abs fun x =>
    le_of_forall_pt (f := fun x => |(P • P • h - (2 * d) • s.1 • P • p) x|) (fun a => ?_) x⟩
  · rw [smul_assoc, norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr; exact mem_closedBall_zero_iff.1 (i g).2
  have := mul_le_mul_of_nonneg_left (near _ (T (-a))) (abs_nonneg (2 * d))
  rw [← abs_mul, abs_of_pos (a := 2 * d) (by positivity), LinearMap.smul_apply, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ (by positivity),
    mul_inv_cancel_left₀ (by positivity)] at this
  simpa [L, e, smul_comm P s.1] using this

def Fixes (F : Finset C(Ω.X, ℝ)) (c ε : ℝ) (P : Ω.Op) : Prop :=
  (∀ g : C(Ω.X, ℝ), ‖P • g‖ ≤ c * ‖g‖) ∧ ∀ h ∈ F, ‖P • h - h‖ ≤ ε ∧ ‖P • Ω.pull (Ω.scale (-1)) h - Ω.pull (Ω.scale (-1)) h‖ ≤ ε

theorem Fixes.mul (a : Fixes F c ε P) (b : Fixes F c' δ Q) (n : 0 ≤ c := by norm_num) : Fixes F (c * c') (c * δ + ε) (P * Q) := by
  have k {h : C(Ω.X, ℝ)} (u : ‖P • h - h‖ ≤ ε) (v : ‖Q • h - h‖ ≤ δ) : ‖(P * Q) • h - h‖ ≤ c * δ + ε := by
    grw [norm_sub_le_norm_sub_add_norm_sub _ (P • h), mul_smul, ← smul_sub, a.1, u, v]
  exact ⟨fun g => by grw [mul_smul, a.1, b.1, mul_assoc], fun h i => ⟨k (a.2 h i).1 (b.2 h i).1, k (a.2 h i).2 (b.2 h i).2⟩⟩

theorem Fixes.reflect (a : Fixes F c ε P) (n : 0 ≤ c := by norm_num) : Fixes F c ε (star P) := by
  have k (g) : ‖Ω.pull (Ω.scale (-1)) g‖ ≤ ‖g‖ := ContinuousMap.norm_le_of_abs fun _ => g.abs_le_norm _
  exact ⟨fun g => by grw [star_smul_eq, k, a.1, k], fun h i =>
    ⟨by simpa [star_smul_eq] using (k _).trans (a.2 h i).2, by simpa [star_smul_eq] using (k _).trans (a.2 h i).1⟩⟩

theorem exists_far (z : ∀ h ∈ F, h Ω.inf = 0) (p : 0 < ε) :
    ∃ b S, Ω.Mean univ S ∧ (∀ h ∈ F, ‖S • h‖ ≤ ε) ∧ ∃ R ∈ Ω.means, 1 - S = R * (1 - Ω.T b) := by
  obtain ⟨n, n0, big⟩ := ((eventually_ne_atTop 0).and (F.eventually_all.2 fun h _ =>
    (tendsto_const_div_atTop_nhds_zero_nat ‖h‖).eventually_le_const (half_pos p))).exists
  obtain ⟨b, far⟩ := (F.eventually_all.2 fun h m => (Finset.range n).offDiag.eventually_all.2 fun i o =>
    (tendsto_smul_far (k := i.2 - i.1) (by simpa [sub_eq_zero] using (Finset.mem_offDiag.1 o).2.2.symm)).eventually
      (far_vadd (Z := {x | ε / 2 ≤ |h x|}) (isClosed_le (by fun_prop) (by fun_prop)) (by simpa [z h m])
        ((h.continuous.abs.tendsto Ω.inf).eventually_le_const (u := ε / 2) (by simpa [z h m])))).exists
  refine ⟨b, ∑ i ∈ .range n, (n : ℝ)⁻¹ • Ω.T (i • b), convex_mean.sum_mem (by simp) (by simp [n0]) fun i _ => mean_T trivial,
    fun h m => ContinuousMap.norm_le_of_abs fun x => ?_, ∑ i ∈ .range n, (n : ℝ)⁻¹ • ∑ j ∈ .range i, Ω.T b ^ j,
    sum_mem fun _ _ => Ω.means.smul_mem (sum_mem fun _ _ => pow_mem (T_mem b) _) _, ?_⟩
  · obtain ⟨i, l⟩ : ∃ i, ∀ j ∈ Finset.range n, i ≠ j → |h (j • b +ᵥ x)| ≤ ε / 2 := by
      by_contra! k
      obtain ⟨i, u, -, a⟩ := k 0
      obtain ⟨j, v, ne, c⟩ := k i
      exact c.not_ge (by simpa [vadd_vadd, sub_smul, Nat.cast_smul_eq_nsmul] using far h m (i, j) (Finset.mem_offDiag.2 ⟨u, v, ne⟩) _ a.le)
    have : ∑ j ∈ .range n, |h (j • b +ᵥ x)| ≤ n * (ε / 2) + ‖h‖ :=
      (Finset.sum_le_sum (g := fun j => ε / 2 + if i = j then ‖h‖ else 0) fun j m => by
        split_ifs with e; exacts [by linarith [h.abs_le_norm (j • b +ᵥ x)], by simpa using l j m e]).trans
          (by simp [Finset.sum_add_distrib]; split_ifs <;> simp)
    simp only [← Finset.smul_sum, smul_assoc, Finset.sum_smul, ContinuousMap.smul_apply, ContinuousMap.sum_apply, T_apply, smul_eq_mul, abs_mul]
    grw [Finset.abs_sum_le_sum_abs, this, abs_of_nonneg (by positivity), mul_add, inv_mul_cancel_left₀ (by simpa), inv_mul_eq_div, big h m, add_halves]
  have (i : ℕ) : Ω.T (i • b) = Ω.T b ^ i := by induction i <;> simp [*, succ_nsmul, T_add, pow_succ]
  simp [Finset.sum_mul (.range n), geom_sum_mul_neg, smul_sub, this, n0, ← Nat.cast_smul_eq_nsmul ℝ, -nsmul_eq_mul]

theorem star_mem (m : P ∈ Ω.means) : star P ∈ Ω.means := by
  induction m using Algebra.adjoin_induction with
  | mem _ m => exact (Mean.star m).mem_means
  | algebraMap r => simp [← algebraMap_star_comm]
  | add _ _ _ _ a b => simpa using add_mem a b
  | mul _ _ _ _ a b => simpa using mul_mem a b

theorem exists_unit (F : Finset C(Ω.X, ℝ)) (q : 0 < ε) : ∃ P p, IsExactPotential P p ∧ P ∈ Ω.means ∧ star P = P ∧ (∀ g : C(Ω.X, ℝ), ‖P • g‖ ≤ 16 * ‖g‖) ∧
    (∀ r : ℝ, P • ContinuousMap.const Ω.X r = 0) ∧ ∀ h ∈ F, ‖P • h - (h - .const _ (h Ω.inf))‖ ≤ ε := by
  classical
  have δ0 : 0 < ε / 30 := by positivity
  let F₁ := F.image fun h => h - .const _ (h Ω.inf)
  let F₂ := F₁ ∪ F₁.image (Ω.pull (Ω.scale (-1)))
  have fix {P c} (a : ∀ g : C(Ω.X, ℝ), ‖P • g‖ ≤ c * ‖g‖) (b : ∀ h ∈ F₂, ‖P • h - h‖ ≤ ε / 30) : Fixes F₁ c (ε / 30) P :=
    ⟨a, fun h i => ⟨b _ (Finset.mem_union_left _ i), b _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i))⟩⟩
  obtain ⟨B, o, bB⟩ := Ω.exists_bounded
  have n := F₂.eventually_all.2 fun h _ => eventually_near h δ0
  obtain ⟨S, mS, good⟩ := exists_good (inter_mem o n)
  obtain ⟨φ, mφ, sm⟩ := exists_smooth n
  obtain ⟨P, mP, near, H⟩ := exists_harnack F₂ δ0
  obtain ⟨b, E, mE, small, R, mR, e⟩ := exists_far (F := F₂) (by simp [F₂, F₁, or_imp, forall_and]) δ0
  obtain ⟨p, c⟩ := exists_charge mS (bB.mono inter_subset_left) good mP H mφ.univ sm b
  have fE := fix (P := 1 - E) (c := 2) (fun g => by grw [sub_smul, one_smul, norm_sub_le, mE.norm_le, two_mul]) (by simpa [sub_smul])
  have f := (((fix (c := 1) (by simpa using mφ.norm_le) fun h i => ContinuousMap.norm_le_of_abs fun x => mφ.abs_sub_le fun _ j => j h i x).mul
    (fix (c := 1) (by simpa using mP.norm_le) near)).mul
    (fix (c := 1) (by simpa using mS.norm_le) fun h i => ContinuousMap.norm_le_of_abs fun x => mS.abs_sub_le fun _ j => j.2 h i x)).mul (fE.mul fE)
  have m := mul_mem ((mφ.mul mP).mul mS).mem_means (mul_mem (sub_mem (one_mem _) mE.mem_means) (sub_mem (one_mem _) mE.mem_means))
  have z (r : ℝ) : (φ * P * S * ((1 - E) * (1 - E))) • ContinuousMap.const Ω.X r = 0 := by simp [mul_smul, sub_smul, mE.const]
  replace f := f.reflect.mul f
  refine ⟨_, (R ^ 2 * star R ^ 2) • p, ?_, mul_mem (star_mem m) m, by rw [star_mul, star_star], fun g => (f.1 g).trans_eq (by ring),
    fun r => by rw [mul_smul, z, smul_zero], fun h i => ?_⟩
  · refine (congrArg (IsExactPotential · _) ?_).mp (c.mul (mul_mem (pow_mem mR 2) (pow_mem (star_mem mR) 2)))
    simp only [e, star_mul', star_pow, star_star]; ring
  have := (f.2 _ (Finset.mem_image_of_mem _ i)).1
  rw [smul_sub, mul_smul _ _ (ContinuousMap.const ..), z, smul_zero, sub_zero] at this
  exact this.trans_eq (by ring)

theorem exists_near (D : Ω.W.Deg h d) (d0 : 0 < d) (q : 0 < ε) : ∃ P p, IsExactPotential P p ∧ ‖mass P‖ ≤ 512 * d ∧ ‖p - (h - .const _ (h Ω.inf))‖ ≤ ε := by
  obtain ⟨P, p, c, m, s, bd, z, near⟩ := exists_unit {h} (show 0 < ε / 18 by positivity)
  obtain ⟨Q, f, c, b, n⟩ := exists_near_square c m s D d0 (show 0 < ε / 18 by positivity)
  refine ⟨_, f, c, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_, ?_⟩
  · grw [mass_apply, ContinuousMap.norm_coe_le_norm, mul_smul, mul_smul, b, bd, bd]; linarith
  replace near := near h (by simp)
  have := bd (P • h - (h - .const _ (h Ω.inf)))
  rw [smul_sub, smul_sub, z, sub_zero] at this
  grw [norm_sub_le_norm_sub_add_norm_sub _ (P • h), norm_sub_le_norm_sub_add_norm_sub f (P • P • h), norm_sub_rev f]
  linarith

end Grand.Laplace.Setting
