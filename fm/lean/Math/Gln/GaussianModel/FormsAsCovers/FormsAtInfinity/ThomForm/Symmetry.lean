import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Series
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.VanishingOutsideTube
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.CartanFormula
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.RightTranslations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.InvariantOperators

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset
open Capelli (special rightBy RightInvariant weyl)
open scoped MatrixGroups ComplexConjugate

variable {n : ℕ} (e : Bool) {j k : ℤ × ℤ} {A B : FormOperator n} {W : Forms n}

def char (σ : Scaling) (k : ℤ × ℤ) : ℂ := σ.t false ^ k.1 * σ.t true ^ k.2

theorem char_add (σ j k) : char σ (j + k) = char σ j * char σ k := by
  simp only [char, Prod.fst_add, Prod.snd_add, zpow_add₀ (σ.ne _)]; ring

def bi (e : Bool) : ℤ × ℤ := cond e (0, 1) (1, 0)

@[simp] theorem char_bi (σ) : char σ (bi e) = σ.t e := by cases e <;> simp [char, bi]
@[simp] theorem char_neg (σ) : char σ (-k) = (char σ k)⁻¹ := by simp [char, mul_comm]
@[simp] theorem char_zero (σ) : char σ 0 = 1 := by simp [char]

theorem tw_phase (σ : Scaling) : tw e σ.c * tw e σ.d = σ.t (!e) / σ.t e := by
  have := σ.ne false
  rw [← map_mul]
  cases e
  · simp [σ.eq, this]
  · rw [tw_true, ← Complex.inv_eq_conj (by simpa using σ.norm)]; simp [σ.eq]; field_simp

def basic (n : ℕ) (k : ℤ × ℤ) : Submodule ℂ (Forms n) where
  carrier := {W | (∀ σ : Scaling, W ∈ σ.eig n (char σ k)) ∧ ∀ e, eulerOp e W = 0}
  zero_mem' := ⟨fun _ => zero_mem _, by simp⟩
  add_mem' a b := ⟨fun σ => add_mem (a.1 σ) (b.1 σ), fun e => by simp [a.2 e, b.2 e]⟩
  smul_mem' c _ a := ⟨fun σ => Submodule.smul_mem _ c (a.1 σ), fun e => by simp [a.2 e]⟩

theorem basic_leaf {k : ℤ} (h : W ∈ basic n (k, k)) : IsLeafForm W :=
  isLeafForm_iff.2 ⟨fun σ t => by simpa [char, ← mul_zpow, t] using h.1 σ, h.2⟩

theorem basic_degree {k : ℕ} (h : W ∈ basic n (k, k)) : IsDegree (2 * k) W :=
  isDegree_iff.2 (by simpa [char, double, two_mul, pow_add] using h.1 double)

def sym (n : ℕ) : Subalgebra ℂ (FormOperator n) := special n ⊓ .centralizer ℂ (.range right)

theorem sym_right (b : B ∈ sym n) (γ) : Commute (right γ) B := b.2 _ ⟨γ, rfl⟩
theorem ops_sym (b : B ∈ ops n) : B ∈ sym n := ⟨Capelli.ops_le_special b, by rintro _ ⟨γ, rfl⟩; exact right_ops γ b⟩

theorem mul_sym {h : Coef n} (r : RightInvariant h) : mul h ∈ sym n := ⟨Capelli.mul_special r, by
  rintro _ ⟨γ, rfl⟩; exact FormOperator.ext fun W x hx => by simp [right_apply, show h (rightAt γ x) = h x from r γ.1 γ.2 x hx]⟩

theorem pull_sym (Φ : Point n → Point n) (L : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)) (b : ∀ W, ∀ x ∈ dom n, B W x = L (W (Φ x)))
    (m : ∀ x ∈ dom n, Φ x ∈ dom n) (r : ∀ γ x, Φ (rightAt γ x) = rightAt γ (Φ x)) (c : ∀ γ w, L (rightF γ w) = rightF γ (L w))
    (d : ∀ e k l w, L (wedge (idx e (.inr k)) (contract (idx e (.inr l)) w)) = wedge (idx e (.inr k)) (contract (idx e (.inr l)) (L w))) :
    B ∈ sym n := by
  refine ⟨Capelli.mem_special.2 fun e k l ne => FormOperator.ext fun W x hx => ?_, ?_⟩
  · simp only [Module.End.mul_apply, Capelli.R_apply e k l _ hx, b _ x hx, Capelli.R_apply e k l _ (m x hx), map_add, d,
      ← wirtinger_clm_comp L (W.smooth.diff (m x hx))]
    congr 1
    refine wirtinger_eq_of_eq_on_line ((B W).smooth.diff hx) ((cliff L W).smooth.diff (m x hx)) (fun t => ?_) e
    have d := Matrix.det_transvection_of_ne k l ne t
    rw [Capelli.add_rightField, Capelli.add_rightField, b W _ (Capelli.rightBy_mem d hx)]
    exact congrArg (fun y => L (W y)) (r ⟨_, d⟩ x)
  · rintro _ ⟨γ, rfl⟩; exact FormOperator.ext fun W x hx => by simp [right_apply, b, hx, r, c]

theorem R_diffOps (k l) : (weyl e).R k l ∈ diffOps n := by
  have s (a b) : (weyl (n := n) e).bos a b ∈ diffOps n := mul_mem (mul_mem_diffOps _) (wd_mem_diffOps _ _)
  exact add_mem (add_mem (sum_mem fun _ _ => s _ _) (s _ _)) (mul_mem (cliff_mem_diffOps _) (cliff_mem_diffOps _))

theorem conv_sym {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) (R) : conv k R ∈ sym n := by
  exact ⟨Capelli.mem_special.2 fun e a b ne => commute_conv k R (R_diffOps e a b) fun v => Capelli.mem_special.1
    (pull_sym (B := move v) (shift v) (.id ℂ _) (by simp) (by simp) (fun γ x => shift_right γ x v) (by simp) (by simp)).1 e a b ne,
    by rintro _ ⟨γ, rfl⟩; exact right_conv γ k R⟩

def good (n : ℕ) (k : ℤ × ℤ) : Submodule ℂ (FormOperator n) where
  carrier := {B | B ∈ sym n ∧ (∀ σ : Scaling, B ∈ σ.scales n (char σ k)) ∧ ∀ j, ∀ W ∈ basic n j, ∀ e, eulerOp e (B W) = 0}
  zero_mem' := ⟨zero_mem _, fun _ => zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun σ => add_mem (a.2.1 σ) (b.2.1 σ), fun j W w e => by simp [a.2.2 j W w, b.2.2 j W w]⟩
  smul_mem' c _ a := ⟨Subalgebra.smul_mem _ a.1 c, fun σ => Submodule.smul_mem _ c (a.2.1 σ), fun j W w e => by simp [a.2.2 j W w]⟩

theorem good_basic (b : B ∈ good n k) (w : W ∈ basic n j) : B W ∈ basic n (k + j) :=
  ⟨fun σ => char_add σ k j ▸ b.2.1 σ _ W (w.1 σ), b.2.2 j W w⟩

theorem good_one : 1 ∈ good n 0 := ⟨one_mem _, fun σ => by simpa only [char_zero] using σ.one, fun _ _ w => w.2⟩

theorem good_mul {l} (a : A ∈ good n j) (b : B ∈ good n k) (e : j + k = l := by simp [bi]) : A * B ∈ good n l :=
  ⟨mul_mem a.1 b.1, fun σ => σ.mul (a.2.1 σ) (b.2.1 σ) (by rw [← e, char_add]), fun _ _ w => a.2.2 _ _ (good_basic b w)⟩

theorem good_of (s : B ∈ sym n) (c : ∀ σ : Scaling, B ∈ σ.scales n (char σ k)) (h : ∀ j, ∀ W ∈ basic n j, ∀ e, eulerOp e (B W) = 0) :
    B ∈ good n k := ⟨s, c, h⟩

theorem del_good : del e ∈ good n (bi e) := good_of (ops_sym (del_mem e)) (fun σ => by simpa only [char_bi] using σ.del e)
  fun _ _ w e' => eulerOp_del e e' (fun σ t => by simpa [char, t] using w.1 σ) (w.2 e')

theorem d₁_good : d₁ ∈ good n (bi false) := good_of (ops_sym d₁_mem) (fun σ => by simpa only [char_bi] using σ.d₁)
  fun j W w e => by simp [d₁, (del_good _).2.2 j W w, eulerOp_theta _ _ (w.2 e)]

theorem d₂_good : d₂ ∈ good n (bi true) := good_of (ops_sym d₂_mem) (fun σ => by simpa only [char_bi] using σ.d₂)
  fun j W w e => by simp [d₂, (del_good _).2.2 j W w, eulerOp_theta _ _ (w.2 e)]

theorem hat_good {a b : FormOperator n} (p : a ∈ good n (bi false)) (q : b ∈ good n (bi true)) (c : B ∈ good n k) :
    a * b * B - a * B * b + b * B * a - B * b * a ∈ good n (k + (1, 1)) := by
  refine sub_mem (add_mem (sub_mem (good_mul (good_mul p q rfl) c ?_) (good_mul (good_mul p c rfl) q ?_))
    (good_mul (good_mul q c rfl) p ?_)) (good_mul (good_mul c q rfl) p ?_) <;> ext <;> simp [bi, add_comm]

theorem ddc_mem_good (c : B ∈ good n k) : ddc B ∈ good n (k + (1, 1)) := by
  convert hat_good (del_good _) (del_good _) c using 1; simp only [ddc, ac]; noncomm_ring

theorem K₀_good (R) : K₀ R ∈ good n (-1, -1) := good_of (Subalgebra.smul_mem _ (mul_mem (mul_mem (ops_sym gauge_mem.1.1)
  (mul_mem (ops_sym lefschetz_mem) (conv_sym _ _))) (ops_sym gauge_mem.1.2)) _) (fun σ => by simpa [char, mul_comm] using σ.K₀ (n := n) R)
  fun _ W w e => by simpa [w.2] using LinearMap.congr_fun (eulerOp_K₀ e R) W

theorem step_good (R) (i : ℕ) : (1 - hat (K₀ R)) ^ i ∈ good n 0 := by
  have k : hat (K₀ R) ∈ good n 0 := by
    rw [hat, show (0 : ℤ × ℤ) = (-1, -1) + (1, 1) from rfl]; exact hat_good d₁_good d₂_good (K₀_good R)
  induction i with
  | zero => rw [pow_zero]; exact good_one
  | succ i h => rw [pow_succ]; exact good_mul h (sub_mem good_one k)

theorem P_good (R) : P R ∈ good n 0 := step_good R _
theorem K_good (R) : K R ∈ good n (-1, -1) := good_mul (K₀_good R) (sum_mem fun i _ => step_good R i)
theorem S_good (R) : S R ∈ good n (-1, -1) := sub_mem (good_mul (P_good _) (K_good _)) (good_mul (K_good _) (P_good _))

theorem mul_good {h : Coef n} (r : RightInvariant h) (s : ∀ (σ : Scaling) x, h (rescale σ.c σ.d x) = char σ k * h x) : mul h ∈ good n k :=
  good_of (mul_sym r) (fun σ l W w x hx => by simp only [mul_apply, map_smul, w x hx, s]; module)
    fun _ W w e => (LinearMap.congr_fun (mul_contractOp e h eulerC) W).symm.trans (by simp [← eulerOp.eq_1, w.2])

theorem yAt_rescale (σ : Scaling) (x : Point n) : yAt (rescale σ.c σ.d x) = σ.c * σ.d * yAt x := by
  simp only [yAt_eq, σ.beta, mul_sum]; exact sum_congr rfl fun i _ => by simp [rescale]; ring

theorem smoothLogDeriv_good (i) : mul (smoothLogCoef i) ∈ good n 0 := by
  refine mul_good (fun h d x hx => congrArg (fun r => (smoothLogDeriv i (r ^ 2) : ℂ)) (?_ : rho _ = rho x)) fun σ x => ?_
  · simp only [rho, Capelli.rightInvariant_β _ h d x hx]; rfl
  rw [char_zero, one_mul]
  refine congrArg (fun r => (smoothLogDeriv i (r ^ 2) : ℂ)) (?_ : rho _ = rho x)
  simp only [rho, σ.beta]
  change len (σ.d • (βC · x)) * len (σ.c • x.2.1) = _
  rw [len_smul, len_smul]; linear_combination len (βC · x) * len x.2.1 * σ.norm

theorem contact_eq (u : Fin n → Coef n) : contact e u = wedgeOp e (Sum.elim u 0) := FormOperator.ext fun W x hx => by
  simp only [contact, dm_eq_sum, wedgeOp_apply, LinearMap.sum_apply, Module.End.mul_apply, Forms.sum_apply, mul_apply, cliff_apply,
    Coef.der_apply, wirtinger_bar, bne_self_eq_false]
  simp [Coef.der_apply, wirtinger_bar, Thom.wirtinger_pC_dir false hx]
  simp [dir, Pi.single_apply]

theorem contact_good : contact e sC ∈ good n (bi !e) := by
  rw [contact_eq]
  refine good_of (ops_sym (wedgeOp_inl_mem e fun i => sub_mem (βC_mem i) (mul_mem isBase_yCoord.mem (dualP_mem_invariants i)))) (fun σ => ?_)
    fun _ W w e' => ?_
  · convert σ.wedgeOp e (h := sC (n := n)) σ.d fun i x => by
      have := σ.c_ne; simp [sC, σ.beta, σ.dualP, yAt_rescale]; field_simp using 2
    rw [map_mul, tw_phase, char_bi, mul_div_cancel₀ _ (σ.ne e)]
  have := ac_wedgeOp_contractOp e e' (Sum.elim (sC (n := n)) 0) eulerC
  rw [mul_congr (k := 0) fun x hx => by simpa [sC, eulerC] using congrArg (tw e) (drop_dot hx)] at this
  simpa [ac, ← eulerOp.eq_1, w.2] using LinearMap.congr_fun this W

theorem bott_good : bott sC ∈ good n (1, 1) := good_mul (smoothLogDeriv_good 1) (good_mul (contact_good false) (contact_good true) rfl)

theorem eta_good : fubiniStudyForm ∈ good n (1, 1) := by
  have a : dm true (logNormSqCoef : Coef n) = wedgeOp true (Sum.elim dualP 0) := by
    rw [differential_comp₂ true (l := logNormSqCoef) (d := reciprocalLengthCoef ^ 2) (F := Real.log) (F' := (·⁻¹)) (sqC_apply pC) (fun _ => rfl) (by simp)
      fun _ hx => Real.hasDerivAt_log (pow_pos (len_pos hx.1) 2).ne', isHol_graph_coefficient.dm_sqC, ← contact_eq, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul]; congr 1; exact mul_congr (by simp [dualP_apply])
  have s (σ : Scaling) : wedgeOp true (Sum.elim dualP 0) ∈ σ.scales n (σ.t true) := by
    simpa [σ.c_ne] using σ.wedgeOp (n := n) true _ σ.dualP
  have m := wedgeOp_inl_mem (n := n) true dualP_mem_invariants
  have c (e) (V : Forms n) (z : eulerOp e V = 0) : eulerOp e (wedgeOp true (Sum.elim dualP 0) V) = if e then V else 0 := by
    have := ac_wedgeOp_contractOp true e (Sum.elim (dualP (n := n)) 0) eulerC
    rw [mul_congr (k := 1) fun x hx => by simpa [eulerC] using congrArg conj (sum_dualP_mul_eq_one hx.1)] at this
    cases e <;> simpa [ac, ← eulerOp.eq_1, z] using LinearMap.congr_fun this V
  rw [fubiniStudyForm, ddc_mul_eq_anticommutator, a]
  refine good_of (ops_sym (add_mem (mul_mem (del_mem _) m) (mul_mem m (del_mem _))))
    (fun σ => add_mem (σ.mul (σ.del _) (s σ) (by simp [char])) (σ.mul (s σ) (σ.del _) (by simp [char, mul_comm]))) fun j W w e => ?_
  have d : eulerOp e (del false (wedgeOp true (Sum.elim dualP 0) W)) = -del false (eulerOp e (wedgeOp true (Sum.elim dualP 0) W)) := by
    cases e
    · rw [eulerOp_del _ _ (fun σ t => by simpa [char, t] using s σ _ W (w.1 σ)) (c false _ (w.2 _)), c _ _ (w.2 _)]; simp
    · exact eq_neg_of_add_eq_zero_right (Forms.ext fun x hx => anticommutator_differential_euler false true (fun a => constV (dir a)) _ hx)
  simp only [ac, LinearMap.add_apply, Module.End.mul_apply, map_add, d, c e _ (w.2 e), c e _ ((del_good false).2.2 j W w e)]
  cases e <;> simp

theorem graded_good : Graded fun k (B _ : FormOperator n) => B ∈ good n (k, k) :=
  ⟨fun _ => zero_mem _, good_one, fun a b => sub_mem a b, fun a b => good_mul a b⟩

theorem stretch_wedge (t a) (w : ExteriorFockSpace (Idx n)) : stretch t (wedge a w) = (t : ℂ) ^ isA a • wedge a (stretch t w) := by
  ext s
  by_cases m : a ∈ s <;> simp [stretch_apply, ExteriorFockSpace.wedge_apply, m]
  rw [← add_sum_erase s _ m]; ring

theorem dil_good {t : ℝ} (p : t ≠ 0) : dil t ∈ good n 0 := by
  refine good_of (pull_sym (zoom t) (stretch t) (fun _ _ _ => dil_apply ..) (fun _ h => h)
    (fun γ x => by ext <;> simp [rightAt, mul_sum, mul_assoc]) (fun γ w => ?_) fun e k l w => ?_) (fun σ l W w x hx => ?_) fun _ W w e => ?_
  · have v : stretch t (exteriorUnit : ExteriorFockSpace (Idx n)) = exteriorUnit := by ext s; by_cases h : s = ∅ <;> simp [stretch_apply, exteriorUnit, h]
    induction w using ExteriorFockSpace.induction with
    | one => simp [rightF, v]
    | add _ _ a b => simp [a, b]
    | smul _ _ a => simp [a]
    | step a w h =>
      obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by obtain a | a := a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
      cases a <;> simp [rightF_wedge, stretch_wedge, h, onPeriods, smul_sum, smul_comm t]
  · rw [stretch_wedge, ← map_smul]; congr 1; ext s
    by_cases m : idx e (.inr l) ∈ s <;> simp [stretch_apply, ExteriorFockSpace.contract_apply, m]; ring
  · have : zoom t (rescale σ.c σ.d x) = rescale σ.c σ.d (zoom t x) := by ext <;> simp [rescale]; ring
    ext s
    have z := congrFun (w (zoom t x) hx) s
    simp only [scaleF_apply, dil_apply, stretch_apply, this, Pi.smul_apply, smul_eq_mul, char_zero] at z ⊢
    linear_combination (t : ℂ) ^ (∑ a ∈ s, isA a) * z
  · rw [← dil_level (B := eulerOp e) (contractOp_homog (k := 0) e fun a t _ x => by cases a <;> simp [eulerC]) p, w.2, map_zero]

theorem dY_mem_good : wedgeDy e ∈ good n (bi !e) := by
  have y : mul ((detCoef * yC).bar e) ∈ good n (bi (!e) + -bi e) :=
    mul_good (fun h d x hx => by simp [Capelli.detAt_rightBy d, Capelli.rightInvariant_y h d x hx]) fun σ x => by
      simp [yAt_rescale, tw_phase, char_add, show detAt (rescale σ.c σ.d x) = detAt x from rfl]; ring
  have r : mul (invDetCoef.bar e) ∈ good n 0 := mul_good (fun h d x hx => by simp [Capelli.detAt_rightBy d]) fun σ x => by simp; rfl
  convert good_mul (l := bi !e) r (sub_mem (good_mul (l := bi !e) (del_good e) y (by abel)) (good_mul y (del_good e) (by abel)))
    (zero_add _) using 1
  exact FormOperator.ext fun W x hx => by simp [del_y, dyWedgeOperator_eq, hx.2]

theorem iY_mem_good : iY e ∈ good n (-bi !e) := good_of (ops_sym (iY_mem_ops e)) (fun σ => by
  convert σ.contractOp (n := n) e _ σ.dualP using 2
  · have := σ.ne e; rw [div_eq_mul_inv _ σ.d, ← _root_.mul_inv, map_inv₀, map_mul, tw_phase]; simp; field_simp
  all_goals rfl) fun _ W w e' => (ac_apply (ac_contractOp e' e eulerC _) W).trans (by simp [← eulerOp.eq_1, w.2])

theorem discardDyTerms_good : discardDyTerms ∈ good n 0 := good_mul (good_mul (good_mul (iY_mem_good _) (iY_mem_good _) rfl) (dY_mem_good _) rfl) (dY_mem_good _)

theorem flatten_good : flatten ∈ good n 0 := by
  let D : FormOperator n := .of (fun W x => W (drop x))
    (fun W x hx => ContDiffAt.comp (g := W) x (W.smooth (drop x) hx) (smooth_drop x hx)) (by simp) (by simp)
  have d (W x) (hx : x ∈ dom n) : D W x = W (drop x) := FormOperator.of_apply hx
  have s : D ∈ sym n := pull_sym drop (.id ℂ _) d (fun _ h => h) (fun γ x => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))
    simp only [drop, yAt_right]
    simp [rightAt, timesG, dualP_apply, sub_mul, mul_sum, sum_mul, mul_assoc]; exact sum_comm) (by simp) (by simp)
  refine good_of ((FormOperator.ext fun W x hx => (d _ x hx).trans (flatten_apply W hx).symm : D * discardDyTerms = flatten) ▸ mul_mem s discardDyTerms_good.1)
    (fun σ l W w x hx => ?_) fun j W w e => Forms.ext fun x hx => ?_
  · have : drop (rescale σ.c σ.d x) = rescale σ.c σ.d (drop x) := by
      refine Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))
      have := σ.c_ne
      simp [drop, yAt_rescale, timesG, σ.dualP, mul_assoc, ← mul_sum]; simp [rescale]; field_simp
    rw [flatten_apply _ (σ.mem hx), flatten_apply _ hx, this]
    exact discardDyTerms_good.2.1 σ l W w (drop x) hx
  have a := congrArg (· (drop x)) (discardDyTerms_good.2.2 j W w e)
  have b : iY e (discardDyTerms W) (drop x) = 0 := by
    have s (e) (V : Forms n) : iY e (iY e V) = 0 := LinearMap.congr_fun (contractOp_sq e _) V
    cases e <;> simp [discardDyTerms, s, iY_anticomm false true]
  simp [eulerOp, iY, contractOp_apply, eulerC, flatten_apply _ hx] at a b ⊢
  generalize discardDyTerms W (drop x) = v at a b
  have t (k) : timesG dualP k (drop x) = timesG dualP k x := by simp [timesG, dualP_apply, drop]
  simp only [t] at b
  simpa [drop, sub_smul, mul_smul, ← smul_sum, b] using a

theorem Sums.right {U : ℕ → Forms n} (h : Sums U W) (γ) : Sums (fun k => right γ (U k)) (right γ W) :=
  ⟨h.bdd.imp fun _ b => ⟨b.1, ((b.2.pull isOpen_dom (fun _ _ => (contDiff_rightAt γ).contDiffAt) fun _ h => by simpa).clm
    ((rightF γ).restrictScalars ℝ)).congr fun _ _ _ => right_apply ..⟩,
    fun x hx => by simpa only [right_apply] using (rightF γ).hasSum (h.sum (rightAt γ x) (by simpa))⟩

theorem sum_good {A : ℕ → FormOperator n} (s : ∀ F, Sums (A · F) (B F)) (a : ∀ i, A i ∈ good n k) : B ∈ good n k := by
  refine good_of ⟨Capelli.mem_special.2 fun e k l ne => LinearMap.ext fun W => ((s W).op (R_diffOps e k l)).unique ?_, ?_⟩
    (fun σ l W w x hx => ((scaleF _).hasSum ((s W).sum _ (σ.mem hx))).unique ?_) fun j W w e =>
    ((s W).op (by unfold eulerOp contractOp; exact sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _))).eq_zero
      fun i => (a i).2.2 j W w e
  · simpa only [← Module.End.mul_apply, (Capelli.mem_special.1 (a _).1.1 e k l ne).eq] using s ((weyl e).R k l W)
  · rintro _ ⟨γ, rfl⟩
    refine LinearMap.ext fun W => ((s W).right γ).unique ?_
    simpa only [← Module.End.mul_apply, (sym_right (a _).1 γ).eq] using s (right γ W)
  · simpa only [(a _).2.1 σ l W w x hx] using ((s W).sum x hx).const_smul (char σ k * l)

end FormsAsCovers.Infinity.Thom
