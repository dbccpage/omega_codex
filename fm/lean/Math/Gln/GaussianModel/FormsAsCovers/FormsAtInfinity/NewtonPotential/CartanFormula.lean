import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.LeafForms

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Complex
open scoped ComplexConjugate

variable {n : ℕ} {x : Point n} {W : Forms n} (e e' : Bool)

def eulerC : Period n → Coef n := Sum.elim pC (-αC)

lemma eulerC_apply (a) (x : Point n) : eulerC a x = euler x a := by cases a <;> rfl

def eulerOp : FormOperator n := contractOp e eulerC

theorem eulerOp_K₀ (R) : Commute (eulerOp e) (K₀ R : FormOperator n) := by
  have o (h : Period n → Coef n) : Commute (gaugeOf (!e)).1 (contractOp e h) :=
    Commute.mul_left (shear_contractOp _ _ (by simp)) (shear_contractOp _ _ (by simp))
  refine commute_K₀ (A := contractOp e (Sum.elim pC 0)) (B := contractOp e eulerC) (gauge_semiconj e
    (.mul_left (y := contractOp e (Sum.elim pC (-timesG fun j => βC j - yC * dualP j)))
      (shear_contractOp e e fun x hx l => ?_) (shear_contractOp e e fun x hx l => ?_)) (o _) (o _))
    (sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _)) (fun v => FormOperator.ext fun W x _ => ?_)
    (commute_lefschetz fun e' a => ac_contractOp _ _ _ _) R
  · cases l <;> simp [eulerC, ← yAt_eq, timesG, sub_mul, sum_βC_mul hx, mul_assoc, ← mul_sum]
  · cases l <;> simp [sum_dualP hx]
  · simp [contractOp_apply]

lemma anticommutator_differential_euler (X : Period n → SmoothVectorField n) (W : Forms n) (hx : x ∈ dom n) : ac (dd e X) (eulerOp e') W x =
    if e' = e then wirtingerDeriv e W x (∑ a, euler x a • X a x) +
      ∑ a, ∑ b, tw e (euler (X a x) b) • wedge (idx e a) (contract (idx e b) (W x)) else 0 := by
  have d (a b) : ((eulerC b).bar e').der e (X a) x = tw e' (if e != e' then 0 else euler (X a x) b) :=
    (wirtinger_tw (eulerC b) e e' _).trans (congrArg _ (wirtinger_of_affine_on_line ((eulerC b).smooth.diff hx)
      (fun t => by cases b <;> simp [eulerC, euler, add_comm]) _))
  simp only [dd, eulerOp, contractOp, ac_sum, ac_wd_mul, ac_wedge_contract, idx_inj, sum_add_distrib]
  split_ifs with c
  · subst c
    simp only [true_and, apply_ite cliff, map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq']
    simp [d, wd_apply hx, wirtinger_sum_right, wirtinger_smul_right, eulerC_apply, -Fintype.sum_sum_type]
  · simp [c, d, Ne.symm c, -Fintype.sum_sum_type]

lemma eulerOp_theta (h : eulerOp e' W = 0) : eulerOp e' (theta e W) = 0 := Forms.ext fun x hx => by
  have a : ∑ a, euler x a • slide x a = 0 := by
    ext <;> simp [euler, slide, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, mul_comm]
  have b (a b) : euler (slide x a) b = 0 := by cases a <;> cases b <;> simp [euler, slide]
  simpa [ac, h, a, b, theta_eq, -Fintype.sum_sum_type] using anticommutator_differential_euler e e' slideVectorField W hx

lemma eulerOp_del (i : ∀ σ : Scaling, (∀ e, σ.t e = 1) → W ∈ σ.eig n 1) (h : eulerOp e' W = 0) :
    eulerOp e' (del e W) = 0 := Forms.ext fun x hx => by
  let g : Period n → ℂ := Sum.elim 1 (-1)
  have a : ∑ a, euler x a • dir a = (0, x.2.1, -x.2.2) := by
    ext <;> simp [euler, dir, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have b (a b) : euler (dir a) b = if b = a then g a else 0 := by
    cases a <;> cases b <;> simp [euler, dir, Pi.single_apply, g]
    split_ifs <;> simp
  have k := anticommutator_differential_euler e e' (fun a => constV (dir a)) W hx
  simp only [ac, LinearMap.add_apply, Module.End.mul_apply, h, map_zero, zero_add, constV_apply, a, b, apply_ite (tw e),
    ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true] at k
  rw [del_eq, k, Forms.zero_apply, ite_eq_right_iff]
  intro _; ext s
  let m (e) : ℂ := ∑ a, if idx e a ∈ s then g a else 0
  have l (z : ℂ) : W (rescale (exp z) (exp (-z)) x) s = exp (-(m false * z + m true * conj z)) * W x s := by
    let σ : Scaling := ⟨exp z, exp (-z), 1, by simp [← norm_mul, ← Complex.exp_add], by simp, by simp [← Complex.exp_add]⟩
    have f (a : Idx n) : σ.factor a = exp (Sum.elim (fun a => g a * z) (fun a => g a * conj z) a) := by
      rcases a with (a | a) | a | a <;> simp [Scaling.factor, Scaling.on, σ, g, ← exp_conj]
    have := congrFun (i σ (fun _ => rfl) x hx) s
    simp only [scaleF_apply, f, ← Complex.exp_sum, one_smul] at this
    rw [← this, ← mul_assoc, ← Complex.exp_add, ← Fintype.sum_ite_mem s, Fintype.sum_sum_type]
    simp only [m, sum_mul, ite_mul, zero_mul, Sum.elim_inl, Sum.elim_inr]
    erw [neg_add_cancel, Complex.exp_zero, one_mul]
  have d (u : ℂ) : fderiv ℝ W x (u • (0, x.2.1, -x.2.2)) s = -(m false * u + m true * conj u) * W x s := by
    have r (u : ℂ) : HasDerivAt (fun t : ℝ => exp (t * u)) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const u).cexp
    have c : HasDerivAt (fun t : ℝ => rescale (exp (t * u)) (exp (-(t * u))) x) (u • (0, x.2.1, -x.2.2)) 0 := by
      simpa [rescale] using (hasDerivAt_const (0 : ℝ) x.1).prodMk (((r u).smul_const x.2.1).prodMk ((r (-u)).smul_const x.2.2))
    refine (hasDerivAt_pi.1 ((W.smooth.diff hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 c (by simp [rescale])) s).unique ?_
    convert (r (-(m false * u + m true * conj u))).mul_const (W x s) using 1
    ext t; simp only [Function.comp_apply, l, map_mul, conj_ofReal]; ring_nf
  have o (a) : tw e (g a) * wedge (idx e a) (contract (idx e a) (W x)) s = (if idx e a ∈ s then g a else 0) * W x s := by
    have : tw e (g a) = g a := by cases a <;> simp [g]
    by_cases p : idx e a ∈ s <;>
      simp [ExteriorFockSpace.wedge_apply, ExteriorFockSpace.contract_apply, p, this, ExteriorFockSpace.sortSign_erase, ← mul_assoc (sortSign _ _), ExteriorFockSpace.sortSign_sq]
  have d₁ := d 1; rw [one_smul] at d₁
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, o, ← sum_mul, wirtingerDeriv, Pi.sub_apply, d, d₁]
  change _ + m e * _ = 0
  cases e <;> simp only [tw_false, tw_true, conj_I, map_one] <;> grind [I_sq]

def onLeaf (n : ℕ) (k : ℤ) : Submodule ℂ (Forms n) where
  carrier := {W | (∀ σ : Scaling, σ.t false * σ.t true = 1 → W ∈ σ.eig n (σ.t true ^ k)) ∧ ∀ e, eulerOp e W = 0}
  zero_mem' := ⟨fun _ _ => zero_mem _, by simp⟩
  add_mem' a b := ⟨fun σ h => add_mem (a.1 σ h) (b.1 σ h), fun e => by simp [a.2 e, b.2 e]⟩
  smul_mem' c _ a := ⟨fun σ h => Submodule.smul_mem _ c (a.1 σ h), fun e => by simp [a.2 e]⟩

theorem isLeafForm_iff : IsLeafForm W ↔ W ∈ onLeaf n 0 := by
  have f (σ : Scaling) (h : σ.t false * σ.t true = 1) : σ.c * σ.d = σ.t true ^ 2 ∧ ‖σ.t true‖ = 1 ∧
      (σ.factor : Idx n → ℂ) = factorOf σ.c σ.d (σ.t true) := by
    have a : σ.c * σ.d = σ.t true ^ 2 := by linear_combination -σ.t true * σ.eq - σ.c * σ.d * h
    have b : ‖σ.t true‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, ← a, norm_mul, σ.norm])
    refine ⟨a, b, funext ?_⟩
    rintro (a | a) <;> simp [Scaling.factor, factorOf, Scaling.on, eq_inv_of_mul_eq_one_left h, div_eq_inv_mul, ← inv_eq_conj b]
  constructor
  · refine fun l => ⟨fun σ h x _ => funext fun s => ?_, fun e => Forms.ext fun x _ => ?_⟩
    · obtain ⟨a, b, c⟩ := f σ h
      simpa [scaleF_apply, c] using l.invariant _ _ _ b a x s
    · simp only [eulerOp, contractOp_apply, eulerC_apply]; cases e; exacts [l.hol x, l.anti x]
  intro l
  have h (e x) : ∑ a, tw e (euler x a) • contract (idx e a) (W x) = 0 := by
    simpa only [eulerOp, contractOp_apply, eulerC_apply, Forms.zero_apply] using congr($(l.2 e) x)
  refine ⟨fun c d e o q x s => ?_, h false, h true⟩
  have z : e ≠ 0 := fun h => by simp [h] at o
  let σ : Scaling := ⟨c, d, fun b => if b then e else e⁻¹, by rw [← norm_mul, q]; simp [o], by simp [z], by simp [q, field]⟩
  by_cases hx : x ∈ dom n
  · have := congrFun (l.1 σ (inv_mul_cancel₀ z) x hx) s
    rwa [(f σ (inv_mul_cancel₀ z)).2.2, zpow_zero, one_smul] at this
  · rw [W.apply_of_notMem hx, W.apply_of_notMem (x := rescale c d x) fun m => hx ⟨right_ne_zero_of_smul m.1, m.2⟩]; simp

variable {k : ℤ}

lemma onLeaf_del (w : W ∈ onLeaf n k) : eulerOp e' (del e W) = 0 :=
  eulerOp_del e e' (fun σ h => by simpa [h] using w.1 σ (by simp [h])) (w.2 e')

theorem d₁_onLeaf (w : W ∈ onLeaf n k) : d₁ W ∈ onLeaf n (k - 1) :=
  ⟨fun σ h => by rw [zpow_sub_one₀ (σ.ne _), mul_comm, ← eq_inv_of_mul_eq_one_left h]; exact σ.d₁ _ W (w.1 σ h),
    fun e => by simp [d₁, onLeaf_del _ _ w, eulerOp_theta _ _ (w.2 e)]⟩

theorem d₂_onLeaf (w : W ∈ onLeaf n k) : d₂ W ∈ onLeaf n (k + 1) :=
  ⟨fun σ h => by rw [zpow_add_one₀ (σ.ne _), mul_comm]; exact σ.d₂ _ W (w.1 σ h),
    fun e => by simp [d₂, onLeaf_del _ _ w, eulerOp_theta _ _ (w.2 e)]⟩

theorem K₀_onLeaf (R) (w : W ∈ onLeaf n k) : K₀ R W ∈ onLeaf n k :=
  ⟨fun σ h => by simpa [h] using σ.K₀ R _ W (w.1 σ h),
    fun e => by rw [← Module.End.mul_apply, (eulerOp_K₀ e R).eq]; simp [w.2 e]⟩

theorem made_onLeaf {B : FormOperator n} (m : B ∈ made n) (w : W ∈ onLeaf n k) : B W ∈ onLeaf n k :=
  made_keeps (M := onLeaf n k) (fun _ w => by simpa using d₁_onLeaf (d₂_onLeaf w)) (fun R _ => K₀_onLeaf R) (fun R _ w => by
    simp only [hat, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply]
    exact sub_mem (add_mem (sub_mem (by simpa using d₁_onLeaf (d₂_onLeaf (K₀_onLeaf R w)))
      (by simpa using d₁_onLeaf (K₀_onLeaf R (d₂_onLeaf w))))
      (by simpa using d₂_onLeaf (K₀_onLeaf R (d₁_onLeaf w)))) (by simpa using K₀_onLeaf R (d₂_onLeaf (d₁_onLeaf w)))) m W w

theorem made_isLeafForm {B : FormOperator n} (m : B ∈ made n) (w : IsLeafForm W) : IsLeafForm (B W) :=
  isLeafForm_iff.2 (made_onLeaf m (isLeafForm_iff.1 w))

end FormsAsCovers.Infinity.Newton
