import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Symmetry
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.ClosedExtension
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology Complex
open Capelli (extend leafForms scaleLatticeAlong qRow retract)
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {x : Point n} (e : Bool) {A B : FormOperator n} {W : Forms n} {Φ : ℂ → Forms n}

theorem basic_of_leaf {k : ℕ} (h : W ∈ leafForms n (2 * k)) : W ∈ basic n (k, k) := by
  have l := isLeafForm_iff.1 h.1
  refine ⟨fun σ x hx => funext fun s => ?_, l.2⟩
  obtain ⟨r, q⟩ := IsAlgClosed.exists_eq_mul_self (σ.t false * σ.t true)
  have z : r ≠ 0 := left_ne_zero_of_mul (q ▸ mul_ne_zero (σ.ne _) (σ.ne _))
  let τ : Scaling := ⟨σ.c, σ.d, (σ.t · / r), σ.norm, fun e => div_ne_zero (σ.ne e) z, by simp only [σ.eq]; ring⟩
  have a : _ * W (rescale σ.c σ.d x) s = _ := congrFun (l.1 τ (by simp only [τ]; field_simp; rw [q, sq]) x hx) s
  have f (a : Idx n) : σ.factor a = r * τ.factor a := by cases a <;> simp [Scaling.factor, Scaling.on, τ] <;> field_simp
  simp only [scaleF_apply, f, prod_mul_distrib, mul_assoc, a]
  by_cases d : s.card = 2 * k
  · simp [d, char, ← mul_pow, q, pow_mul, sq]
  · simp [h.2 x s d]

theorem strip_eq : Capelli.strip = (discardDyTerms : FormOperator n) := LinearMap.ext fun W => by
  simp only [Capelli.strip, Capelli.dy_eq_wedgeOp, discardDyTerms, Module.End.mul_apply]
  change iY false (wedgeDy false (iY true (wedgeDy true W))) = _
  simp [ac_apply (ac_dY_iY false true), iY_anticomm true false]

def rowScalingField : SmoothVectorField n := ⟨fun x => (fun i k => (pC i * Capelli.qRowCoef k) x, 0),
  fun x hx => (contDiffAt_pi.2 fun _ => contDiffAt_pi.2 fun _ => Coef.smooth _ x hx).prodMk contDiffAt_const⟩

theorem add_smul_rowScalingField (t : ℂ) (x : Point n) : x + t • rowScalingField x = scaleLatticeAlong (1 + t) x := by ext <;> simp [rowScalingField, scaleLatticeAlong]

theorem wd_rowScalingField_mem_ops : wd e rowScalingField ∈ ops n := wd_mem e (fun i j => pC i * dualP j) 0 0 (fun i j => mul_mem (isBase_pCoord i).mem (dualP_mem_invariants j))
  (fun _ => zero_mem _) (fun _ => zero_mem _) fun x _ => by ext <;> simp [rowScalingField, frameAt, qRow, mul_sum, mul_assoc, Capelli.qC, dualP]

theorem wirtinger_of_linear_relation (L : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)) {V : Forms n} {y v u} (hx : x ∈ dom n) (hy : y ∈ dom n)
    (h : ∀ᶠ t : ℂ in 𝓝 0, L (W (x + t • v)) = V (y + t • u)) : L (wirtingerDeriv e W x v) = wirtingerDeriv e V y u := by
  have l (W : Forms n) {x} (hx : x ∈ dom n) (v) : wirtingerDeriv e W x v = wirtingerDeriv e (fun t : ℂ => W (x + t • v)) 0 1 :=
    wirtinger_eq_of_eq_on_line (W.smooth.diff hx) (DifferentiableAt.comp (g := W) (f := fun t : ℂ => x + t • v) 0 (W.smooth.diff (by simpa)) (by fun_prop)) (by simp) e
  rw [← wirtinger_clm_comp L (W.smooth.diff hx), l V hy]
  exact (l (cliff L W) hx v).trans (wirtingerDeriv_congr h e 1)

theorem contractOp_wd_rowScalingField {h : Period n → Coef n} (e') (z : contractOp e' h W = 0)
    (c : ∀ x ∈ dom n, ∀ t ≠ 0, ∃ s ≠ 0, ∀ a, h a (scaleLatticeAlong t x) = s * h a x) : contractOp e' h (wd e rowScalingField W) = 0 := Forms.ext fun x hx => by
  have := wirtinger_of_linear_relation e (∑ a, tw e' (h a x) • contract (idx e' a)) (W := W) (V := 0) (v := rowScalingField x) (u := 0) hx hx (by
    filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ -1 by simp)] with t p
    obtain ⟨s, q, c⟩ := c x hx (1 + t) fun h => p (by linear_combination h)
    have := congrArg (· (scaleLatticeAlong (1 + t) x)) z
    simp only [contractOp_apply, c, map_mul, mul_smul, ← smul_sum, Forms.zero_apply, smul_eq_zero, map_eq_zero, q, false_or] at this
    simpa [add_smul_rowScalingField] using this)
  simpa [contractOp_apply, wd_apply hx] using this

theorem wd_rowScalingField_mem_good : wd e rowScalingField ∈ good n 0 := by
  refine good_of (ops_sym (wd_rowScalingField_mem_ops e)) (fun σ l W w x hx => ?_) fun _ W w e' => contractOp_wd_rowScalingField e e' (w.2 e') fun x _ t _ =>
    ⟨1, one_ne_zero, by simp [eulerC_apply, euler, scaleLatticeAlong]⟩
  rw [char_zero, one_mul, ← Forms.smul_apply, ← map_smul, wd_apply hx, wd_apply (σ.mem hx)]
  refine wirtinger_of_linear_relation e _ (σ.mem hx) hx ?_
  filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ -1 by simp)] with t p
  rw [add_smul_rowScalingField, add_smul_rowScalingField, Forms.smul_apply, ← w _ (Capelli.scaleLatticeAlong_mem hx fun h => p (by linear_combination h))]
  simp only [scaleLatticeAlong, Capelli.qRow_rescale σ.c_ne]
  have := σ.c_ne
  congr 2; ext <;> simp [rescale, -mul_eq_mul_left_iff]; field_simp

def vary : FormOperator n := (wd e rowScalingField + ((n - 1 : ℕ) : ℂ) • 1) * discardDyTerms

theorem discardDyTerms_ops : discardDyTerms ∈ ops n := strip_eq (n := n) ▸ Capelli.strip_mem
theorem vary_ops : vary e ∈ ops n := mul_mem (add_mem (wd_rowScalingField_mem_ops e) (Subalgebra.smul_mem _ (one_mem _) _)) discardDyTerms_ops
theorem vary_good : vary e ∈ good n 0 := good_mul (add_mem (wd_rowScalingField_mem_good e) (Submodule.smul_mem _ _ good_one)) discardDyTerms_good

theorem discardDyTerms_vary (W : Forms n) : discardDyTerms (vary e W) = vary e W := by
  have b (e) : iY e (discardDyTerms W) = 0 := by
    have s (e) (V : Forms n) : iY e (iY e V) = 0 := LinearMap.congr_fun (contractOp_sq e _) V
    cases e <;> simp [discardDyTerms, s, iY_anticomm false true]
  have c (e') : iY e' (wd e rowScalingField (discardDyTerms W)) = 0 := contractOp_wd_rowScalingField e e' (b e') fun x hx t z => ⟨t, z, by
    rintro (a | a); exacts [by simp, by simpa [timesG, qRow, Capelli.qC, dualP] using congrFun (Capelli.qRow_scaleLatticeAlong t hx) a]⟩
  have z (e') : iY e' (vary e W) = 0 := by simp [vary, b, c]
  simp [discardDyTerms, ac_apply ((ac_comm _ _).trans (ac_dY_iY _ _)), z]

def Der (Φ Ψ : ℂ → Forms n) : Prop := ∀ t, ∀ x ∈ dom n, wirtingerDeriv e (Φ · x) t 1 = Ψ t x

theorem smoothFam_extend (W : Forms n) : SmoothFam fun t : ℂ => extend (exp t) W := fun z hz =>
  ContDiffAt.comp (g := fun z : ℂ × Point n => extend z.1 W z.2) (f := fun z : Point n × ℂ => (exp z.2, z.1)) z
    ((Capelli.bdd_joint (W := fun _ : Unit => W) (.const isOpen_dom W.smooth)).base.smooth () _ ⟨exp_ne_zero _, hz⟩) (by fun_prop)

theorem wirtinger_comp_holomorphic {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : Y → E} {g : X → Y} {g' : X →L[ℂ] Y} {x} (f : DifferentiableAt ℝ F (g x)) (h : HasFDerivAt g g' x) (v) :
    wirtingerDeriv e (fun y => F (g y)) x v = wirtingerDeriv e F (g x) (g' v) := by
  have : fderiv ℝ (fun y => F (g y)) x = _ := (f.hasFDerivAt.comp x (h.restrictScalars ℝ)).fderiv
  simp [wirtingerDeriv, this]

theorem der_extend (W : Forms n) : Der e (fun t => extend (exp t) W) fun t => extend (exp t) (vary e W) := fun t x hx => by
  have m := Capelli.retract_mem hx (exp_ne_zero t)
  have z := hx.2
  have r : HasDerivAt (fun t => retract (exp t) x) (rowScalingField (retract (exp t) x)) t := by
    convert (((hasDerivAt_exp t).div_const (detAt x)).smul_const (rowScalingField x)).const_add (retract 0 x) using 1
    · ext <;> simp [Capelli.retract_eq, rowScalingField]; ring
    · have : qRow (retract (exp t) x) = (exp t / detAt x) • qRow x := Capelli.qRow_scaleLatticeAlong (x := Capelli.addRow _ x) _ hx |>.trans (by
        congr 1)
      ext <;> simp [rowScalingField, this]; simp [Capelli.retract_eq]; ring
  have p : HasDerivAt (fun t => (exp t / detAt x) ^ (n - 1)) ((n - 1 : ℕ) * (exp t / detAt x) ^ (n - 1)) t :=
    (((hasDerivAt_exp t).div_const (detAt x)).fun_pow (n - 1)).congr_deriv (by cases n - 1 <;> simp [pow_succ, mul_assoc])
  have d := p.differentiableAt.restrictScalars ℝ
  have q (e) := wirtinger_comp_holomorphic e (F := ContinuousLinearMap.id ℂ ℂ) differentiableAt_id p.hasFDerivAt 1
  simp only [wirtinger_linear, ContinuousLinearMap.id_apply] at q
  have d' : DifferentiableAt ℝ (fun t => tw true ((exp t / detAt x) ^ (n - 1))) t := (contDiff_tw true (k := 1)).differentiable (by simp) _ |>.comp t d
  simp only [Capelli.extend_apply _ _ hx, strip_eq, discardDyTerms_vary, Capelli.jac_apply, mul_pow, ← map_pow, ← tw_true]
  rw [wirtingerDeriv_smul (d.fun_mul d') (F := fun t => discardDyTerms W (retract (exp t) x)) (((discardDyTerms W).smooth.diff m).comp t (r.differentiableAt.restrictScalars ℝ)),
    wirtinger_comp_holomorphic e (g := fun t => retract (exp t) x) ((discardDyTerms W).smooth.diff m) r.hasFDerivAt, wirtingerDeriv_mul d d', wirtinger_tw, q, q]
  cases e <;> simp [vary, wd_apply m] <;> module

def fam (n : ℕ) : Subalgebra ℂ (FormOperator n) where
  carrier := {B | ∀ Φ : ℂ → Forms n, SmoothFam Φ → SmoothFam (B <| Φ ·) ∧ ∀ e Ψ, Der e Φ Ψ → Der e (B <| Φ ·) (B <| Ψ ·)}
  mul_mem' a b Φ s := ⟨(a _ (b Φ s).1).1, fun e _ d => (a _ (b Φ s).1).2 e _ ((b Φ s).2 e _ d)⟩
  add_mem' a b Φ s := ⟨fun z m => ((a Φ s).1 z m).add ((b Φ s).1 z m), fun e Ψ d t x hx =>
    (wirtingerDeriv_add (((a Φ s).1.contDiff hx).differentiable (by simp) t) (((b Φ s).1.contDiff hx).differentiable (by simp) t) e 1).trans
      (congrArg₂ (· + ·) ((a Φ s).2 e Ψ d t x hx) ((b Φ s).2 e Ψ d t x hx))⟩
  algebraMap_mem' c Φ s := ⟨s.op (algebraMap_mem _ c), fun e Ψ d t x hx =>
    (wirtinger_const_smul ((s.contDiff hx).differentiable (by simp) t) c e 1).trans (congrArg (c • ·) (d t x hx))⟩

theorem wirtinger_prod_eq_add (s : SmoothFam Φ) (hx : x ∈ dom n) (t v) (c : ℂ) :
    wirtingerDeriv e (fun z : Point n × ℂ => Φ z.2 z.1) (x, t) (v, c) = wirtingerDeriv e (Φ t) x v + tw e c • wirtingerDeriv e (Φ · x) t 1 := by
  have d := (s (x, t) hx).differentiableAt (by simp)
  rw [show (v, c) = (v, 0) + c • ((0, 1) : Point n × ℂ) by simp, wirtinger_add_right, wirtinger_smul_right]
  exact congrArg₂ (· + tw e c • ·) (wirtinger_eq_of_eq_on_line d ((Φ t).smooth.diff hx) (by simp) e)
    (wirtinger_eq_of_eq_on_line d ((s.contDiff hx).differentiable (by simp) t) (by simp) e)

theorem diffOps_fam : diffOps n ≤ fam n := Algebra.adjoin_le fun B m Φ s => by
  have s' := s.op (Algebra.subset_adjoin m)
  refine ⟨s', fun e Ψ d t x hx => ?_⟩
  have f := (s.contDiff hx).differentiable (by simp) t
  obtain ⟨k, rfl⟩ | ⟨A, rfl⟩ | ⟨e', X, rfl⟩ := m
  · exact (wirtinger_const_smul f (k x) e 1).trans (congrArg (k x • ·) (d t x hx))
  · exact (wirtinger_clm_comp A f e 1).trans (congrArg A (d t x hx))
  have o : ∀ᶠ z : Point n × ℂ in 𝓝 (x, t), z.1 ∈ dom n := (isOpen_dom.preimage continuous_fst).mem_nhds hx
  have y : DifferentiableAt ℝ (fun z : Point n × ℂ => (X z.1, (0 : ℂ))) (x, t) :=
    (DifferentiableAt.comp (g := X.toFun) (x, t) (X.smooth.diff hx) differentiableAt_fst).prodMk (differentiableAt_const _)
  have a := wirtinger_wirtinger (s (x, t) hx) y e e' (0, 1)
  have b := wirtinger_wirtinger (Y := fun _ => (0, 1)) (s (x, t) hx) (differentiableAt_const _) e' e (X x, 0)
  rw [wirtinger_of_affine_on_line (u := 0) y (by simp), wirtingerDeriv_congr (G := fun z => wd e' X (Φ z.2) z.1)
    (o.mono fun z m => by simpa [wd_apply m] using wirtinger_prod_eq_add e' s m z.2 (X z.1) 0), wirtinger_prod_eq_add e s' hx, wirtingerSecondDeriv_symm (s _ hx)] at a
  have g : ContDiffAt ℝ ∞ (fderiv ℝ fun z : Point n × ℂ => Φ z.2 z.1) (x, t) := (s _ hx).fderiv_right (by simp)
  replace g := g.differentiableAt (by simp)
  have c := wirtinger_comp_holomorphic e' (F := fun z => wirtingerDeriv e (fun z : Point n × ℂ => Φ z.2 z.1) z (0, 1)) (g := (·, t)) (x := x)
    (by unfold wirtingerDeriv; fun_prop) (hasFDerivAt_prodMk_left x t) (X x)
  rw [wirtinger_congr_dom (G := Ψ t) (fun y m => by simpa [d t y m] using wirtinger_prod_eq_add e s m t 0 1) hx] at c
  simpa [wd_apply hx e' X (Ψ t), c, b] using a

theorem conv_fam {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) (R : ℝ) : conv k R ∈ fam n := fun Φ s => by
  have f (z : (Point n × ℂ) × Flat n) (m : z.1.1 ∈ dom n) :
      ContDiffAt ℝ ∞ (fun z : (Point n × ℂ) × Flat n => Φ z.1.2 (glide 1 (R • z.2) z.1.1)) z :=
    ContDiffAt.comp (g := fun z : Point n × ℂ => Φ z.2 z.1) (f := fun z : (Point n × ℂ) × Flat n => (glide 1 (R • z.2) z.1.1, z.1.2)) z
      (s _ (by simpa)) ((contDiffAt_glide (z := z) (r := fun _ => 1) (v := fun z => R • z.2) (x := fun z => z.1.1) m).prodMk (by fun_prop))
  have g (v) (x : Point n) : glide 1 v x = shift v x := by simp [glide]
  simp only [g] at f
  have o := (isOpen_dom (n := n)).preimage (continuous_fst (Y := ℂ))
  refine ⟨fun z m => (k.contDiffAt_integral o f m).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds m) fun z m => conv_apply k R _ m),
    fun e Ψ d t x hx => ?_⟩
  let F (z : ℂ × Flat n) := Φ z.1 (shift (R • z.2) x)
  have h : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun z =>
    (f ((x, z.1), z.2) hx).comp (f := fun z : ℂ × Flat n => ((x, z.1), z.2)) z (by fun_prop)
  have i (u) := k.integrable_smul (F := fun v => fderiv ℝ F (t, v) (u, 0)) (by have := h.continuous_fderiv (by simp); fun_prop)
  have p (v u) : fderiv ℝ (fun t => Φ t (shift (R • v) x)) t u = fderiv ℝ F (t, v) (u, 0) := by
    have := ((h.differentiable (by simp) (t, v)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t v)).fderiv
    exact DFunLike.congr_fun this u
  have q := (k.deriv_integral (F := F) isOpen_univ (fun _ _ => h.contDiffAt) (Set.mem_univ t)).2
  simp only [conv_apply k R _ hx, ← d t _ ((shift_mem _ x).2 hx), wirtingerDeriv, p]
  erw [q, q, ← MeasureTheory.integral_smul, ← MeasureTheory.integral_sub (i _) ((i _).smul (tw e I)), ← MeasureTheory.integral_smul]
  congr 1; funext a; simp only [Pi.smul_apply]; module

theorem made_fam : made n ≤ fam n := by
  have o {B} (b : B ∈ ops n) := diffOps_fam (ops_le b)
  have k (R) : K₀ R ∈ fam n :=
    Subalgebra.smul_mem _ (mul_mem (mul_mem (o gauge_mem.1.1) (mul_mem (o lefschetz_mem) (conv_fam _ _))) (o gauge_mem.1.2)) _
  have a := o d₁_mem; have b := o d₂_mem
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | ⟨R, rfl | rfl⟩)
  · exact mul_mem a b
  · exact k R
  unfold hat
  exact sub_mem (add_mem (sub_mem (mul_mem (mul_mem a b) (k R)) (mul_mem (mul_mem a (k R)) b)) (mul_mem (mul_mem b (k R)) a))
    (mul_mem (mul_mem (k R) b) a)

theorem differentiable_detAt : Differentiable ℂ (detAt (n := n)) := by unfold detAt; simp only [Matrix.det_apply', Matrix.of_apply]; fun_prop

theorem exists_log (hx : x ∈ dom n) : ∃ l : Point n → ℂ, ContDiffAt ℝ ∞ l x ∧ HasFDerivAt l ((detAt x)⁻¹ • fderiv ℂ detAt x) x ∧
    ∀ y ∈ dom n, exp (l y) = detAt y := by
  have z := hx.2
  have m : (detAt x)⁻¹ * detAt x ∈ slitPlane := by simp [z]
  refine ⟨fun y => log (detAt x) + log ((detAt x)⁻¹ * detAt y), contDiffAt_const.add (ContDiffAt.comp (g := log) x
    ((contDiffAt_log m).restrict_scalars ℝ) (contDiffAt_const.mul contDiff_detAt.contDiffAt)), ?_, fun y h => by simp [exp_add, exp_log, z, h.2]⟩
  simpa [z] using (((differentiable_detAt x).hasFDerivAt.const_mul (detAt x)⁻¹).clog m).const_add (log (detAt x))

open Classical in
def diag (B : FormOperator n) : FormOperator n := if b : B ∈ fam n then .of (fun W x => B (extend (detAt x) W) x) (fun W x hx => by
  obtain ⟨l, s, -, e⟩ := exists_log hx
  exact (((b _ (smoothFam_extend W)).1 (x, l x) hx).comp (f := fun x => (x, l x)) x (contDiffAt_id.prodMk s)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_dom.mem_nhds hx) fun y m => by simp [e y m])) (by simp) (by simp) else 0

theorem diag_apply (b : B ∈ fam n) (W : Forms n) (x) : diag B W x = B (extend (detAt x) W) x := by
  by_cases hx : x ∈ dom n
  · simp only [diag, b, ↓reduceDIte]; exact FormOperator.of_apply hx
  · simp [Forms.apply_of_notMem _ hx]

theorem wirtinger_diag (b : B ∈ fam n) (W : Forms n) (hx : x ∈ dom n) (v) : wirtingerDeriv e (diag B W) x v =
    wirtingerDeriv e (B (extend (detAt x) W)) x v + tw e ((detAt x)⁻¹ * wirtingerDeriv false detAt x v) • diag B (vary e W) x := by
  obtain ⟨l, -, d, q⟩ := exists_log hx
  obtain ⟨s, k⟩ := b _ (smoothFam_extend W)
  have a := wirtinger_comp_holomorphic e (g := fun x => (x, l x)) ((s (x, l x) hx).differentiableAt (by simp)) ((hasFDerivAt_id x).prodMk d) v
  have c := wirtinger_comp_holomorphic false (F := ContinuousLinearMap.id ℂ ℂ) differentiableAt_id (differentiable_detAt x).hasFDerivAt v
  simp only [wirtinger_linear, ContinuousLinearMap.id_apply] at c
  refine (wirtinger_congr_dom (fun y m => by simp [diag_apply b, q y m]) hx e v).trans (a.trans ((wirtinger_prod_eq_add e s hx _ _ _).trans ?_))
  rw [k e _ (der_extend e W) _ x hx]
  simp [q x hx, diag_apply b, c]

end FormsAsCovers.Infinity.Thom
