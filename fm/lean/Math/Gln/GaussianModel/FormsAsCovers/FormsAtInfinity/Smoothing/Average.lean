import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.FrequencyClasses
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.GreenNewtonPotential

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix MeasureTheory
open scoped ContDiff

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {ι Ω : Type} [MeasurableSpace Ω] {x : Point n}

instance : Small Unit := { lam := 1, one_le := fun _ => le_rfl, eps := 1, pos := fun _ => one_pos, le := fun _ => le_rfl }

lemma contDiffAt_comp_hop (W : Forms n) (δ : ℂ) (y : Point n × Flat n) (h : y.1 ∈ dom n) :
    ContDiffAt ℝ ∞ (fun y : Point n × Flat n => W (hop (δ • y.2) y.1)) y := by
  have := smooth_Ph 0 ((), y.1, δ • y.2) h
  simp only [ScaledFlatTranslation, Nat.cast_zero, scalePow_zero, one_smul] at this
  exact (W.smooth _ (flatTranslate_mem_dom _ h)).comp y (this.comp (f := fun y : Point n × Flat n => (y.1, δ • y.2)) y (by fun_prop))

lemma contDiff_comp_flatTranslate (W : Forms n) (δ : ℂ) (h : x ∈ dom n) : ContDiff ℝ ∞ fun v => W (hop (δ • v) x) :=
  contDiff_iff_contDiffAt.2 fun v => (contDiffAt_comp_hop W δ (x, v) h).comp (f := fun v => (x, v)) v (by fun_prop)

def avg (k : Kernel n Ω) (δ : ℂ) : FormOperator n :=
  .of (fun W x => ∫ a, k.φ a • W (hop (δ • k.pos a) x) ∂k.μ)
    (fun W _ hx => k.contDiffAt_integral isOpen_dom (contDiffAt_comp_hop W δ) hx)
    (fun W V x hx => by
      simp only [Forms.add_apply, smul_add]
      exact integral_add (k.integrable_smul (contDiff_comp_flatTranslate W δ hx).continuous) (k.integrable_smul (contDiff_comp_flatTranslate V δ hx).continuous))
    fun c W x _ => by simp [← integral_smul, smul_comm c]

lemma avg_apply (k : Kernel n Ω) (δ W) (h : x ∈ dom n) : avg k δ W x = ∫ a, k.φ a • W (hop (δ • k.pos a) x) ∂k.μ := FormOperator.of_apply h

lemma IsSmoothFamily₂.slice {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {F : Pt ι n → U} (s : IsSmoothFamily₂ F) (i) (h : x ∈ dom n) :
    ContDiff ℝ ∞ fun v => F (i, x, v) :=
  contDiff_iff_contDiffAt.2 fun v => (s (i, x, v) h).comp (f := fun v => (x, v)) v (by fun_prop)

lemma IsSmoothFamily₂.plain {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {F : Pt ι n → U} (s : IsSmoothFamily₂ F) (i) :
    Smooth fun x => F (i, x, 0) := fun x h => (s (i, x, 0) h).comp (f := fun x : Point n => (x, (0 : Flat n))) x (by fun_prop)

def mirrorV (u : Flat n) : SmoothVectorField n := ⟨(mirror · u), (mirror_rough u).smooth_of_span_naturalFields.plain ()⟩

@[simp] lemma mirrorV_apply (u) : mirrorV u x = mirror x u := rfl

structure IsAvg (k : Kernel n Ω) (F : Pt ι n → ExteriorFockSpace (Idx n)) (V : ι → Forms n) : Prop where
  sm : IsSmoothFamily₂ F
  eq (i) : ∀ x ∈ dom n, V i x = ∫ a, k.φ a • F (i, x, k.pos a) ∂k.μ

variable {k : Kernel n Ω} {F G : Pt ι n → ExteriorFockSpace (Idx n)} {W V : ι → Forms n}

lemma IsSmoothFamily₂.exists_avg (s : IsSmoothFamily₂ F) (k : Kernel n Ω) : ∃ V, IsAvg k F V :=
  ⟨fun i => .of _ fun _ h => k.contDiffAt_integral (F := fun y => F (i, y)) isOpen_dom (fun y => s (i, y)) h, s, fun _ _ => Forms.of_apply⟩

namespace IsAvg

lemma congr (f : IsAvg k F V) (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) : IsAvg k G V :=
  ⟨f.sm.congr c, fun i x h => by simp only [f.eq i x h, fun v => c (i, x, v) h]⟩

lemma unique (f : IsAvg k F V) (g : IsAvg k F W) : V = W := funext fun i => Forms.ext fun x h => by rw [f.eq i x h, g.eq i x h]

lemma add (f : IsAvg k F V) (g : IsAvg k G W) : IsAvg k (fun z => F z + G z) (V + W) :=
  ⟨fun z h => (f.sm z h).add (g.sm z h), fun i x h => by
    simp only [smul_add, Pi.add_apply, Forms.add_apply, f.eq i x h, g.eq i x h]
    exact (integral_add (k.integrable_smul (f.sm.slice i h).continuous) (k.integrable_smul (g.sm.slice i h).continuous)).symm⟩

lemma neg (f : IsAvg k F V) : IsAvg k (fun z => -F z) (-V) :=
  ⟨fun z h => (f.sm z h).neg, fun i x h => by simp [f.eq i x h, integral_neg]⟩

lemma sub (f : IsAvg k F V) (g : IsAvg k G W) : IsAvg k (fun z => F z - G z) (V - W) := by
  simpa only [sub_eq_add_neg] using f.add g.neg

lemma zero : IsAvg k (fun _ : Pt ι n => 0) 0 := ⟨fun _ _ => contDiffAt_const, by simp⟩

lemma sum {κ} (s : Finset κ) {F : κ → Pt ι n → ExteriorFockSpace (Idx n)} {V : κ → ι → Forms n} (f : ∀ a, IsAvg k (F a) (V a)) :
    IsAvg k (fun z => ∑ a ∈ s, F a z) (∑ a ∈ s, V a) := by
  classical induction s using Finset.induction with
  | empty => exact zero
  | insert a s m h => simpa [m] using (f a).add h

lemma mul (f : IsAvg k F V) (c : ι → Coef n) : IsAvg k (fun z => c z.1 z.2.1 • F z) fun i => mul (c i) (V i) :=
  ⟨fun z h => (smooth_of_forall_smooth (fun i => (c i).smooth) z h).smul (f.sm z h), fun i x h => by
    simp [f.eq i x h, ← integral_smul, smul_comm (c i x)]⟩

lemma cliff (f : IsAvg k F V) (A : ExteriorFockSpace (Idx n) →L[ℂ] _) : IsAvg k (fun z => A (F z)) fun i => cliff A (V i) :=
  ⟨fun z h => (A.restrictScalars ℝ).contDiff.contDiffAt.comp _ (f.sm z h), fun i x h => by
    simp [f.eq i x h, ← A.integral_comp_comm (k.integrable_smul (f.sm.slice i h).continuous)]⟩

lemma clOp (f : IsAvg k F V) (o e) (c : ι → Period n → Coef n) :
    IsAvg k (fun z => clAt o e (F z) (c z.1 · z.2.1)) fun i => clOp o e (c i) (V i) := by
  convert sum univ fun a => (f.cliff (cl o e a)).mul fun i => (c i a).bar e using 1
  · rfl
  · ext1; simp [Tail.clOp, -Fintype.sum_sum_type]

lemma wd (f : IsAvg k F V) (e) (X : ι → SmoothVectorField n) : IsAvg k (fun z => der e F z (X z.1 z.2.1, 0)) fun i => wd e (X i) (V i) := by
  have s (c : ℂ) : IsSmoothFamily₂ fun z : Pt ι n => fderiv ℝ (fun y => F (z.1, y)) z.2 (c • X z.1 z.2.1, 0) := fun z h =>
    ((f.sm z h).fderiv_right (by simp)).clm_apply (((smooth_of_forall_smooth (fun i => (X i).smooth) z h).const_smul c).prodMk contDiffAt_const)
  have o := s 1; simp only [one_smul] at o
  simp only [der, wirtingerDeriv, Prod.smul_mk, smul_zero]
  refine ⟨fun z h => ((o z h).sub ((s _ z h).const_smul _)).const_smul _, fun i x h => ?_⟩
  rw [wd_apply h, wirtinger_congr_dom (f.eq i) h, wirtingerDeriv]
  simp only [(k.deriv_integral (F := fun y => F (i, y)) isOpen_dom (fun y => f.sm (i, y)) h).2, smul_comm (k.φ _), integral_smul]
  congr 1
  simp only [smul_sub, smul_comm (k.φ _)]
  rw [← integral_smul]
  exact (integral_sub (k.integrable_smul (o.slice i h).continuous) ((k.integrable_smul ((s _).slice i h).continuous).smul (tw e .I))).symm

end IsAvg

variable [Small ι] {a t j l : ℤ} {d : ℕ}

lemma Span.shifted {X : Pt ι n → Point n} (s : Span (naturalFields ι n) X) (d : ℕ) : (Span (naturalFields ι n) fun z => X (z.1, z.2.1, 0)) ∧
    Span (naturalFields ι n) fun z => (pw d z.1)⁻¹ • (X (z.1, ScaledFlatTranslation d z, 0) - X (z.1, z.2.1, 0)) := by
  induction s with
  | mem m =>
    obtain ⟨ξ, rfl⟩ := m; obtain ⟨A, _, k⟩ := exists_mats (ι := ι) (n := n) d
    refine ⟨.mem ⟨ξ, rfl⟩, (IsPointSymbol.mk ((k false).1.mul (.const (gm ξ))) ((k false).1.mulVec (.const ξ.2.1)) (.const 0)).rough.congr fun z h => ?_⟩
    have : gm (ScaledFlatTranslation d z) = gm z.2.1 * _ := ((k false).2.2 z h).1
    rw [inv_smul_eq_iff₀ (pw_ne_zero₂ _ _)]
    apply point_ext₂ <;> simp [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_mulVec, smul_mulVec]
    module
  | zero => simpa using Span.zero
  | add _ _ f g => exact ⟨f.1.add g.1, (f.2.add g.2).congr fun _ _ => by module⟩
  | smul c _ f =>
    refine ⟨f.1.smul c.plain, ((f.2.smul c.plain).add ((f.1.add (f.2.smul (symbol_scalePow (j := d) (by omega)))).smul (c.plain.moved d))).congr fun z _ => ?_⟩
    simp only [smul_inv_smul₀ (pw_ne_zero₂ d z.1)]; module
  | congr _ c f => exact ⟨f.1.congr fun z h => c _ h, f.2.congr fun z h => by rw [c _ (Ph_mem_dom d h), c (z.1, z.2.1, 0) h]⟩

abbrev J (a t : ℤ) (d : ℕ) (j : ℤ) (F : Pt ι n → ExteriorFockSpace (Idx n)) : Prop :=
  Span {F | ∃ W ∈ cls a t j, F = fun z : Pt ι n => W z.1 (ScaledFlatTranslation d z)} F

lemma isAvg (k : Kernel n Ω) (d : ℕ) (W : ι → Forms n) : IsAvg k (fun z => W z.1 (ScaledFlatTranslation d z)) fun i => avg k (pw d i) (W i) :=
  ⟨fun z h => contDiffAt_comp_hop (W z.1) (pw d z.1) z.2 h, fun _ _ h => avg_apply _ _ _ h⟩

namespace J

lemma of (w : W ∈ cls a t j) : J a t d j fun z => W z.1 (ScaledFlatTranslation d z) := .mem ⟨W, w, rfl⟩
lemma sm (f : J a t d j F) : IsSmoothFamily₂ F := Span.sm f fun _ ⟨W, _, e⟩ => e ▸ fun z h => contDiffAt_comp_hop (W z.1) (pw d z.1) z.2 h
lemma mono (f : J a t d j F) (h : l ≤ j := by omega) : J a t d l F := f.trans fun _ ⟨_, w, e⟩ => e ▸ of (cls_mono w)

lemma scale (f : J a t d j F) (l) : J a t d (j + l) fun z => pw l z.1 • F z :=
  f.map false (fun z u => pw l z.1 • u) (by simp) (fun _ _ _ => smul_comm ..) fun _ ⟨_, w, e⟩ => e ▸ of (pw_smul_mem_cls w l)

lemma bdd (f : J a t d j F) : Bdd fun z => pw (-j) z.1 * F z ∅ := by
  induction f with
  | mem m =>
    obtain ⟨W, w, rfl⟩ := m
    exact fun H => let ⟨K, k⟩ := exists_within_Ph (ι := ι) (n := n) d H; (cls_bdd w K).imp fun _ c z w => c _ (k z w)
  | zero => exact (Sym.const 0).bdd.congr (by simp)
  | add _ _ f g => exact (f.add g).congr (by simp [mul_add])
  | smul c _ f => exact (c.bdd.mul f).congr (by simp [mul_left_comm])
  | congr _ c f => exact f.congr fun z h => by rw [c z h]

lemma along {X} (w : W ∈ cls a t j) (s : Span (naturalFields ι n) X) (e) : J a t d (j - a) fun z => wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) (X z) :=
  (s.moved_rough d).map e (fun z => wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z)) (fun _ => wirtinger_add_right e) (fun _ => wirtinger_smul_right e) (by
    rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩
    exact (of ((Gen.basic (.rough e ξ)).cls w)).congr fun z h => by rw [wd_apply (Ph_mem_dom d h)]; rfl)

lemma along_tame {X} (w : W ∈ cls a t j) (s : Span (moved d (flats ι n)) X) (e) : J a t d (j - t) fun z => wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) (X z) :=
  s.map e (fun z => wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z)) (fun _ => wirtinger_add_right e) (fun _ => wirtinger_smul_right e) (by
    rintro _ ⟨_, ⟨u, v, rfl⟩, rfl⟩
    exact (of ((Gen.tame e (mk 0 u v)).cls w)).congr fun z h => by simp [lie, wd_apply (Ph_mem_dom d h)])

lemma der_eq {z : Pt ι n} (h : z.2.1 ∈ dom n) (e u) : der e (fun z => W z.1 (ScaledFlatTranslation d z)) z u =
    wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) (der false (ScaledFlatTranslation d) z u) + wirtingerDeriv (!e) (W z.1) (ScaledFlatTranslation d z) (der true (ScaledFlatTranslation d) z u) :=
  wirtinger_comp (u := fun y => ScaledFlatTranslation d (z.1, y)) ((W z.1).smooth.diff (Ph_mem_dom d h)) ((smooth_Ph d).diff h) e u

lemma der_moved (w : W ∈ cls a t j) (e c) : J a t d (j - a + d) fun z => der e (fun z => W z.1 (ScaledFlatTranslation d z)) z (field c z) -
    wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) (tameAt (lam z.1) (ScaledFlatTranslation d z) c.1 + natAt (lam z.1) (ScaledFlatTranslation d z) c.2.1) := by
  choose N r q using fun e => der_scaledFlatTranslation_field (ι := ι) d e c
  refine (scale ((along w (r false) e).add (along w (r true) (!e))) d).congr fun z h => ?_
  rw [der_eq h, q _ z h, q _ z h]; simp [wirtinger_add_right, wirtinger_smul_right]; abel

lemma der_flat (w : W ∈ cls a t j) (h : a ≤ t + d) (e u) : J a t d (j - t + d) fun z =>
    der e (fun z => W z.1 (ScaledFlatTranslation d z)) z (0, u) - pw d z.1 • wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) (mirror z.2.1 u) := by
  choose T N s r q using fun e => der_Ph_translation (ι := ι) d e u
  have f (e e' : Bool) := (along_tame w (s e') e).add (mono (l := j - t) (scale (along w (r e') e) d))
  refine (scale ((f e false).add (f (!e) true)) d).congr fun z h => ?_
  rw [der_eq h, q _ z h, q _ z h]; simp [wirtinger_add_right, wirtinger_smul_right]; abel

lemma derive (f : J a t d j F) (e c) (h : l ≤ j) (h' : l ≤ j - a + d) (g : ∀ W ∈ cls a t j, J a t d l fun z : Pt ι n =>
    wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) (tameAt (lam z.1) (ScaledFlatTranslation d z) c.1 + natAt (lam z.1) (ScaledFlatTranslation d z) c.2.1) + rot e (gm c.1) (W z.1 (ScaledFlatTranslation d z))) :
    J a t d l fun z => der e F z (field c z) + rot e (gm c.1) (F z) :=
  (Span.derive f e c (fun _ => -(rot e (gm c.1)).toLinearMap) fun F ⟨W, w, k⟩ => k ▸ ⟨(of w).sm, (of w).mono h,
    (((der_moved w e c).mono h').add (g W w)).congr fun _ _ => by simp; abel⟩).congr (by simp)

lemma rough (f : J a t d j F) (h : 0 ≤ a) (e ξ) : J a t d (j - a) fun z => der e F z (natAt (lam z.1) z.2.1 ξ, 0) :=
  (f.derive e (0, ξ, 0) (by omega) (by omega) fun W w => (of ((Gen.basic (.rough e ξ)).cls w)).congr fun z h => by
    simp [wd_apply (Ph_mem_dom d h)]).congr (by simp [field])

lemma tame (f : J a t d j F) (o : 0 ≤ t) (h : a ≤ t + d) (e ξ u) :
    J a t d (j - t) fun z => der e F z (tameAt (lam z.1) z.2.1 ξ, u) + rot e (gm ξ) (F z) :=
  (f.derive e (ξ, 0, u) (by omega) (by omega) fun W w => (of ((Gen.tame e ξ).cls w)).congr fun z h => by
    simp [lie, wd_apply (Ph_mem_dom d h)]).congr (by simp [field])

lemma cliff_moved (w : W ∈ cls a t j) (o e c) : J a t d (j + d) fun z =>
    clAt o e (W z.1 (ScaledFlatTranslation d z)) (per o (lam z.1) z.2.1 c) - clOp o e (periodCoef o (lam z.1) c) (W z.1) (ScaledFlatTranslation d z) := by
  obtain ⟨_, B, k⟩ := exists_mats (ι := ι) (n := n) d
  refine (scale (j := j) ((span_flat (S := .range fun c (z : Pt ι n) => per o (lam z.1) (ScaledFlatTranslation d z) c)
    ((k o).2.1.mulVec (.const (c ∘ .inl))) (.const 0) _ fun c => .mem ⟨c, rfl⟩).map e (fun z => clAt o e (W z.1 (ScaledFlatTranslation d z)))
      (fun _ => clAt_add _ _ _) (fun _ => clAt_smul _ _ _) ?_) d).congr fun z h => ?_
  · rintro _ ⟨c, rfl⟩
    exact (of (cls_mono ((Gen.basic (.cliff o e c)).cls w))).congr fun _ _ => by rw [clOp_apply]; rfl
  · rw [clOp_apply, sub_eq_iff_eq_add', ← tw_scalePow e, ← clAt_smul, ← clAt_add]; congr 1
    simp only [periodCoef_apply, per, LinearMap.coe_mk, AddHom.coe_mk, ((k o).2.2 z h).2]
    generalize (if o then (lam z.1 : ℂ) else _) = r; generalize (if o then (lam z.1 : ℂ)⁻¹ else _) = s
    ext (_ | _) <;> simp [Matrix.mul_add, add_mulVec, smul_mulVec]; ring

lemma cliff (f : J a t d j F) (o e c) : J a t d j fun z => clAt o e (F z) (per o (lam z.1) z.2.1 c) := by
  refine f.map false (fun z w => clAt o e w (per o (lam z.1) z.2.1 c)) (fun _ _ _ => by simp only [clAt, map_add, smul_add, sum_add_distrib])
    (fun _ c _ => by simp only [clAt, map_smul, smul_sum, tw_false, smul_comm c]) ?_
  rintro _ ⟨W, w, rfl⟩
  exact (((cliff_moved w o e c).mono (l := j)).add (of (cls_mono ((Gen.basic (.cliff o e c)).cls w)))).congr (by simp)

lemma turn (f : J a t d j F) {X} (s : Span (naturalFields ι n) X) (e) : J a t d j fun z => rot e (gm (X z) * (gm z.2.1)⁻¹) (F z) := by
  refine s.map e (fun z u => rot e (gm u * (gm z.2.1)⁻¹) (F z)) (by simp [Matrix.add_mul, rot_add]) (by simp [rot_smul]) ?_
  rintro _ ⟨ξ, rfl⟩
  refine (Span.sum univ fun b => (f.cliff false e (Sum.elim (Pi.single b 1) 0)).cliff true e (Sum.elim (gm ξ b) 0)).congr fun z _ => ?_
  simp [clAt, per_true, per_false, rot, cl, Matrix.mul_assoc, Matrix.mul_apply (M := gm z.2.1), smul_sum, sum_smul, smul_smul]
  rw [sum_comm_cycle]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have : (Pi.single (.inl b) 1 : Flat n) ∘ .inl = Pi.single b 1 := by ext; simp [Pi.single_apply]
  rw [mul_apply_eq_vecMul, this]; congr 1; simp; field_simp [lam_ne z.1]

theorem cls (f : J a t d j F) (v : IsAvg k F V) (h : 0 ≤ a ∧ 0 ≤ t ∧ a ≤ t + d := by omega) : V ∈ cls a t j := by
  refine cls_coind (fun j V => ∃ F, J a t d j F ∧ IsAvg k F V) ?_ ?_ ⟨F, f, v⟩
  · rintro j V l B ⟨F, f, v⟩ ((⟨c, s⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩) | ⟨e, ξ⟩)
    exacts [⟨_, mono (f.smul s), v.mul c⟩, ⟨_, mono (f.cliff o e c), v.clOp o e fun i => periodCoef o (lam i) c⟩,
      ⟨_, f.rough h.1 e ξ, v.wd e fun i => naturalVectorField (lam i) ξ⟩, ⟨_, f.tame h.2.1 h.2.2 e ξ 0, (v.wd e fun i => tameVectorField (lam i) ξ).add (v.cliff _)⟩]
  rintro j V ⟨F, f, v⟩ H
  obtain ⟨r, b⟩ := k.bounded; obtain ⟨C, c⟩ := f.bdd (max H r)
  refine ⟨∫ a, ‖k.φ a‖ * C ∂k.μ, fun ⟨i, x, _⟩ w => ?_⟩
  let L : ExteriorFockSpace (Idx n) →L[ℂ] ℂ := pw (-j) i • .proj ∅
  change ‖L (V i x)‖ ≤ _
  rw [v.eq i x w.1.mem, ← L.integral_comp_comm (k.integrable_smul (v.sm.slice i w.1.mem).continuous)]
  refine norm_integral_le_of_norm_le (k.integrable.norm.mul_const C) (.of_forall fun a => ?_)
  rw [map_smul]
  exact Kernel.norm_smul_le fun h => c (i, x, k.pos a) ⟨w.1.mono le_sup_left, le_sup_of_le_right (b a h)⟩

end J

variable (k)

theorem avg_gains (h : 0 ≤ a ∧ 0 ≤ t ∧ a ≤ t + d := by omega) : (fun i : ι => avg k (pw d i)) ∈ gains a t 0 :=
  fun _ W w => cls_mono ((J.of w).cls (isAvg k d W))

theorem avg_commutes {B : ι → FormOperator n} (b : Basic a l B) (h : 0 ≤ a ∧ 0 ≤ t ∧ a ≤ t + d := by omega) :
    B * (fun i => avg k (pw d i)) - (fun i => avg k (pw d i)) * B ∈ gains a t (l + d) := by
  intro j W w
  have s := isAvg k d fun i => B i (W i)
  rcases b with ⟨c, p⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩
  · refine J.cls (d := d) ((J.mono (J.scale ((J.of w).smul (p.moved d).neg) d)).congr fun z _ => ?_) (((isAvg k d W).mul c).sub s)
    simp only [Newton.mul_apply]; match_scalars; field_simp [pw_ne_zero₂ d z.1]; ring
  · exact J.cls (d := d) (J.cliff_moved w o e c).mono (((isAvg k d W).clOp o e fun i => periodCoef o (lam i) c).sub s)
  · refine J.cls (d := d) ((J.mono (J.der_moved w e (0, ξ, 0))).congr fun z m => ?_) (((isAvg k d W).wd e fun i => naturalVectorField (lam i) ξ).sub s)
    simp [field, wd_apply (Ph_mem_dom d m)]

theorem avg_smooths (φ : Bump n) (w : W ∈ cls a t j) (h : 0 ≤ a ∧ 0 ≤ t ∧ a ≤ t + d ∧ t ≤ d := by omega) :
    (fun i => avg φ.kernel (pw d i) (W i)) ∈ cls d t j := by
  let S (j : ℤ) : AddSubgroup (ι → Forms n) := .closure {V | ∃ (φ : Bump n) (F : _), J a t d j F ∧ IsAvg φ.kernel F V}
  let E (j : ℤ) : Set (Pt ι n → ExteriorFockSpace (Idx n)) :=
    {F | J a t d j F ∨ ∃ G e u, J a t d j G ∧ F = fun z => der e G z (0, u)}
  have flat {j G} (g : J (ι := ι) (n := n) a t d j G) (e u) : J a t d (j - t) fun z => der e G z (0, u) := by
    simpa using g.tame h.2.1 h.2.2.1 e 0 u
  have parts {j F} (f : Span (E j) F) (φ : Bump n) : ∀ c, Sym c → ∃ V ∈ S j, IsAvg φ.kernel (fun z => c z • F z) V := by
    have one {F} (f : J a t d j F) (φ : Bump n) : ∃ V ∈ S j, IsAvg φ.kernel F V :=
      (f.sm.exists_avg _).imp fun V v => ⟨AddSubgroup.subset_closure ⟨φ, F, f, v⟩, v⟩
    induction f with
    | mem m =>
      rcases m with f | ⟨G, e, u, g, -, rfl⟩ <;> intro c s
      · exact one (f.smul s) φ
      obtain ⟨V, m, v⟩ := one (g.smul s) (φ.der e u)
      obtain ⟨U, l, w⟩ := one (g.smul (s.der e (0, 0, u))) φ
      have : IsAvg φ.kernel (fun z => der e (fun z => c z • G z) z (0, u)) (-V) := ⟨(flat (g.smul s) e u).sm, fun i x o => by
        refine ((congrArg Neg.neg (v.eq i x o)).trans (φ.parts (v.sm.slice i o) e u).symm).trans ?_
        exact integral_congr_ae (.of_forall fun y => congrArg _ (wirtinger_eq_of_eq_on_line ((v.sm.slice i o).differentiable (by simp) _)
          (v.sm.diff (z := (i, x, y)) o) (by simp) e))⟩
      exact ⟨_, sub_mem (neg_mem m) l, (this.sub w).congr fun z o => by simp [der_smul s.sm g.sm o]⟩
    | zero => exact fun _ _ => ⟨0, zero_mem _, IsAvg.zero.congr (by simp)⟩
    | add _ _ f g =>
      intro c s; obtain ⟨_, m, f⟩ := f c s; obtain ⟨_, l, g⟩ := g c s
      exact ⟨_, add_mem m l, (f.add g).congr (by simp)⟩
    | smul u _ f => intro c s; simpa only [mul_smul] using f _ (s.mul u)
    | congr _ k f => exact fun c s => (f c s).imp fun _ f => ⟨f.1, f.2.congr fun z o => by rw [k z o]⟩
  have rough {j F} (f : J a t d j F) (e ξ) : Span (E (j + -d)) fun z => der e F z (natAt (lam z.1) z.2.1 ξ, 0) := by
    have inc {l F} (f : J a t d l F) (o : j + -d ≤ l) : Span (E (j + -d)) F := .mem (.inl (f.mono o))
    refine (Span.derive f e (0, ξ, 0) 0 ?_).congr (by simp [field])
    rintro _ ⟨W, w, rfl⟩
    let L (z : Pt ι n) (u : Point n) := der e (fun z => W z.1 (ScaledFlatTranslation d z)) z (u, 0)
    have add (z u v) : L z (u + v) = L z u + L z v := by simp [L, der, ← wirtinger_add_right]
    have smul (z) (c : ℂ) (u) : L z (c • u) = tw e c • L z u := by simp [L, der, ← wirtinger_smul_right]
    have turn {X} (s : Span (naturalFields ι n) X) := inc ((J.of w).turn s e) (by omega)
    refine ⟨(J.of w).sm, inc (.of w) (by omega), (((spans ξ).map e (fun z u => L z u + rot e (gm u * (gm z.2.1)⁻¹) (W z.1 (ScaledFlatTranslation d z)))
      (fun _ _ _ => by simp [add, Matrix.add_mul, rot_add]; abel) (fun _ _ _ => by simp [smul, rot_smul]) ?_).sub
      (turn (.mem ⟨ξ, rfl⟩))).congr (by simp [field, L])⟩
    rintro _ (⟨η, rfl⟩ | ⟨u, rfl⟩)
    · refine ((inc ((J.of w).tame h.2.1 h.2.2.1 e η 0) (by omega)).add
        (turn (IsPointSymbol.mk (IsVectorSymbol.outer nat_p (.const η.2.1)) (.const 0) (.const 0)).rough)).congr fun z o => ?_
      simp [L, Matrix.add_mul, rot_add, mul_vecMulVec, gm_nat o, pS, Matrix.mul_assoc, gm_inv o, add_assoc]
    refine .add ?_ (turn (mirror_rough u))
    have p : J a t d (j - a + d) _ := (mirror_rough u).map e (fun z u => L z u - wirtingerDeriv e (W z.1) (ScaledFlatTranslation d z) u)
      (fun _ _ _ => by simp only [add, wirtinger_add_right]; abel) (by simp [smul, wirtinger_smul_right, smul_sub]) (by
        rintro _ ⟨ξ, rfl⟩
        refine ((J.der_moved (d := d) w e (0, ξ, 0)).add ((J.along w ((Span.mem (S := naturalFields ι n) ⟨ξ, rfl⟩).shifted d).2 e).scale d)).congr fun _ _ => ?_
        simp [field, L, wirtinger_smul_right, wirtinger_sub_right, pw_ne_zero₂])
    have g := (J.of (d := d) w).scale (-d)
    refine (((inc p (by omega)).sub (inc ((J.der_flat w h.2.2.1 e u).scale (-d)) (by omega))).add
      (.mem (.inr ⟨_, e, u, g, rfl⟩))).congr fun z o => ?_
    have : der e (fun z => pw (-d) z.1 • W z.1 (ScaledFlatTranslation d z)) z (0, u) = pw (-d) z.1 • der e (fun z => W z.1 (ScaledFlatTranslation d z)) z (0, u) :=
      wirtinger_const_smul ((J.of w).sm.diff o) (pw (-d) z.1) _ _
    rw [this]; simp [smul_sub, scalePow_neg, pw_ne_zero₂]
  have lift {j V} (v : V ∈ S j) (M : AddSubgroup (ι → Forms n)) (B : ι → FormOperator n)
      (g : ∀ (φ : Bump n) F V, J a t d j F → IsAvg φ.kernel F V → (fun i => B i (V i)) ∈ M) : (fun i => B i (V i)) ∈ M :=
    AddSubgroup.closure_induction (k := {V | ∃ (φ : Bump n) (F : _), J a t d j F ∧ IsAvg φ.kernel F V})
      (p := fun V _ => (fun i => B i (V i)) ∈ M) (fun V ⟨φ, F, f, v⟩ => g φ F V f v)
      (by simp; exact zero_mem M) (fun _ _ _ _ a b => by simp; exact add_mem a b) (fun _ _ a => by simp; exact neg_mem a) v
  refine cls_coind (fun j V => V ∈ S j) (fun j V l B v b => lift v _ _ fun φ F V f v => ?_)
    (fun j V v => cls_bdd (lift v (cls a t j).toAddSubgroup 1 fun _ _ _ f v => f.cls v))
    (by exact AddSubgroup.subset_closure ⟨φ, _, .of w, isAvg _ d W⟩)
  rcases b with (⟨c, s⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩) | ⟨e, ξ⟩
  · exact AddSubgroup.subset_closure ⟨φ, _, J.mono (f.smul s), v.mul c⟩
  · exact AddSubgroup.subset_closure ⟨φ, _, J.mono (f.cliff o e c), v.clOp o e fun i => periodCoef o (lam i) c⟩
  · obtain ⟨U, m, u⟩ := parts (rough f e ξ) φ _ (.const 1)
    rwa [(v.wd e fun i => naturalVectorField (lam i) ξ).unique (u.congr (by simp))]
  · exact AddSubgroup.subset_closure ⟨φ, _, f.tame h.2.1 h.2.2.1 e ξ 0, (v.wd e fun i => tameVectorField (lam i) ξ).add (v.cliff _)⟩

end FormsAsCovers.Infinity.Tail
