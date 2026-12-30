import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.SmoothFormsLocal
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

open Filter Set Arakelov.Hodge Arakelov.Hodge.Ext Topology ComplexConjugate
open Complex (I)
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Ops
open Loc
variable {n : ℕ} {X : Type} [TopologicalSpace X] {M : Kahler n X}

theorem formInner_add_left (a b c : Ext (E n)) : ip (a + b) c = ip a c + ip b c := by
  simp [ip, add_mul, mul_add, Finset.sum_add_distrib]

theorem formInner_smul_left_conj (z : ℂ) (a c : Ext (E n)) : ip (z • a) c = conj z * ip a c := by
  simp only [ip, map_smul, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def ipL (a : Ext (E n)) : Ext (E n) →ₗ[ℂ] ℂ where
  toFun := ip a
  map_add' b c := by simp [ip, mul_add, Finset.sum_add_distrib]
  map_smul' z c := by
    simp only [ip, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem con_one (w : Cov n) : con w 1 = 0 := by simp [con, LinearMap.sum_apply]
theorem lam_one : lam (1 : Ext (E n)) = 0 := by simp [lam, LinearMap.sum_apply]

theorem loc_scale (c : Chart n X) (z : ℂ) (a : X → Ext (E n)) : c.loc (fun x => scale z (a x)) = fun t => scale z (c.loc a t) := by
  ext t; exact map_scale _ _ fun v => by simp [Chart.B]

theorem ext' {a b : M.Ω} (h : ∀ o, ∀ t ∈ (M.chart o).y.target, (M.chart o).loc a.1 t = (M.chart o).loc b.1 t) : a = b := by
  ext x
  rw [← back _ a.1 (M.mem x), h x _ ((M.chart x).y.map_source (M.mem x)), back _ _ (M.mem x)]

theorem scale_d' {α : E n → Ext (E n)} {x} (h : DifferentiableAt ℝ α x) (z : ℂ) :
    scale z (d α x) = ∑ i, ι ((coord (E n) i).comp (z • .id ℝ _)) * fderiv ℝ (fun x => scale z (α x)) x (Module.finBasis ℝ (E n) i) := by
  simp only [d, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (map_ι ..) (fderiv_linear ((scale z).toLinearMap.restrictScalars ℝ) h _).symm

theorem turn' {α : E n → Ext (E n)} {x} (h : ContDiffAt ℝ ∞ α x) (z : ℂ) :
    scale z (d α x) = (z.re : ℂ) • d (fun x => scale z (α x)) x + (z.im : ℂ) • scale I (d (fun x => scale (-I) (scale z (α x))) x) := by
  have k : ContDiffAt ℝ ∞ (fun x => scale (-I) (scale z (α x))) x := smooth_linear (scale (-I)).toLinearMap (smooth_linear (scale z).toLinearMap h)
  have e : (fun x => scale I (scale (-I) (scale z (α x)))) = fun x => scale z (α x) := by
    ext x; rw [scale_scale (scale z (α x))]; simp
  rw [scale_d' h.diff, scale_d' k.diff, e, d, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, ← map_smul, ← map_smul, ← map_add]
  congr 2
  ext1 v
  have e (w : Cov n) : w (z • v) = z.re * w v + z.im * w (I • v) := by conv_lhs => rw [← z.re_add_im, add_smul, mul_smul]; simp
  exact e (coord (E n) i)

theorem det_pos (c : Chart n X) (t) : 0 < (c.B t).det := by
  have : (c.B t).det = Algebra.norm ℝ (LinearMap.det ((c.T (c.y.symm t)).symm.toLinearEquiv.toLinearMap)) := LinearMap.det_restrictScalars
  rw [this, Algebra.norm_complex_eq]
  exact Complex.normSq_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

theorem contDiffAt_top_coefficient (a : M.Ω) (o) {t} (h : t ∈ (M.chart o).y.target) : ContDiffAt ℝ ∞ (fun t => top ((M.chart o).loc a.1 t)) t :=
  smooth_linear (ipL (om n ^ n)) (sm M a o h)

theorem contDiffAt_det_frame (T : St_top n) (o) {t} (h : t ∈ (M.chart o).y.target) : ContDiffAt ℝ ∞ (fun t => (((M.chart o).B t).det : ℂ)) t := by
  convert (contDiffAt_top_coefficient (M.k ^ n) o h).mul (contDiffAt_const (c := (top (om n ^ n))⁻¹)) using 1
  ext t
  rw [Chart.loc, T.top_map]
  simp [M.k_eq, T.ne]

theorem const_d (a : M.Ω) (x) : Ext.const ((M.D a).1 x) = 0 := by
  rw [← back _ (M.D a).1 (M.mem x), const_map, M.d_eq x a ((M.chart x).y.map_source (M.mem x))]
  simp [d]

theorem differential_differential_function {f} (h : M.Fn f) : M.D (M.D ⟨_, h⟩) = 0 := by
  refine ext' fun o t ht => ?_
  rw [M.d_eq o _ ht, d_congr (β := fun t => ι (fderiv ℝ (f ∘ (M.chart o).y.symm) t)) (((M.chart o).y.open_target.eventually_mem ht).mono fun _ k => loc_d h o k)]
  exact (d_d (contDiffAt_chart_of_smoothFunction h o ht)).trans (by simp [Chart.loc])

@[elab_as_elim] theorem ind (L : M.Local) {P : M.Ω → Prop} (fn : ∀ f (h : M.Fn f), P ⟨_, h⟩) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ f (h : M.Fn f) a, P a → P (M.D ⟨_, h⟩ * a)) (a) : P a := L.induction P fn add mul a

theorem congr_mem {a b : X → Ext (E n)} (h : a ∈ M.Ω) (e : ∀ x, b x = a x) : b ∈ M.Ω := (funext e : b = a) ▸ h

variable [CompactSpace X] [T2Space X]

theorem mem' (a) (h : ∀ o, ∀ t ∈ (M.chart o).y.target, ContDiffAt ℝ ∞ ((M.chart o).loc a) t) : a ∈ M.Ω :=
  mem _ fun x => ⟨x, _, (M.chart x).y.open_target, M.mem x, (M.chart x).y.map_source (M.mem x), fun t ht => (h x t ht).contDiffWithinAt⟩

theorem fn' (f : X → ℂ) (h : ∀ o, ∀ t ∈ (M.chart o).y.target, ContDiffAt ℝ ∞ (f ∘ (M.chart o).y.symm) t) : M.Fn f :=
  mem' _ fun o t ht => by rw [loc_fn]; exact smooth_fn (h o t ht)

theorem scale_mem (z : ℂ) (a : M.Ω) : (fun x => scale z (a.1 x)) ∈ M.Ω :=
  mem' _ fun o t ht => by rw [loc_scale]; exact smooth_linear (scale z).toLinearMap (sm M a o ht)

theorem bar_mem (a : M.Ω) : (fun x => bar (a.1 x)) ∈ M.Ω := by
  refine mem' _ fun o t ht => ?_
  have : FiniteDimensional ℝ (Ext (E n)) := Module.Finite.trans ℂ _
  convert (barReal (E := E n)).toContinuousLinearMap.contDiff.comp_contDiffAt t (sm M a o ht) using 1
  ext t
  exact map_bar ..

theorem const_fn (a : M.Ω) : M.Fn fun x => Ext.const (a.1 x) := by
  refine fn' _ fun o t ht => ?_
  convert smooth_linear (Ext.const (E := E n)).toLinearMap (sm M a o ht) using 1
  ext t
  exact (const_map ..).symm

theorem top_fn (T : St_top n) (a : M.Ω) : M.Fn fun x => top (a.1 x) := by
  refine fn' _ fun o t ht => ?_
  have p t : (((M.chart o).B t).det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (det_pos _ t).ne'
  convert ((contDiffAt_det_frame T o ht).inv (p t)).mul (contDiffAt_top_coefficient a o ht) using 1
  ext t
  rw [Chart.loc, T.top_map, ← mul_assoc, Pi.inv_apply, inv_mul_cancel₀ (p t), one_mul]
  rfl

variable (M) in
def S (z : ℂ) : M.Ω →ₐ[ℂ] M.Ω := (((scale z).compLeft X).comp M.Ω.val).codRestrict M.Ω (scale_mem z)

theorem S_eq (z) (a : M.Ω) : (S M z a).1 = fun x => scale z (a.1 x) := rfl

theorem dot_fn (J : ExteriorInnerProductProperties n) (T : St_top n) {w w' : X → Cov n} (h : (fun x => ι (w x)) ∈ M.Ω) (h' : (fun x => ι (w' x)) ∈ M.Ω) : M.Fn fun x => dot (w x) (w' x) := by
  obtain ⟨c, hc⟩ := T.trace
  refine congr_mem (SMulMemClass.smul_mem (-c) (top_fn T (M.k ^ (n - 1) * (S M (-I) ⟨_, h⟩ * ⟨_, h'⟩)))) fun x => ?_
  have e : ((w x).comp (-I • .id ℝ _)).comp (I • .id ℝ (E n)) = w x := by ext1 v; simp [smul_smul]
  have := hc (ι ((w x).comp (-I • .id ℝ _)) * (ι (w' x) * 1))
  rw [T.lam_ι, e, J.car] at this
  simp only [map_sub, map_mul, const_ι, zero_mul, map_smul, map_one, smul_eq_mul, mul_one, sub_zero, zero_sub] at this
  beta_reduce
  rw [neg_eq_iff_eq_neg.1 this]
  simp [S_eq, M.k_eq, smul_smul, scale]

theorem ι_df {f} (h : M.Fn f) : (fun x => ι (M.df f x)) ∈ M.Ω := congr_mem (M.D ⟨_, h⟩).2 fun x => (Loc.d_fn h x).symm

theorem con_mem (J : ExteriorInnerProductProperties n) (T : St_top n) (L : M.Local) (w : X → Cov n) (a : M.Ω) (h : (fun x => ι (w x)) ∈ M.Ω) : (fun x => con (w x) (a.1 x)) ∈ M.Ω := by
  induction a using ind L with
  | fn f hf => exact congr_mem (zero_mem _) fun x => by simp [con_one]
  | add a b p q => exact congr_mem (add_mem p q) fun x => by simp
  | mul f hf a p => exact congr_mem (sub_mem (mul_mem (dot_fn J T h (ι_df hf)) a.2) (mul_mem (ι_df hf) p)) fun x => by simp [Loc.d_fn hf, J.car]

theorem lam_mem (J : ExteriorInnerProductProperties n) (T : St_top n) (L : M.Local) (a : M.Ω) : (fun x => lam (a.1 x)) ∈ M.Ω := by
  induction a using ind L with
  | fn f hf => exact congr_mem (zero_mem _) fun x => by simp [lam_one]
  | add a b p q => exact congr_mem (add_mem p q) fun x => by simp
  | mul f hf a p =>
    exact congr_mem (sub_mem (mul_mem (ι_df hf) p) (con_mem J T L (fun x => (M.df f x).comp (I • .id ℝ _)) a
      (congr_mem (scale_mem I ⟨_, ι_df hf⟩) fun x => (map_ι ..).symm))) fun x => by simp [Loc.d_fn hf, T.lam_ι]

theorem smoothFunction_formInner (J : ExteriorInnerProductProperties n) (T : St_top n) (L : M.Local) (a : M.Ω) : ∀ b : M.Ω, M.Fn fun x => ip (a.1 x) (b.1 x) := by
  induction a using ind L with
  | fn f hf => exact fun b => congr_mem (mul_mem (bar_mem ⟨_, hf⟩) (const_fn b)) fun x => by simp [formInner_smul_left_conj, J.one, smul_smul, mul_comm]
  | add a a' p q => exact fun b => congr_mem (add_mem (p b) (q b)) fun x => by simp [formInner_add_left, add_smul]
  | mul f hf a p =>
    exact fun b => congr_mem (p ⟨_, con_mem J T L (fun x => cj (M.df f x)) b (congr_mem (bar_mem ⟨_, ι_df hf⟩) fun x => (bar_ι _).symm)⟩)
      fun x => by simp [Loc.d_fn hf, J.adj]

theorem leibniz (a b : M.Ω) : M.D (a * b) = M.D a * b + S M (-1) a * M.D b := by
  refine ext' fun o t ht => ?_
  have e (a b : M.Ω) : (M.chart o).loc (a * b).1 = (M.chart o).loc a.1 * (M.chart o).loc b.1 := by ext t; simp [Chart.loc]
  have e' (a b : M.Ω) : (M.chart o).loc (a + b).1 = (M.chart o).loc a.1 + (M.chart o).loc b.1 := by ext t; simp [Chart.loc]
  rw [M.d_eq o _ ht, e, e', e, e, S_eq, loc_scale, d_mul (sm M a o ht).diff (sm M b o ht).diff, ← M.d_eq o _ ht, ← M.d_eq o _ ht]
  rfl

theorem sq (L : M.Local) (a : M.Ω) : M.D (M.D a) = 0 := by
  induction a using ind L with
  | fn f hf => exact differential_differential_function hf
  | add a b p q => simp [p, q]
  | mul f hf a p =>
    have e : S M (-1) (M.D ⟨_, hf⟩) = -M.D ⟨_, hf⟩ := by ext x; simp [S_eq, Loc.d_fn hf]
    rw [leibniz, differential_differential_function, e, zero_mul, zero_add, neg_mul, map_neg, leibniz, differential_differential_function, p]
    simp

theorem turn (z) (a : M.Ω) : S M z (M.D a) = (z.re : ℂ) • M.D (S M z a) + (z.im : ℂ) • S M I (M.D (S M (-I) (S M z a))) := by
  refine ext' fun o t ht => ?_
  have e (u v : ℂ) (a b : M.Ω) : (M.chart o).loc (u • a + v • b).1 t = u • (M.chart o).loc a.1 t + v • (M.chart o).loc b.1 t := by simp [Chart.loc]
  rw [e, S_eq, S_eq, loc_scale, loc_scale]
  beta_reduce
  rw [M.d_eq o _ ht, M.d_eq o _ ht, M.d_eq o _ ht, S_eq (-I), loc_scale, S_eq, loc_scale]
  exact turn' (sm M a o ht) z

theorem types (L : M.Local) : Submodule.span ℂ {a | ∃ p q, M.IsType p q a} = ⊤ := by
  refine eq_top_iff.2 fun a h => ?_
  clear h
  induction a using ind L with
  | fn f hf => exact Submodule.subset_span ⟨0, 0, fun z x => by simp⟩
  | add a b p q => exact add_mem p q
  | mul f hf a p =>
    induction p using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add]; exact add_mem p q
    | smul c _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ c p
    | mem a h =>
      obtain ⟨p, q, h⟩ := h
      let P (u : ℂ) : M.Ω := M.D ⟨_, hf⟩ + u • S M I (M.D ⟨_, hf⟩)
      have e u x : (P u * a).1 x = ι (part u (M.df f x)) * a.1 x := by
        change ((M.D ⟨_, hf⟩).1 x + u • scale I ((M.D ⟨_, hf⟩).1 x)) * _ = _
        rw [Loc.d_fn hf, scale, map_ι, ← map_smul, ← map_add]; rfl
      have : M.D ⟨_, hf⟩ * a = (2 : ℂ)⁻¹ • (P (-I) * a + P I * a) := by
        rw [← add_mul, ← smul_mul_assoc]; congr 1; simp only [P]; module
      rw [this]
      refine Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨p + 1, q, fun z x => ?_⟩) (Submodule.subset_span ⟨p, q + 1, fun z x => ?_⟩))
      · rw [e, map_mul, scale_part (by simp), h, smul_mul_smul_comm, show (z.re : ℂ) - -I * z.im = z by simp [Complex.ext_iff]]
        congr 1; ring
      · rw [e, map_mul, scale_part (by simp), h, smul_mul_smul_comm, show (z.re : ℂ) - I * z.im = conj z by simp [Complex.ext_iff]]
        congr 1; ring

end Ops

theorem s_ops : St_ops := fun n X _ _ _ _ _ M J T L => ⟨
  { S := Ops.S M
    Λ := ⟨⟨fun a => ⟨_, Ops.lam_mem J T L a⟩, fun a b => by ext x; simp⟩, fun c a => by ext x; simp⟩
    S_eq := fun _ _ _ => rfl
    Λ_eq := fun _ _ => rfl
    con_mem := Ops.con_mem J T L
    innerProductMem := Ops.smoothFunction_formInner J T L
    density := fun o => ⟨fun t ht => (Complex.reCLM.contDiff.comp_contDiffAt t (Ops.contDiffAt_det_frame T o ht)).contDiffWithinAt, Ops.det_pos _⟩
    leibniz := Ops.leibniz
    sq := Ops.sq L
    const := Ops.const_d
    turn := Ops.turn
    types := Ops.types L }⟩

end GeneralLinearForms.KahlerHodge
