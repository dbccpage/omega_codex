import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.BerezinMeans
import Mathlib.Analysis.PSeries

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Capelli (leafForms Mat)
open scoped MatrixGroups

variable {n m : ℕ}

theorem dil_zero_homog {B : FormOperator n} {k : ℕ} (b : B ∈ diffOps n) (h : B ∈ homog n k) (W) : dil 0 (B W) = (0 : ℂ) ^ k • B (dil 0 W) := Forms.ext fun x hx => by
  have s (W : Forms n) : SmoothFam fun t => dil t W := fun z m =>
    ((Bdd.dil_joint (W := fun _ : Unit => W) (.const isOpen_dom W.smooth)).base.smooth () z.swap ⟨trivial, m⟩).comp z (contDiffAt_snd.prodMk contDiffAt_fst)
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) ((s (B W)).contDiff hx).continuous
    ((Complex.continuous_ofReal.pow k).smul (((s W).op b).contDiff hx).continuous) fun t p => congrArg (· x) (h t p W)) 0

def topOf (X : Forms n) : Coef n := .of (fun x => dil 0 (contact false dualP (contact true dualP X)) x (dpIndices n))
  fun x hx => contDiffAt_pi.1 (Forms.smooth _ x hx) _

theorem topOf_eq (X : Forms n) (x) : topOf X x = topAt x (dil 0 X x) := by
  change dil 0 (contact false dualP (contact true dualP X)) x (dpIndices n) = _
  simp only [topAt, wedgeDelLogNormSq, dil_apply, contact_apply, dualP_zoom, ext₁, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, map_sum,
    map_smul, stretch_wedge, isA_idx, Sum.elim_inl, Pi.zero_apply, pow_zero, one_smul]

theorem exists_topOf (n) : ∃ B ∈ ops n, ∀ X x, topOf X x = B X (zoom 0 x) ∅ := by
  have k (s) (h : s ⊆ dpIndices n) : ∃ B ∈ ops n, ∀ X x, B X x ∅ = X x s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert a s m i =>
      obtain ⟨h, g⟩ := insert_subset_iff.1 h
      obtain ⟨B, b, k⟩ := i g
      obtain ⟨e, j, rfl⟩ : ∃ e j, a = idx e (.inl j) := by
        replace h := (mem_filter.1 h).2
        rcases a with (a | a) | a | a; exacts [⟨false, a, rfl⟩, absurd h one_ne_zero, ⟨true, a, rfl⟩, absurd h one_ne_zero]
      exact ⟨sortSign (idx e (.inl j)) s • (B * (Capelli.weyl e).ι (.inl j)), Subalgebra.smul_mem _ (mul_mem b ((Capelli.within_ops e).ι j)) _,
        by simp +contextual [k, Capelli.weyl, ExteriorFockSpace.contract_apply, m, sortSign, ← mul_assoc, ← prod_mul_distrib, ite_mul_ite]⟩
  obtain ⟨B, b, k⟩ := k _ subset_rfl
  have c (e) : contact e dualP ∈ ops n := contact_eq (n := n) e dualP ▸ wedgeOp_inl_mem e dualP_mem_invariants
  refine ⟨_, mul_mem b (mul_mem (c false) (c true)), fun X x => ?_⟩
  change dil 0 (contact false dualP (contact true dualP X)) x (dpIndices n) = _
  rw [dil_apply, stretch_apply, sum_eq_zero (by simp [dpIndices])]; simp [k]

theorem topOf_right (γ) (X : Forms n) (x) : topOf (right γ X) x = topOf X (rightAt γ x) := by
  obtain ⟨B, b, k⟩ := exists_topOf n
  rw [k, k, ← Module.End.mul_apply, ← right_ops γ b, Module.End.mul_apply, right_empty]
  congr 1; simp [rightAt, zoom_apply, Pi.zero_def]

theorem right_etaPow (γ k) : right γ (etaPow n k) = etaPow n k := (LinearMap.congr_fun (sym_right (etaPow_good k).1 γ) _).trans
  (congrArg (fubiniStudyForm ^ k : FormOperator n) (Forms.ext fun x hx => by simp [right_apply, oneForm_apply, hx, rightF]))

def IsProjective (φ : Coef n) : Prop := ∀ x ∈ dom n, ∀ c : ℂ, c ≠ 0 → ∀ a, φ (x.1, c • x.2.1, a) = φ x

variable {x : Point (m + 2)} {X : Forms (m + 2)} {φ ψ : Coef (m + 2)}

theorem topOf_ne (hx : x ∈ dom _) : topOf (etaPow _ (m + 1)) x ≠ 0 := fun h => etaPow_ne hx (k := m + 1) (by simp) <| by
  rw [topOf_eq, dil_etaPow] at h
  exact (isTop_etaPow.eq hx).trans (smul_eq_zero_of_left h _)

def density (X : Forms (m + 2)) : Coef (m + 2) := .of (fun x => (topOf (etaPow _ (m + 1)) x)⁻¹ * topOf X x)
  fun x hx => ((Coef.smooth _ x hx).inv (topOf_ne hx)).mul (Coef.smooth _ x hx)

theorem density_apply : density X x = (topOf (etaPow _ (m + 1)) x)⁻¹ * topOf X x := rfl

theorem dil_leaf {d} {X : Forms n} (l : X ∈ leafForms n d) : dil 0 X ∈ leafForms n d := by
  have k (e x) := (show IsHorizontalForm d (dil 0 X) from ⟨fun x s h => by simp [dil_apply, stretch_apply, l.2 _ s h], fun e => by
    simpa [(IsDifferentialOfDegree.id.hor l).2 e |> show eulerOp e ((1 : FormOperator n) X) = 0 → eulerOp e X = 0 from id] using (dil_zero_homog (B := eulerOp e) (k := 0)
      (by unfold eulerOp contractOp; exact sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _))
      (contractOp_homog (k := 0) e fun a t _ x => by cases a <;> simp [eulerC]) X).symm⟩).radial x e
  refine ⟨⟨fun c d e a b x s => ?_, fun x => by simpa [Norm.radial, idx] using k false x, fun x => by simpa [Norm.radial, idx] using k true x⟩,
    fun x s h => by simp [dil_apply, stretch_apply, l.2 _ s h]⟩
  have : zoom 0 (rescale c d x) = rescale c d (zoom 0 x) := by ext <;> simp [rescale]
  simp only [dil_apply, stretch_apply, this, ← l.1.invariant c d e a b (zoom 0 x) s]; ring

section

variable (l : X ∈ leafForms (m + 2) (2 * (m + 1)))
include l

theorem density_eq (hx : x ∈ dom _) : dil 0 X x = density X x • etaPow _ (m + 1) x := by
  have := topOf_ne hx
  rw [IsTop.eq ⟨dil_leaf l, by simp [dil_dil]⟩ hx, show etaPow _ (m + 1) x = _ from isTop_etaPow.eq hx, smul_smul]
  simp only [density_apply, topOf_eq, dil_etaPow, Nat.add_one_sub_one] at this ⊢; congr 1; field_simp

theorem density_projective : IsProjective (density X) := fun x hx c z a => by
  have m' : rescale c c⁻¹ x ∈ dom _ := ⟨smul_ne_zero z hx.1, hx.2⟩
  obtain ⟨s, p⟩ := Function.ne_iff.1 (etaPow_ne hx (k := m + 1) (by simp))
  have a := (dil_leaf l).1.invariant c c⁻¹ 1 (by simp) (by simp [z]) x s
  have b := (etaPow_leaf (n := m + 2) (m + 1)).1.invariant c c⁻¹ 1 (by simp) (by simp [z]) x s
  simp only [density_eq l hx, density_eq l m', Pi.smul_apply, smul_eq_mul] at a
  obtain ⟨B, -, k⟩ := exists_topOf (m + 2)
  exact .trans (by simp [density_apply, k, zoom_apply, rescale]) (mul_right_cancel₀ p (by linear_combination a - density X (rescale c c⁻¹ x) * b) :
    density X (rescale c c⁻¹ x) = _)

end

def poissonWeight (m d : ℕ) : ℝ := (m + 1) / ((d + 1) * (d + m + 2))

theorem summable_poisson : Summable (poissonWeight m) :=
  (((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (m + 1 : ℝ)).of_nonneg_of_le
    (fun _ => by unfold poissonWeight; positivity) fun d => by rw [poissonWeight, ← div_eq_mul_inv, sq]; push_cast; gcongr <;> simp

theorem bdd_berezinMean (φ : Coef (m + 2)) : Bdd (dom _) 1 fun d => berezinMean φ (d + 1) := fun k =>
  (BoundedUpToOrder.berezinMean (φ := fun _ : Unit => φ) (Bdd.const isOpen_dom φ.smooth k)).reindex fun d => ((), d + 1)

def solve (φ : Coef (m + 2)) : Coef (m + 2) := .of (fun x => ∑' d, poissonWeight m d • berezinMean φ (d + 1) x)
  ((BoundedUpToOrder.tsum (w := 1) (k := 0) ((bdd_berezinMean φ).reindex (Prod.snd (α := Unit)) 0) summable_poisson fun _ => bdd_berezinMean φ).base.smooth ())

theorem solve_apply : solve φ x = ∑' d, poissonWeight m d • berezinMean φ (d + 1) x := rfl

theorem BoundedUpToOrder.solve {ι : Type} {w k} {φ : ι → Coef (m + 2)} (h : BoundedUpToOrder (dom _) w k fun i => φ i) : BoundedUpToOrder (dom _) w k fun i => solve (φ i) :=
  have b := h.berezinMean.reindex fun a : ι × ℕ => (a.1, a.2 + 1)
  (BoundedUpToOrder.tsum (w := w) (F := fun a => Thom.berezinMean (φ a.1) (a.2 + 1)) b (summable_poisson (m := m)) fun i => bdd_berezinMean (φ i)).congr fun _ _ _ => solve_apply

theorem berezinMean_projective (φ : Coef (m + 2)) (d) : IsProjective (berezinMean φ d) := fun x hx c z a => by
  have m' : (x.1, c • x.2.1, a) ∈ dom (m + 2) := ⟨smul_ne_zero z hx.1, hx.2⟩
  have := norm_ne_zero_iff.2 z
  have e (v : Euc m) : ‖inner ℂ v (unitDirection (pOf (x.1, c • x.2.1, a)))‖ = ‖inner ℂ v (unitDirection (pOf x))‖ := by
    rw [show pOf (x.1, c • x.2.1, a) = c • pOf x from rfl]; simp [unitDirection, z, pOf_ne hx, inner_smul_right, norm_smul]; field_simp
  rw [berezinMean, Coef.smul_apply, Coef.smul_apply, mean_apply, mean_apply]
  refine congrArg _ (MeasureTheory.integral_congr_ae (.of_forall fun v => ?_))
  dsimp only; rw [zonal_eq hx, zonal_eq m', e]

theorem solve_projective (φ : Coef (m + 2)) : IsProjective (solve φ) := fun x hx c z a => by simp only [solve_apply, berezinMean_projective φ _ x hx c z]

theorem del_del_solve_eq_berezinMean_sub (h : IsProjective φ) : del false (del true (mul (solve φ) (etaPow _ m))) = mul (berezinMean φ 0 - φ) (etaPow _ (m + 1)) := Forms.ext fun x hx => by
  have b := (bdd_berezinMean φ).scale (poissonWeight m)
  have s : Sums (fun d => (poissonWeight m d : ℂ) • mul (berezinMean φ (d + 1)) (etaPow _ m)) (mul (solve φ) (etaPow _ m)) :=
    ⟨⟨_, (summable_poisson (m := m)).mul_right 1, (b.smul' (.const isOpen_dom (etaPow _ m).smooth)).congr fun _ _ _ => by
      simp only [Forms.smul_apply, mul_apply, smul_smul, Complex.real_smul]⟩, fun x hx => by
      simpa only [Forms.smul_apply, mul_apply, smul_smul] using! (((b.index (w' := fun a : Unit × ℕ => (1 : Unit → ℝ) a.1 * poissonWeight m a.2) Prod.snd 1
        (by simp)).summable summable_poisson () hx).hasSum.smul_const (etaPow _ m x))⟩
  refine tendsto_nhds_unique (((s.op (ops_le (del_mem true))).op (ops_le (del_mem false))).sum x hx).tendsto_sum_nat
    ((((tendsto_berezinMean φ hx (h x hx · · 0)).const_sub (berezinMean φ 0 x)).smul_const (etaPow _ (m + 1) x)).congr fun N => ?_)
  rw [← sum_range_sub' (berezinMean φ · x), sum_smul]
  refine sum_congr rfl fun d _ => ?_
  have p (d) := Complex.ofReal_ne_zero.2 (moment_pos m d).ne'
  have q : (d + m + 2 : ℂ) ≠ 0 := by norm_cast
  have r : (d + 1 : ℂ) ≠ 0 := by norm_cast
  have e : (d + m + 2 : ℂ) * moment m (d + 1) = (d + 1) * moment m d := by exact_mod_cast moment_succ m d
  have := p d; have := p (d + 1)
  simp only [map_smul, Forms.smul_apply, poissonWeight, div_eq_inv_mul]; push_cast
  rw [mul_smul, berezinMean.eq_1 φ (d + 1)]
  simp only [map_smul, LinearMap.smul_apply, Forms.smul_apply, smul_comm (m + 1 : ℂ), del_del_mean_mul_etaPow φ hx, berezinMean, Coef.smul_apply, smul_eq_mul]
  match_scalars; field_simp; linear_combination mean φ d x * e

def harmonic (X : Forms (m + 2)) : Forms (m + 2) := mul (cut 1) (mul (berezinMean (density X) 0) (etaPow _ (m + 1)))

def primitive (X : Forms (m + 2)) : Forms (m + 2) := mul (cut 1) (mul (solve (density X)) (etaPow _ m))

theorem dil_primitive (l : X ∈ leafForms (m + 2) (2 * (m + 1))) : dil 0 (X + d₁ (d₂ (primitive X)) - harmonic X) = 0 := by
  have c {φ} (h : IsProjective φ) (k) : dil 0 (mul (cut 1) (mul φ (etaPow (m + 2) k))) = mul φ (etaPow _ k) := Forms.ext fun x hx => by
    rw [dil_apply, mul_apply, cut_one (by simp [rho_zoom]), one_smul, mul_apply, map_smul, ← dil_apply, dil_etaPow, mul_apply, ← h x hx 1 one_ne_zero 0]
    simp [zoom_apply]
  simp only [d₁, d₂, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, dil_zero_homog (k := 0) (ops_le (del_mem _)) (del_level _),
    dil_zero_homog (k := 1) (ops_le (theta_mem _)) (theta_homog _), primitive, harmonic, c (solve_projective _), c (berezinMean_projective _ _)]
  exact Forms.ext fun x hx => by simp [del_del_solve_eq_berezinMean_sub (density_projective l), density_eq l hx]

theorem right_primitive (γ) (X : Forms (m + 2)) : right γ (primitive X) = primitive (right γ X) ∧ right γ (harmonic X) = harmonic (right γ X) := by
  have a (x) : density (right γ X) x = density X (rightAt γ x) := by simp only [density_apply, ← topOf_right, right_etaPow]
  have b (d x) : berezinMean (density (right γ X)) d x = berezinMean (density X) d (rightAt γ x) := by
    simp [berezinMean, mean_apply, a, zonal, linearCoef_apply, rightAt, Pi.zero_def]
  constructor <;> refine Forms.ext fun x _ => ?_ <;> rw [right_apply] <;>
    simp [primitive, harmonic, ← right_apply, right_etaPow, solve_apply, b, cut_apply, rho]

theorem IsProjective.leaf {d} {X : Forms n} {φ : Coef n} (h : IsProjective φ) (l : X ∈ leafForms n d) : mul (cut 1) (mul φ X) ∈ leafForms n d := by
  refine ⟨⟨fun c d e a b x s => ?_, fun x => ?_, fun x => ?_⟩, fun x s z => by simp [l.2 x s z]⟩
  · have z : c ≠ 0 := by rintro rfl; simpa [a] using congrArg norm b
    have i := l.1.invariant c d e a b x s
    simp only [mul_apply, Pi.smul_apply, mul_smul_comm, i, cut_apply, rho_rescale, b, norm_pow, a, one_pow, one_mul]
    by_cases hx : x ∈ dom n
    · rw [show φ (rescale c d x) = φ x from h x hx c z _]
    · simp [Forms.apply_of_notMem _ hx]
  all_goals simp only [mul_apply, smul_smul (cut 1 x), map_smul, smul_comm _ (cut 1 x * φ x), ← smul_sum, l.1.hol, l.1.anti, smul_zero]

theorem enough_primitive {B : FormOperator (m + 2)} (b : B ∈ ops _) : ∀ᶠ S in enough (m + 2), ∀ {N ht} {U : ℕ → Forms (m + 2)}, IsModerate N ht →
    (∀ B ∈ S, B ∈ under (fun _ => ht) U) → B ∈ under (fun _ => ht) (primitive <| U ·) ∧ B ∈ under (fun _ => ht) (harmonic <| U ·) := by
  obtain ⟨k, o⟩ := (exists_order (ops_le b) 0).exists
  obtain ⟨A, a, e⟩ := exists_topOf (m + 2)
  filter_upwards [boundedUpToOrder_right_of_finite_ops a k] with S s N ht U p u
  replace s := s (c := 1) (U := U) p (by simp) (by simpa using u)
  simp only [Pi.one_apply, one_mul] at s
  replace s : BoundedUpToOrder (dom _) _ k fun a : ℕ × SL(m + 2, ℂ) => density (right a.2 (U a.1)) :=
    ((s.comp (Bdd.const (f := zoom 0) isOpen_dom (fun _ _ => ((zoom 0).restrictScalars ℝ).contDiff.contDiffAt) k) fun K c s =>
      ⟨_, c.image (zoom 0).continuous, by rintro _ ⟨x, m, rfl⟩; exact (zoom_mem ..).2 (s m), fun _ => Set.mapsTo_image _ _⟩).times
      fun x hx => (Coef.smooth _ x hx).fun_inv (topOf_ne hx)).congr fun a x _ => by
        rw [density_apply, e (right a.2 (U a.1))]; rfl
  refine ⟨p.bounded (W := fun j => primitive (U j)) (fun _ => cut_within zero_le_one _) b (o ?_),
    p.bounded (W := fun j => harmonic (U j)) (fun _ => cut_within zero_le_one _) b (o ?_)⟩ <;> simp only [right_primitive]
  exacts [(BoundedUpToOrder.bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip (Bdd.const isOpen_dom (etaPow _ _).smooth k) s.solve).times (cut 1).smooth,
    (BoundedUpToOrder.bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip (Bdd.const isOpen_dom (etaPow _ _).smooth k) (s.berezinMean.reindex (·, 0))).times (cut 1).smooth]

end FormsAsCovers.Infinity.Thom
