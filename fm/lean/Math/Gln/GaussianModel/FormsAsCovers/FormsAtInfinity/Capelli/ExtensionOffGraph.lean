import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.LeftDerivations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.InvariantDifferentials

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Newton
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} {x : Point n} (b t : ℂ) (e : Bool)

def scaleLatticeAlong (x : Point n) : Point n := (fun i l => x.1 i l + (t - 1) * (x.2.1 i * qRow x l), x.2)

def addRow (x : Point n) : Point n := (x.1, x.2.1, x.2.2 + t • qRow x)

def retract (x : Point n) : Point n := scaleLatticeAlong (b / detAt x) (addRow (-yAt x) x)

lemma retract_eq (x : Point n) : retract b x =
    (fun i l => x.1 i l + (b / detAt x - 1) * (x.2.1 i * qRow x l), x.2.1, x.2.2 + -yAt x • qRow x) := rfl

lemma scaleLatticeAlong_g (x : Point n) : Matrix.of (scaleLatticeAlong t x).1 =
    (1 + Matrix.vecMulVec ((t - 1) • x.2.1) fun a => qC a x) * .of x.1 := by
  ext i l
  rw [Matrix.add_mul, Matrix.one_mul]
  simp [scaleLatticeAlong, qRow, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_sum, mul_assoc]

lemma detAt_scaleLatticeAlong (hx : x ∈ dom n) : detAt (scaleLatticeAlong t x) = t * detAt x := by
  rw [detAt, scaleLatticeAlong_g, Matrix.det_mul, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, dotProduct_comm, dotProduct, qC_dot hx]
  simp [detAt]

lemma qRow_scaleLatticeAlong (hx : x ∈ dom n) : qRow (scaleLatticeAlong t x) = t • qRow x := by
  ext l
  have : qRow (scaleLatticeAlong t x) l = ∑ a, qC a x * (x.1 a l + (t - 1) * (x.2.1 a * qRow x l)) := rfl
  have s : ∑ a, qC a x * ((t - 1) * (x.2.1 a * qRow x l)) = (∑ a, x.2.1 a * qC a x) * ((t - 1) * qRow x l) := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  simp only [this, mul_add, sum_add_distrib, s, qC_dot hx]
  change qRow x l + _ = t * qRow x l
  ring

lemma qRow_dot (hx : x ∈ dom n) {π} (h : Matrix.of x.1 *ᵥ π = x.2.1) : qRow x ⬝ᵥ π = 1 := by
  change ((fun a => qC a x) ᵥ* Matrix.of x.1) ⬝ᵥ π = 1
  rw [← Matrix.dotProduct_mulVec, h, dotProduct_comm]
  exact qC_dot hx

lemma yAt_addRow (hx : x ∈ dom n) : yAt (addRow t x) = yAt x + t := by
  obtain ⟨π, h⟩ := exists_period hx
  rw [yAt_of (x := addRow t x) hx h, yAt_of hx h]
  simp [addRow, qRow_dot hx h]

variable {t b}

lemma scaleLatticeAlong_mem (hx : x ∈ dom n) (z : t ≠ 0) : scaleLatticeAlong t x ∈ dom n :=
  ⟨hx.1, by rw [detAt_scaleLatticeAlong t hx]; exact mul_ne_zero z hx.2⟩

lemma yAt_scaleLatticeAlong (hx : x ∈ dom n) (z : t ≠ 0) : yAt (scaleLatticeAlong t x) = yAt x / t := by
  obtain ⟨π, h⟩ := exists_period hx
  rw [yAt_of (π := t⁻¹ • π) (scaleLatticeAlong_mem hx z), yAt_of hx h]
  · simp [scaleLatticeAlong, div_eq_inv_mul]
  have : (fun a => qC a x) ⬝ᵥ x.2.1 = 1 := (dotProduct_comm _ _).trans (qC_dot hx)
  rw [Matrix.mulVec_smul, scaleLatticeAlong_g, ← Matrix.mulVec_mulVec, h, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, this]
  simp [scaleLatticeAlong, sub_smul, z]

lemma detAt_retract (hx : x ∈ dom n) : detAt (retract b x) = b :=
  (detAt_scaleLatticeAlong (x := addRow _ x) _ hx).trans (div_mul_cancel₀ b hx.2)

lemma retract_mem (hx : x ∈ dom n) (z : b ≠ 0) : retract b x ∈ dom n := ⟨hx.1, by rwa [detAt_retract hx]⟩

lemma yAt_retract (hx : x ∈ dom n) (z : b ≠ 0) : yAt (retract b x) = 0 := by
  rw [retract, yAt_scaleLatticeAlong (x := addRow _ x) hx (div_ne_zero z hx.2), yAt_addRow _ hx]
  simp

lemma retract_self (hx : x ∈ dom n) (d : detAt x = b) (y : yAt x = 0) : retract b x = x := by
  simp [retract_eq, ← d, y, hx.2]

lemma retract_addRow (hx : x ∈ dom n) : retract b (addRow t x) = retract b x := by
  rw [retract_eq, retract_eq, yAt_addRow t hx]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change x.2.2 + t • qRow x + _ • qRow x = x.2.2 + _
  module

lemma retract_scaleLatticeAlong (hx : x ∈ dom n) (z : t ≠ 0) : retract b (scaleLatticeAlong t x) = retract b x := by
  rw [retract_eq, retract_eq, yAt_scaleLatticeAlong hx z, detAt_scaleLatticeAlong t hx, qRow_scaleLatticeAlong t hx]
  have := hx.2
  ext <;> simp only [scaleLatticeAlong, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp
  ring

lemma retract_rightBy (hx : x ∈ dom n) {h : Matrix (Fin n) (Fin n) ℂ} (d : h.det = 1) :
    retract b (rightBy h x) = rightBy h (retract b x) := by
  have q : qRow (rightBy h x) = qRow x ᵥ* h :=
    (Matrix.vecMul_vecMul (fun a => qC a x) (.of x.1) h).symm
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · refine (scaleLatticeAlong_g _ _).trans (.trans ?_ (congrArg (· * h) (scaleLatticeAlong_g _ _)).symm)
    rw [detAt_rightBy d]
    exact (Matrix.mul_assoc _ (Matrix.of x.1) h).symm
  · rw [retract_eq, retract_eq, q, rightInvariant_y h d x hx]
    simp only [rightBy, Matrix.add_vecMul, Matrix.smul_vecMul]

lemma βC_rescale (c d : ℂ) (x : Point n) (i) : βC i (rescale c d x) = d * βC i x := by
  simp [βC_apply, rescale, Matrix.smul_vecMul]

lemma qRow_rescale {c : ℂ} (z : c ≠ 0) (d) (x : Point n) : qRow (rescale c d x) = c⁻¹ • qRow x := by
  have l : (len (c • x.2.1) : ℂ) ^ 2 = conj c * c * (len x.2.1 : ℂ) ^ 2 := by
    simp [len_sq, mul_sum, mul_mul_mul_comm]
  have : conj c ≠ 0 := by simpa
  ext k
  simp only [qRow, qC_apply, rescale, inv_pow, l, Pi.smul_apply, smul_eq_mul, mul_sum, map_mul]
  exact sum_congr rfl fun a _ => by field_simp

lemma retract_rescale {c : ℂ} (z : c ≠ 0) (d) (x : Point n) :
    retract b (rescale c d x) = rescale c d (retract b x) := by
  have y : yAt (rescale c d x) = d * c * yAt x := by
    simp only [yAt_eq, βC_rescale]
    simp [rescale, mul_sum, mul_mul_mul_comm]
  rw [retract_eq, retract_eq, y, qRow_rescale z, show detAt (rescale c d x) = detAt x from rfl]
  ext <;> simp only [rescale, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp

def qRowCoef (l : Fin n) : Coef n := ∑ a, qC a * gC a l

@[simp] lemma qRowCoef_apply (l) (x : Point n) : qRowCoef l x = qRow x l := by simp [qRowCoef, qRow]

lemma contDiffAt_retract {z : ℂ × Point n} (h : z.2 ∈ dom n) :
    ContDiffAt ℝ ∞ (fun z : ℂ × Point n => retract z.1 z.2) z := by
  have c (k : Coef n) : ContDiffAt ℝ ∞ (fun z : ℂ × Point n => k z.2) z := (k.smooth _ h).comp z contDiffAt_snd
  have q (l) : ContDiffAt ℝ ∞ (fun z : ℂ × Point n => qRow z.2 l) z := by simpa using c (qRowCoef l)
  have y : ContDiffAt ℝ ∞ (fun z : ℂ × Point n => yAt z.2) z := by simpa using c yC
  exact (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun l => (c (gC i l)).add
    (((contDiffAt_fst.mul ((c detCoef).inv h.2)).sub contDiffAt_const).mul ((c (pC i)).mul (q l)))).prodMk
    (contDiffAt_snd.snd.fst.prodMk (contDiffAt_snd.snd.snd.add (y.neg.smul (contDiffAt_pi.2 q))))

variable (b)

def retracted : FormOperator n := .of (fun W x => W (retract b x)) (fun W => by
    obtain rfl | z := eq_or_ne b 0
    · exact Smooth.congr (F := fun _ => 0) (fun _ _ => contDiffAt_const) fun x hx =>
        W.apply_of_notMem fun h => h.2 (detAt_retract hx)
    exact fun x hx => (W.smooth _ (retract_mem hx z)).comp x (ContDiffAt.comp (f := fun x : Point n => (b, x)) x
      (contDiffAt_retract (z := (b, x)) hx) (by fun_prop)))
  (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

lemma retracted_apply (W : Forms n) (hx : x ∈ dom n) : retracted b W x = W (retract b x) := FormOperator.of_apply hx

def jac : Coef n := .of (fun x => (b / detAt x * conj (b / detAt x)) ^ (n - 1)) fun x hx => by
  have : ContDiffAt ℝ ∞ (fun x : Point n => b / detAt x) x := contDiffAt_const.mul (contDiff_detAt.contDiffAt.inv hx.2)
  exact (this.mul ((contDiff_tw true).contDiffAt.comp x this)).pow _

lemma jac_apply (x : Point n) : jac b x = (b / detAt x * conj (b / detAt x)) ^ (n - 1) := rfl

def ιq : FormOperator n := contractOp e (Sum.elim 0 qRowCoef)

lemma dy_eq_wedgeOp : (dy e : FormOperator n) = wedgeOp e (Sum.elim βC fun k => ∑ i, invEntryCoef k i * pC i) := FormOperator.ext fun W x _ => by
  simp only [dy, weyl_β]
  simp [wedgeOp, Weyl.e, Weyl.p, weyl, coord, smul_sum, smul_smul, sum_add_distrib, Finset.sum_smul]
  rw [sum_comm]
  simp [mul_comm]

lemma dy_mul_iota_q (e') : dy e * ιq e' = (if e' = e then 1 else 0) - ιq e' * (dy e : FormOperator n) := by
  refine eq_sub_of_add_eq ?_
  rw [dy_eq_wedgeOp, ιq, ← ac, ac_wedgeOp_contractOp, mul_congr (k := 1) fun x hx => ?_, map_one]
  have := qRow_dot hx (π := (Matrix.of x.1)⁻¹ *ᵥ x.2.1)
    (by rw [Matrix.mulVec_mulVec, Newton.mul_inv hx, Matrix.one_mulVec])
  rw [dotProduct_comm] at this
  simpa [dotProduct, Matrix.mulVec] using congrArg (tw e) this

lemma dy_anticomm (e') : dy e * dy e' = -(dy e' * dy e : FormOperator n) := by
  rw [dy_eq_wedgeOp, dy_eq_wedgeOp]; exact eq_neg_of_add_eq_zero_left (ac_wedgeOp ..)

lemma ιq_ιq (e') : ιq e * ιq e' = -(ιq e' * ιq e : FormOperator n) := eq_neg_of_add_eq_zero_left (ac_contractOp ..)

def strip : FormOperator n := ιq false * dy false * (ιq true * dy true)

lemma ιq_strip : ιq e * (strip : FormOperator n) = 0 := by
  have z (e) : ιq e * (ιq e : FormOperator n) = 0 := eq_zero_of_neg (ιq_ιq e e)
  have s : (strip : FormOperator n) = -(ιq false * ιq true * (dy false * dy true)) := by
    rw [strip, mul_assoc, ← mul_assoc (dy _), dy_mul_iota_q]; simp [mul_assoc]
  cases e
  · simp [s, ← mul_assoc, z]
  · rw [s, ιq_ιq false]; simp [← mul_assoc, z]

lemma dy_mul_dy_mul_strip : dy false * dy true * strip = (dy false * dy true : FormOperator n) := by
  have z (e) : dy e * (ιq e * dy e) = (dy e : FormOperator n) := by
    rw [← mul_assoc, dy_mul_iota_q, sub_mul, mul_assoc (ιq e), eq_zero_of_neg (dy_anticomm e e)]; simp
  rw [strip, ← mul_assoc, dy_anticomm false, neg_mul, mul_assoc (dy true), z, ← dy_anticomm, mul_assoc, z]

lemma strip_mem : strip ∈ ops n := by
  have m (e) : ιq e * dy e ∈ ops n := by
    have w := within_ops (n := n) e
    have : ιq e = (weyl (n := n) e).along (weyl e).ισ := FormOperator.ext fun W x _ => by
      simp [ιq, contractOp, Weyl.along, Weyl.ισ, weyl, coord, qRow, smul_sum, Finset.sum_smul, smul_smul]
      exact sum_comm
    rw [this]
    exact mul_mem (sum_mem fun a _ => mul_mem (w.q a) (w.ισ a))
      (sum_mem fun i _ => add_mem (mul_mem (w.β i) (w.ψ i)) (mul_mem (w.p i) (w.e i)))
  exact mul_mem (m _) (m _)

lemma strip_respecting {c d u : ℂ} (a : ‖u‖ = 1) (h : c * d = u ^ 2) :
    strip ∈ respecting (n := n) (rescale c d) (diag (factorOf c d u)) := by
  obtain ⟨c0, d0⟩ := ne_zero_of_phase a h
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (a ▸ one_ne_zero)
  have f (e) (a : Period n) : factorOf c d u (idx e a) = tw e (Sum.elim (fun _ => c) (fun _ => d) a / u) := by
    cases e <;> rfl
  have m (e) : ιq e * dy e ∈ respecting (n := n) (rescale c d) (diag (factorOf c d u)) := by
    intro W V v x hx
    have s : diag (factorOf c d u) (dy e W (rescale c d x)) = tw e (c * d / u) • dy e V x := by
      simp only [dy_eq_wedgeOp, wedgeOp_apply, map_sum, map_smul, diag_wedge, ← v x hx, smul_sum, smul_smul, f, ← map_mul]
      refine sum_congr rfl fun a _ => ?_
      congr 2
      obtain i | k := a
      · simp [βC_rescale]; ring
      · simp [rescale, mul_left_comm _ c, ← mul_sum]; ring
    refine smul_right_injective _ (show tw e (c * d / u) ≠ 0 by simp [c0, d0, u0]) ?_
    simp only [Module.End.mul_apply, ιq, contractOp_apply, map_sum, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_comm, ← map_smul, ← s, contract_diag, map_smul, smul_smul, smul_smul, f, ← map_mul, ← map_mul]
    congr 2
    obtain i | k := a <;> simp [qRow_rescale c0]
    field_simp
  exact mul_mem (m _) (m _)

lemma strip_degree {W : Forms n} {k} (h : HasDegree k (W x)) : HasDegree k (strip W x) := by
  have m (e) {W : Forms n} (h : HasDegree k (W x)) : HasDegree k ((ιq e * dy e : FormOperator n) W x) := fun s ne => by
    rw [show ιq e * dy e = 1 - dy e * (ιq e : FormOperator n) by simp [dy_mul_iota_q]]
    simp [dy_eq_wedgeOp, ιq, wedgeOp_apply, contractOp_apply, h s ne, hasDegree_wedge_contract h _ _ s ne,
      -Fintype.sum_sum_type]
  exact m false (m true h)

def extend : FormOperator n := mul (jac b) * retracted b * strip

lemma extend_apply (W : Forms n) (hx : x ∈ dom n) : extend b W x = jac b x • strip W (retract b x) := by
  simp [extend, retracted_apply b _ hx]

variable {b} {W : Forms n}

theorem extend_degree {k} (h : ∀ x, HasDegree k (W x)) (x) : HasDegree k (extend b W x) := fun s ne => by
  by_cases hx : x ∈ dom n
  · simp [extend_apply b W hx, strip_degree (h _) s ne]
  · simp [Forms.apply_of_notMem _ hx]

theorem extend_slides (z : b ≠ 0) (l : IsLeafForm W) : Slides (extend b W) := by
  have c (x) (hx : x ∈ dom n) (e) : ∑ l, tw e (qRow x l) • contract (idx e (.inr l)) (strip W (retract b x)) = 0 := by
    have q : qRow (retract b x) = (b / detAt x) • qRow x := qRow_scaleLatticeAlong (x := addRow _ x) _ hx
    have := congrArg (fun B : FormOperator n => B W (retract b x)) (ιq_strip e)
    simpa [ιq, contractOp_apply, q, mul_smul, ← smul_sum, z, hx.2] using this
  rw [isLeafForm_iff] at l
  refine ⟨isLeafForm_iff.2 ⟨fun e => Forms.ext fun x hx => ?_, fun c d u a h x hx => ?_⟩, fun x hx t => ?_,
    fun x hx t ne => ?_, fun x hx e => ?_⟩
  · have i : ιE e = contractOp e (Sum.elim pC (-αC) : Period n → Coef n) := FormOperator.ext fun W x _ => by
      simp [ιE_apply, contractOp_apply, euler]
    have m (e') : Commute (ιE e) (ιq e' * dy e' : FormOperator n) := by
      have p : ιE e * ιq e' = -(ιq e' * ιE e : FormOperator n) := by
        rw [i]; exact eq_neg_of_add_eq_zero_left (ac_contractOp ..)
      have q : ιE e * dy e' = -(dy e' * ιE e : FormOperator n) := by
        refine eq_neg_of_add_eq_zero_right ?_
        rw [i, dy_eq_wedgeOp, ← ac, ac_wedgeOp_contractOp, mul_congr (k := 0) fun x _ => ?_]
        · simp
        rw [Coef.bar_apply, Coef.zero_apply, map_eq_zero]
        simp [βC, sum_mul, add_neg_eq_zero]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [Commute, SemiconjBy, ← mul_assoc, p, neg_mul, mul_assoc, q]; noncomm_ring
    have s := congrArg (fun B : FormOperator n => B W (retract b x)) ((m false).mul_right (m true)).eq
    change ιE e (strip W) _ = strip (ιE e W) _ at s
    rw [l.1, map_zero, ιE_apply] at s
    have r (a) : euler (retract b x) a = euler x a + yAt x * Sum.elim (0 : Fin n → ℂ) (qRow x) a := by
      cases a <;> simp [euler, retract_eq]
      ring
    simp only [r, map_add, add_smul, sum_add_distrib, map_mul, mul_smul, ← smul_sum] at s
    rw [ιE_apply, extend_apply b W hx]
    simp only [map_smul, smul_comm _ (jac b x), ← smul_sum]
    rw [eq_sub_of_add_eq s]
    simp [c x hx]
  · have c0 := (ne_zero_of_phase a h).1
    rw [extend_apply b W hx, extend_apply b W ((rescale_mem c0).2 hx), retract_rescale c0, map_smul,
      ← strip_respecting a h W W (l.2 c d u a h) _ (retract_mem hx z)]
    rfl
  · change extend b W (addRow t x) = _
    rw [extend_apply b W hx, extend_apply (x := addRow t x) b W hx, retract_addRow hx]
    rfl
  · change _ • extend b W (scaleLatticeAlong t x) = _
    rw [extend_apply b W hx, extend_apply b W (scaleLatticeAlong_mem hx ne), retract_scaleLatticeAlong hx ne, smul_smul, jac_apply,
      jac_apply, detAt_scaleLatticeAlong t hx, ← mul_pow, mul_mul_mul_comm, ← map_mul,
      show t * (b / (t * detAt x)) = b / detAt x by field_simp]
  · simp only [extend_apply b W hx, map_smul, smul_comm _ (jac b x), ← smul_sum, c x hx, smul_zero]

theorem extend_special (z : b ≠ 0) : extend b ∈ special n := by
  refine mul_mem (mul_mem (mul_special fun h d x _ => by simp only [jac_apply, detAt_rightBy d]) ?_)
    (ops_le_special strip_mem)
  refine mem_special.2 fun e k l ne => FormOperator.ext fun W x hx => ?_
  simp only [Module.End.mul_apply, R_apply e k l _ hx, retracted_apply b _ hx, R_apply e k l _ (retract_mem hx z)]
  congr 1
  refine wirtinger_eq_of_eq_on_line ((retracted b W).smooth.diff hx) (W.smooth.diff (retract_mem hx z)) (fun t => ?_) e
  have d := Matrix.det_transvection_of_ne k l ne t
  rw [add_rightField, add_rightField, retracted_apply b W (rightBy_mem d hx), retract_rightBy hx d]

theorem extend_graph (W : Forms n) (hx : x ∈ dom n) (d : detAt x = b) (y : yAt x = 0) :
    dyWedgeOperator false (dyWedgeOperator true (extend b W - W)) x = 0 := by
  have e : extend b W x = strip W x := by
    rw [extend_apply b W hx, retract_self hx d y, jac_apply, ← d, div_self hx.2]; simp
  have s := congrArg (fun B : FormOperator n => B W x) dy_mul_dy_mul_strip
  simp only [Module.End.mul_apply, dy_eq_wedgeOp, wedgeOp_apply] at s
  have t (V : Forms n) : dyWedgeOperator false (dyWedgeOperator true V) x = (detAt x * conj (detAt x)) • dy false (dy true V) x := by
    rw [dyWedgeOperator_eq, dyWedgeOperator_eq, dy_eq_wedgeOp false]
    simp only [Module.End.mul_apply, Newton.mul_apply, wedgeOp_apply, map_smul, smul_comm _ (detCoef.bar true x),
      ← smul_sum]
    simp [smul_smul, mul_comm]
  rw [map_sub, map_sub, Forms.sub_apply, t, t]
  simp only [dy_eq_wedgeOp, wedgeOp_apply, e, s, sub_self]

end FormsAsCovers.Infinity.Capelli
