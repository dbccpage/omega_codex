import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.WirtingerDerivatives

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Matrix
open scoped ContDiff ComplexConjugate

variable {n : ℕ} (v w : Flat n) (x : Point n) (p : Fin n → ℂ)

lemma ell_dot (a : Fin n) : ∑ j, ell p a j * p j = 0 := by
  by_cases h : p = 0
  · simp [h]
  have l : (len p : ℂ) ≠ 0 := by simpa using (len_pos h).ne'
  simp only [ell, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ← len_sq]
  simp [field]

lemma proj_dot (s : Fin n → ℂ) : ∑ j, proj p s j * p j = 0 := by
  simp only [proj, sum_mul]; rw [sum_comm]; simp [mul_assoc, ← mul_sum, ell_dot]

def generatorLinearMap : Flat n →ₗ[ℂ] Point n where
  toFun v := gen v p
  map_add' v w := by ext <;> simp [gen, proj, add_mul, sum_add_distrib, mul_add]
  map_smul' c v := by ext <;> simp [gen, proj, mul_assoc, ← mul_sum, mul_left_comm]

lemma gen_add : gen (v + w) p = gen v p + gen w p := map_add (generatorLinearMap p) v w
lemma gen_smul (c : ℂ) : gen (c • v) p = c • gen v p := map_smul (generatorLinearMap p) c v
lemma gen_neg : gen (-v) p = -gen v p := map_neg (generatorLinearMap p) v
lemma gen_eq_sum : gen v p = ∑ a, v a • gen (Pi.single a 1) p := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  exact (map_sum (generatorLinearMap p) _ _).trans (sum_congr rfl fun _ _ => gen_smul _ _ _)

def frameL : Point n →ₗ[ℂ] Point n where
  toFun := frameAt x
  map_add' v w := by ext <;> simp [frameAt, add_mul, sum_add_distrib]
  map_smul' c v := by ext <;> simp [frameAt, mul_assoc, ← mul_sum]

lemma frameAt_add (ξ η : Point n) : frameAt x (ξ + η) = frameAt x ξ + frameAt x η := map_add (frameL x) ξ η
lemma frameAt_smul (c : ℂ) (ξ : Point n) : frameAt x (c • ξ) = c • frameAt x ξ := map_smul (frameL x) c ξ
lemma frameAt_sum {ι} (s : Finset ι) (ξ : ι → Point n) :
    frameAt x (∑ i ∈ s, ξ i) = ∑ i ∈ s, frameAt x (ξ i) := map_sum (frameL x) ξ s

lemma flatVectorField_smul (c : ℂ) : flatVectorField (c • v) x = c • flatVectorField v x := by
  simp only [flatVectorField_apply, gen_smul, frameAt_smul]

lemma flatVectorField_add : flatVectorField (v + w) x = flatVectorField v x + flatVectorField w x := by
  simp only [flatVectorField_apply, gen_add, frameAt_add]

lemma flatVectorField_eq_sum : flatVectorField v x = ∑ a, v a • flatVectorField (Pi.single a 1) x := by
  simp only [flatVectorField_apply]; rw [gen_eq_sum]; simp only [frameAt_sum, frameAt_smul]

lemma shift_eq : shift v x = x + flatVectorField v x := rfl

def Along (p : Fin n → ℂ) (u : Point n) : Prop := ∃ r s : Fin n → ℂ, u = (fun i k => p i * r k, 0, s)

lemma Along.smul {p} {u : Point n} (h : Along p u) (c : ℂ) : Along p (c • u) := by
  obtain ⟨r, s, rfl⟩ := h
  exact ⟨c • r, c • s, by ext <;> simp [mul_left_comm]⟩

lemma along_flatVectorField : Along x.2.1 (flatVectorField v x) :=
  ⟨fun k => ∑ j, proj x.2.1 (fun a => v (.inl a)) j * x.1 j k, (flatVectorField v x).2.2, by
    ext <;> simp [flatVectorField_apply, frameAt, gen, mul_sum, mul_assoc]⟩

lemma Along.flatVectorField_add_of_along {x u : Point n} (h : Along x.2.1 u) (v : Flat n) : flatVectorField v (x + u) = flatVectorField v x := by
  obtain ⟨r, s, rfl⟩ := h
  have k (t : Fin n → ℂ) (c : ℂ) : ∑ j, proj x.2.1 t j * (x.2.1 j * c) = 0 := by
    simp [← mul_assoc, ← sum_mul, proj_dot]
  ext <;> simp [flatVectorField_apply, frameAt, gen, mul_add, sum_add_distrib, mul_assoc, ← mul_sum, k]

@[simp] lemma flatVectorField_shift : flatVectorField w (shift v x) = flatVectorField w x := (along_flatVectorField v x).flatVectorField_add_of_along w

lemma shift_shift : shift w (shift v x) = shift (v + w) x := by
  rw [shift_eq w, flatVectorField_shift, shift_eq, shift_eq, flatVectorField_add, add_assoc]

@[simp] lemma shift_zero : shift 0 x = x := by
  simpa [shift_eq] using flatVectorField_smul 0 x 0

@[simp] lemma shift_p : (shift v x).2.1 = x.2.1 := by simp [shift, frameAt, gen]

def nil : Matrix (Fin n) (Fin n) ℂ := .of (gen v p).1

lemma nil_eq : nil v p = vecMulVec p (proj p fun a => v (.inl a)) := rfl

lemma nil_mulVec : nil v p *ᵥ p = 0 := by
  ext i; simp [nil, gen, mulVec, dotProduct, mul_assoc, ← mul_sum, proj_dot]

lemma proj_vecMul_nil (s : Fin n → ℂ) : proj p s ᵥ* nil v p = 0 := by
  ext i; simp [nil, gen, vecMul, dotProduct, ← mul_assoc, ← sum_mul, proj_dot]

lemma nil_mul_nil : nil v p * nil w p = 0 := by
  rw [nil_eq w, mul_vecMulVec, nil_mulVec]; ext; simp

lemma shift_g : Matrix.of (shift v x).1 = (1 + nil v x.2.1) * .of x.1 := by
  rw [add_mul, one_mul]; rfl

lemma shift_α : (shift v x).2.2 = x.2.2 + proj x.2.1 (fun a => v (.inr a)) ᵥ* .of x.1 := rfl

@[simp] lemma detAt_shift : detAt (shift v x) = detAt x := by
  rw [detAt, shift_g, det_mul, nil_eq, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, proj_dot, detAt]

@[simp] lemma shift_mem : shift v x ∈ dom n ↔ x ∈ dom n := by simp [dom]

lemma shift_inv : (Matrix.of (shift v x).1)⁻¹ = (Matrix.of x.1)⁻¹ * (1 - nil v x.2.1) := by
  rw [shift_g, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (A := 1 + _) (B := 1 - nil v x.2.1)]
  simp [add_mul, mul_sub, nil_mul_nil]

variable {x}

lemma mul_inv (hx : x ∈ dom n) : Matrix.of x.1 * (Matrix.of x.1)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hx.2)

lemma inv_mul (hx : x ∈ dom n) : (Matrix.of x.1)⁻¹ * Matrix.of x.1 = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx.2)

lemma yAt_eq (x : Point n) : yAt x = ∑ i, βC i x * x.2.1 i := by
  rw [← yC_apply_eq_yAt, yC]; simp

lemma βC_shift (hx : x ∈ dom n) (i : Fin n) : βC i (shift v x) =
    βC i x + proj x.2.1 (fun a => v (.inr a)) i - yAt x * proj x.2.1 (fun a => v (.inl a)) i := by
  rw [βC_apply, shift_inv, shift_α, ← vecMul_vecMul, add_vecMul, vecMul_vecMul, mul_inv hx, vecMul_one,
    vecMul_sub, vecMul_one, add_vecMul, proj_vecMul_nil, add_zero, yAt_eq]
  simp only [βC_apply]
  generalize x.2.2 ᵥ* (Matrix.of x.1)⁻¹ = b
  simp [vecMul, dotProduct, nil, gen, sum_mul, mul_assoc]

lemma yAt_shift (hx : x ∈ dom n) : yAt (shift v x) = yAt x := by
  rw [yAt_eq]
  simp only [βC_shift v hx, shift_p, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc,
    ← mul_sum, proj_dot, ← yAt_eq]
  simp

lemma baseOf_shift (hx : x ∈ dom n) : baseOf (shift v x) = baseOf x := by simp [baseOf, yAt_shift v hx]
lemma size_shift (hx : x ∈ dom n) : size (shift v x) = size x := by simp [size, yAt_shift v hx]

lemma IsBase.shift {h : Coef n} (b : IsBase h) (hx : x ∈ dom n) : h (shift v x) = h x := by
  obtain ⟨H, _, e⟩ := b
  rw [e x hx, e _ ((shift_mem v x).2 hx), baseOf_shift v hx]

lemma contDiffAt_shift {z : Point n × Flat n} (h : z.1 ∈ dom n) :
    ContDiffAt ℝ ∞ (fun z : Point n × Flat n => shift z.2 z.1) z :=
  contDiffAt_fst.add (ContDiffAt.comp (g := fun z : Point n × Point n => frameAt z.1 z.2)
    (f := fun z : Point n × Flat n => (z.1, gen z.2 z.1.2.1)) z contDiff_frameAt.contDiffAt
    (contDiffAt_fst.prodMk (ContDiffAt.comp (g := fun z : Flat n × (Fin n → ℂ) => gen z.1 z.2)
      (f := fun z : Point n × Flat n => (z.2, z.1.2.1)) z (contDiffAt_gen h.1) (by fun_prop))))

lemma smooth_shift : Smooth (shift v) := fun x hx =>
  ContDiffAt.comp (g := fun z : Point n × Flat n => shift z.2 z.1) (f := fun x => (x, v)) x
    (contDiffAt_shift hx) (by fun_prop)

def move : FormOperator n := .of (fun W x => W (shift v x))
  (fun W x hx => (W.smooth _ ((shift_mem v x).2 hx)).comp x (smooth_shift v x hx))
  (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

@[simp] lemma move_apply (W : Forms n) (x) : move v W x = W (shift v x) := by
  by_cases hx : x ∈ dom n
  · exact FormOperator.of_apply hx
  · rw [Forms.apply_of_notMem _ hx, Forms.apply_of_notMem _ (by simpa using hx)]

lemma move_move : move v * move w = move (v + w) := FormOperator.ext fun W x _ => by simp [shift_shift]
@[simp] lemma move_zero : move (0 : Flat n) = 1 := FormOperator.ext fun W x _ => by simp

structure Parallel (X : SmoothVectorField n) : Prop where
  along : ∀ x, Along x.2.1 (X x)
  const : ∀ x u, Along x.2.1 u → X (x + u) = X x

lemma parallel_flatVectorField : Parallel (flatVectorField v) := ⟨along_flatVectorField v, fun _ _ h => h.flatVectorField_add_of_along v⟩

lemma parallel_dir (k : Fin n) : Parallel (constV (dir (.inr k))) :=
  ⟨fun x => ⟨0, Pi.single k 1, by ext <;> simp [dir]⟩, fun _ _ _ => rfl⟩

lemma parallel_slide (k : Fin n) : Parallel (slideVectorField (.inr k)) :=
  ⟨fun x => ⟨Pi.single k 1, 0, rfl⟩, by rintro x _ ⟨r, s, rfl⟩; simp [slide]⟩

variable {X Y : SmoothVectorField n}

lemma Parallel.move (h : Parallel X) (e) (v : Flat n) : Commute (wd e X) (move v) :=
  FormOperator.ext fun W x hx => by
    have s := (shift_mem v x).2 hx
    simp only [Module.End.mul_apply, wd_apply hx, move_apply, wd_apply s]
    refine wirtinger_eq_of_eq_on_line ((Newton.move v W).smooth.diff hx) (W.smooth.diff s) (fun t => ?_) e
    rw [move_apply, shift_eq, shift_eq, ((h.along x).smul t).flatVectorField_add_of_along, h.const _ _ (along_flatVectorField v x),
      add_right_comm]

lemma Parallel.commute (h : Parallel X) (k : Parallel Y) (e e') : Commute (wd e X) (wd e' Y) := by
  have z {X Y : SmoothVectorField n} (h : Parallel X) (k : Parallel Y) (e e') : wd e (Y.der e' X) = 0 :=
    wd_eq_zero e fun x hx => by
      rw [SmoothVectorField.der_apply, wirtinger_of_affine_on_line (u := 0) (Y.smooth.diff hx)
        fun t => by rw [k.const _ _ ((h.along x).smul t), smul_zero, add_zero], ite_self]
  exact sub_eq_zero.1 (by rw [wd_wd, z h k, z k h, sub_self])

lemma flatDeriv_commute (e e') : Commute (flatDeriv e v) (flatDeriv e' w) :=
  (parallel_flatVectorField v).commute (parallel_flatVectorField w) e e'

end FormsAsCovers.Infinity.Newton
