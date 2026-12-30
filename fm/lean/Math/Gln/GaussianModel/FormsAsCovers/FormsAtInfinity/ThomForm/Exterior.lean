import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.HadamardLemma
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ChernFormOnFlags
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset
open ExteriorAlgebra (ι)

variable {n j k : ℕ} (e e' : Bool) {A B : FormOperator n}

inductive IsForm : ℕ → FormOperator n → Prop
  | coef (h) : IsForm 0 (mul h)
  | zero {k : ℕ} : IsForm k 0
  | add {k : ℕ} {A B : FormOperator n} : IsForm k A → IsForm k B → IsForm k (A + B)
  | wedge {k : ℕ} {A : FormOperator n} (a) : IsForm k A → IsForm (k + 1) (cliff (wedge a) * A)

def dm (h : Coef n) : FormOperator n := del e * mul h - mul h * del e

def ddc (B : FormOperator n) : FormOperator n := ac (del false) (del true * B - B * del true)

theorem dm_eq_sum (h : Coef n) : dm e h = ∑ a, cliff (wedge (idx e a)) * mul (h.der e (constV (dir a))) := by
  simp only [dm, del, sum_mul, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [mul_assoc, wd_mul, ← mul_assoc (mul h), ← cliff_mul_comm]; noncomm_ring

theorem cliff_swap (a b : Idx n) : cliff (wedge a) * cliff (wedge b) = -(cliff (wedge b) * cliff (wedge a)) :=
  FormOperator.ext fun _ _ _ => ExteriorFockSpace.wedge_wedge ..

theorem del_wedge (a : Idx n) : del e * cliff (wedge a) = -(cliff (wedge a) * del e) := by
  simp only [del, sum_mul, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [mul_assoc, wd_cliff, ← mul_assoc, cliff_swap]; noncomm_ring

namespace IsForm

theorem sum {α} {s : Finset α} {A : α → FormOperator n} (h : ∀ a, IsForm k (A a)) : IsForm k (∑ a ∈ s, A a) :=
  sum_induction _ _ (fun _ _ => add) zero fun a _ => h a

theorem times (b : IsForm k B) (h) : IsForm k (mul h * B) := by
  induction b with
  | coef l => exact map_mul mul h l ▸ coef _
  | zero => simpa using zero
  | add _ _ a b => simpa [mul_add] using a.add b
  | wedge a _ b => rw [← mul_assoc, ← cliff_mul_comm, mul_assoc]; exact b.wedge a

theorem neg (b : IsForm k B) : IsForm k (-B) := by simpa using b.times (-1)

theorem mul (a : IsForm j A) (b : IsForm k B) : IsForm (k + j) (A * B) := by
  induction a with
  | coef l => exact b.times l
  | zero => simpa using zero
  | add _ _ a b => simpa [add_mul] using a.add b
  | wedge a _ b => exact b.wedge a

theorem swap (a : IsForm j A) (b : IsForm k B) : A * B = ((-1 : ℂ) ^ k) ^ j • (B * A) := by
  have s {A B : FormOperator n} {j} (a : IsForm j A) (c : ℂ) (m : ∀ h, Newton.mul h * B = B * Newton.mul h)
      (w : ∀ a, cliff (Infinity.wedge a) * B = c • (B * cliff (Infinity.wedge a))) : A * B = c ^ j • (B * A) := by
    induction a with
    | coef l => simp [m]
    | zero => simp
    | add _ _ a b => simp [mul_add, add_mul, a, b]
    | wedge a _ b => rw [mul_assoc, b, mul_smul_comm, ← mul_assoc, w, smul_mul_assoc, smul_smul, pow_succ, mul_assoc]
  refine s a _ (fun h => ?_) fun i => ?_
  · simpa using (s b (B := Newton.mul h) 1 (by simp [← map_mul, mul_comm]) (by simp [cliff_mul_comm])).symm
  · rw [s b (B := cliff (Infinity.wedge i)) (-1) (by simp [cliff_mul_comm]) fun a => by simp [cliff_swap a i], smul_smul, ← mul_pow]
    simp

theorem der (b : IsForm k B) : IsForm (k + 1) (del e * B - (-1 : ℂ) ^ k • (B * del e)) := by
  induction b with
  | coef l => rw [pow_zero, one_smul, ← dm, dm_eq_sum]; exact sum fun a => (coef _).wedge _
  | zero => simpa using zero
  | add _ _ a b => simpa [mul_add, add_mul, add_sub_add_comm] using a.add b
  | wedge a _ b =>
    convert (b.wedge a).neg using 1
    rw [← mul_assoc, del_wedge]; simp [mul_sub, pow_succ, mul_assoc]; abel

theorem isForm_ddc (b : IsForm (2 * k) B) : IsForm (2 * k + 2) (ddc B) := by
  simpa [pow_succ, Thom.ddc, ac] using (b.der true).der false

end IsForm

theorem isForm_one_wedgeDifferential (h : Coef n) : IsForm 1 (dm e h) := by simpa [dm] using (IsForm.coef h).der e

variable (h l : Coef n)

theorem wedgeDifferential_mul : dm e (h * l) = mul h * dm e l + mul l * dm e h := by
  rw [(IsForm.coef l).swap (isForm_one_wedgeDifferential e h)]; simp only [dm, map_mul, pow_zero, one_smul]; noncomm_ring

theorem ac_times : ac (del e) (mul h * B) = dm e h * B + mul h * ac (del e) B := by simp only [ac, dm]; noncomm_ring

theorem ac_del_dm : ac (del e) (dm e' h) = -ac (del e') (dm e h) := by
  have := ac_del_del (n := n) e e'
  simp only [ac, dm] at *
  linear_combination (norm := noncomm_ring) this * mul h - mul h * this

theorem ddc_mul_eq_anticommutator : ddc (mul h) = ac (del false) (dm true h) := rfl

theorem ddc_mul_coef_mul : ddc (mul (h * l)) = dm false h * dm true l + mul h * ddc (mul l) + (dm false l * dm true h + mul l * ddc (mul h)) := by
  simp only [ddc_mul_eq_anticommutator, wedgeDifferential_mul, ac_add_right, ac_times]

theorem ddc_add : ddc (A + B) = ddc A + ddc B := by simp only [ddc, ac]; noncomm_ring

theorem ddc_sum {α} (s : Finset α) (A : α → FormOperator n) : ddc (∑ a ∈ s, A a) = ∑ a ∈ s, ddc (A a) :=
  map_sum (AddMonoidHom.mk' ddc fun _ _ => ddc_add) A s

variable {h l} in
theorem differential_comp₂ {d : Coef n} {r : Point n → ℝ} {F F' : ℝ → ℝ} (a : ∀ x, h x = r x) (b : ∀ x, l x = F (r x))
    (c : ∀ x, d x = F' (r x)) (f : ∀ x ∈ dom n, HasDerivAt F (F' (r x)) (r x)) : dm e l = mul d * dm e h := by
  refine FormOperator.ext fun W x hx => ?_
  have s : DifferentiableAt ℝ r x := by simpa [Function.comp_def, a] using Complex.reCLM.differentiableAt.comp x (h.smooth.diff hx)
  have u := (Complex.ofRealCLM.hasFDerivAt.comp x s.hasFDerivAt).congr_of_eventuallyEq (f₁ := h) (.of_forall a)
  have v := (Complex.ofRealCLM.hasFDerivAt.comp x ((f x hx).comp_hasFDerivAt x s.hasFDerivAt)).congr_of_eventuallyEq
    (f₁ := l) (.of_forall b)
  have this (z) : wirtingerDeriv e l x z = d x * wirtingerDeriv e h x z := by simp [wirtingerDeriv, u.fderiv, v.fderiv, c]; ring
  simp [dm_eq_sum, Coef.der_apply, this, mul_smul, smul_sum]

def wv : (Idx n → ℂ) →ₗ[ℂ] Module.End ℂ (ExteriorFockSpace (Idx n)) := Fintype.linearCombination ℂ fun a => (wedge a).toLinearMap

theorem wv_anticomm (u v : Idx n → ℂ) (z) : wv u (wv v z) = -wv v (wv u z) := by
  simp only [wv, Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_sum,
    ← sum_neg_distrib, ContinuousLinearMap.coe_coe]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [ExteriorFockSpace.wedge_wedge]; module

variable (x : Point n)

def dyCovector : Idx n → ℂ := ∑ a, tw e (Sum.elim βC (fun k => ∑ i, invEntryCoef k i * pC i) a x) • Pi.single (idx e a) 1

abbrev Cov := (Idx n → ℂ) ⧸ Submodule.span ℂ (.range (dyCovector · x))

theorem value_eq (W : Forms n) : value x W = wv (dyCovector false x) (wv (dyCovector true x) (W x)) := by
  have (e) (W : Forms n) : wedgeDy e W x = wv (dyCovector e x) (W x) := by
    simp only [wedgeDy, wedgeOp_apply, dyCovector, map_sum, map_smul]; simp [wv]
  rw [value_apply, this, this]

theorem exists_rep : ∃ ρ : ExteriorAlgebra ℂ (Cov x) →ₐ[ℂ] Module.End ℂ (ExteriorFockSpace (Idx n)), ∀ a W,
    value x (cliff (wedge a) W) = ρ (ι ℂ (Submodule.mkQ _ (Pi.single a 1))) (value x W) := by
  obtain ⟨s, i⟩ := (Submodule.span ℂ (.range (dyCovector · x))).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have q (u : Idx n → ℂ) (z) : wv u (wv u z) = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • wv_anticomm u u z
  refine ⟨ExteriorAlgebra.lift ℂ ⟨wv ∘ₗ s, fun _ => LinearMap.ext (q _)⟩, fun a W => ?_⟩
  have z : Submodule.span ℂ (.range (dyCovector · x)) ≤ LinearMap.ker (wv.flip (value x W)) := Submodule.span_le.2 <| by
    rintro _ ⟨_ | _, rfl⟩ <;> simp [value_eq, q, wv_anticomm (dyCovector true x) (dyCovector false x)]
  have := z ((Submodule.Quotient.eq _).1 (LinearMap.congr_fun i (Submodule.mkQ _ (Pi.single a 1))))
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  rw [ExteriorAlgebra.lift_ι_apply]
  refine .trans ?_ this.symm
  simp only [LinearMap.flip_apply, value_eq, wv_anticomm (Pi.single a 1), map_neg, neg_neg]
  congr 2; simp [wv]

def Takes (B : FormOperator n) (z : ExteriorAlgebra ℂ (Cov x)) : Prop := ∀ W, value x (B W) = (exists_rep x).choose z (value x W)

def grad : Cov x := ∑ a, wirtingerDeriv e h x (dir a) • Submodule.mkQ _ (Pi.single (idx e a) 1)

namespace Takes

variable {x} {u v : ExteriorAlgebra ℂ (Cov x)}

theorem zero : Takes x 0 0 := fun _ => by simp
theorem one : Takes x 1 1 := fun _ => by simp
theorem add (a : Takes x A u) (b : Takes x B v) : Takes x (A + B) (u + v) := fun W => by simp [a W, b W]
theorem sub (a : Takes x A u) (b : Takes x B v) : Takes x (A - B) (u - v) := fun W => by simp [a W, b W]
theorem neg (a : Takes x A u) : Takes x (-A) (-u) := fun W => by simp [a W]
theorem mul (a : Takes x A u) (b : Takes x B v) : Takes x (A * B) (u * v) := fun W => by simp [a _, b W]

theorem sum {α} {s : Finset α} {A : α → FormOperator n} {u : α → ExteriorAlgebra ℂ (Cov x)} (a : ∀ i, Takes x (A i) (u i)) :
    Takes x (∑ i ∈ s, A i) (∑ i ∈ s, u i) := fun W => by simp [a _ W]

theorem times (a : Takes x A u) : Takes x (Newton.mul h * A) (h x • u) := fun W => by
  rw [map_smul, LinearMap.smul_apply, ← a W]; simp [value_eq]

end Takes

theorem takes_wedgeDifferential_grad : Takes x (dm e h) (ι ℂ (grad e h x)) := by
  simp only [dm_eq_sum, grad, map_sum, map_smul, cliff_mul_comm]
  exact .sum fun a => Takes.times (h.der e (constV (dir a))) ((exists_rep x).choose_spec _)

def pair (V : Type) [AddCommGroup V] [Module ℂ V] : V →ₗ[ℂ] V →ₗ[ℂ] Subalgebra.center ℂ (ExteriorAlgebra ℂ V) :=
  .mk₂ ℂ (fun u v => ⟨ι ℂ u * ι ℂ v, Subalgebra.mem_center_iff.2 fun z => by
    have s (u v : V) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) u v)
    induction z using ExteriorAlgebra.induction with
    | algebraMap c => exact Algebra.commutes ..
    | ι t => rw [← mul_assoc, s t, neg_mul, mul_assoc, s t]; noncomm_ring
    | mul _ _ a b => exact Commute.mul_left a b
    | add _ _ a b => exact Commute.add_left a b⟩)
    (fun _ _ _ => Subtype.ext (by simp [add_mul])) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp [mul_add])) fun _ _ _ => Subtype.ext (by simp)

theorem isWedge_pair (V : Type) [AddCommGroup V] [Module ℂ V] : IsWedge (pair V) := by
  refine ⟨fun u v => Subtype.ext (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)), fun u u' v => Subtype.ext ?_⟩
  change ι ℂ u * ι ℂ v * (pair V u' v).1 = 0
  rw [mul_assoc, Subalgebra.mem_center_iff.1 (pair V u' v).2]
  simp [pair, mul_assoc]

end FormsAsCovers.Infinity.Thom
