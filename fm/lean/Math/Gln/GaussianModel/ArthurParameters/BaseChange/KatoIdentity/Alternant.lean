import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LatticeCount
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open Matrix Cartan Finset
open scoped TensorProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} (μ ν : ι → ℤ) (v w : C.Weyl) (i : ι) (u : ℂ)

variable (ι) in
abbrev Poly := AddMonoidAlgebra ℂ (ι → ℤ)

def X : Poly ι := .single μ 1

@[simp] theorem X_zero : X (0 : ι → ℤ) = 1 := rfl
theorem X_add : X (μ + ν) = X μ * X ν := by simp [X]
theorem X_neg : X μ * X (-μ) = 1 := by simp [← X_add]
theorem X_sum {J : Type} (s : Finset J) (μ : J → ι → ℤ) : X (∑ j ∈ s, μ j) = ∏ j ∈ s, X (μ j) := by simp [X, AddMonoidAlgebra.prod_single]
@[simp] theorem coeff_X : (X μ).coeff ν = if μ = ν then 1 else 0 := Finsupp.single_apply

variable {μ} in
theorem X_ne (ne : μ ≠ 0) : X μ ≠ algebraMap ℂ _ u := fun e => by simpa [ne] using congr(($e).coeff μ)

@[elab_as_elim] theorem poly_induction {P : Poly ι → Prop} (p) (x : ∀ μ, P (X μ)) (add : ∀ p q, P p → P q → P (p + q)) (smul : ∀ (c : ℂ) p, P p → P (c • p)) :
    P p := AddMonoidAlgebra.induction_on p x add smul

def push (f : (ι → ℤ) →ₗ[ℤ] ι → ℤ) : Poly ι →ₐ[ℂ] Poly ι := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ f.toAddMonoidHom

@[simp] theorem push_X (f) : push f (X μ) = X (f μ) := by simp [push, X]

theorem coeff_push {f} (inj : Function.Injective (f : (ι → ℤ) →ₗ[ℤ] ι → ℤ)) (p) : (push f p).coeff (f μ) = p.coeff μ := by
  induction p using poly_induction <;> simp_all [inj.eq_iff]

def act : Poly ι →ₐ[ℂ] Poly ι := push w.wt

@[simp] theorem act_X : act w (X μ) = X (w.wt μ) := push_X ..
@[simp] theorem act_one (p) : act (1 : C.Weyl) p = p := by induction p using poly_induction <;> simp_all
theorem act_mul (p) : act (v * w) p = act v (act w p) := by induction p using poly_induction <;> simp_all

def sign : ℤ := w.wt.toLinearMap.det

theorem sign_mul : sign (v * w) = sign v * sign w := map_mul LinearMap.det v.wt.toLinearMap w.wt.toLinearMap
@[simp] theorem sign_one : sign (1 : C.Weyl) = 1 := LinearMap.det_id

@[simp] theorem sign_s : sign (C.s i) = -1 := by
  rw [sign, ← LinearMap.det_toMatrix']
  convert det_one_add_replicateCol_mul_replicateRow (ι := Unit) (-C.A i) (Pi.single i 1)
  · ext a b; simp [Root.refl_wt, Matrix.mul_apply, Pi.single_apply, one_apply, eq_comm, sub_eq_add_neg, apply_ite Neg.neg, ite_apply]
  · simp

theorem reg_pos : 0 < C.reg i := by
  have sum := congrFun (Equiv.sum_comp (.mulLeft (C.s i)) fun w => w.co C.reg)
  have zero : ∑ w : C.Weyl, w.co C.reg = 0 := C.dual.vecMul_injective (funext fun i => by
    have e := Equiv.sum_comp (.mulLeft (C.s i)) fun w => w.co C.reg
    simp only [Equiv.coe_mulLeft, Weyl.mul_co, ← map_sum] at e
    generalize ∑ w : C.Weyl, w.co C.reg = x at e
    simpa [Root.refl_co, Cartan.dual, vecMul_transpose, mulVec] using congrFun e i)
  have := sum_lt_sum (s := univ) (f := fun w : C.Weyl => w.co C.reg i) (fun w _ => IsDominant.co_le w (fun i => (C.A_reg_pos i).le) i)
    ⟨C.s i, mem_univ _, by simp [Root.refl_co, A_reg_pos]⟩
  rw [← Finset.sum_apply, zero, sum_const, nsmul_eq_mul] at this
  exact pos_of_mul_pos_right this (by simp)

variable (C) in
def low : Submodule ℂ (Poly ι) where
  carrier := {p | ∀ ν, 1 ⬝ᵥ C.reg < ν ⬝ᵥ C.reg → p.coeff ν = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

variable {μ} in
theorem X_mem_low (le : μ ⬝ᵥ C.reg ≤ 1 ⬝ᵥ C.reg) : X μ ∈ low C := fun ν lt => by rw [coeff_X, ite_eq_right fun e : μ = ν => le.not_gt (e ▸ lt)]

theorem eq_zero_of_low {p} (m : p ∈ low C) (anti : ∀ w : C.Weyl, act w p = sign w • p) (top : p.coeff 1 = 0) : p = 0 := by
  have key (w : C.Weyl) (μ) : p.coeff μ = sign w * p.coeff (w.wt μ) :=
    (coeff_push μ w.wt.injective p).symm.trans (by rw [← act, anti, ← zsmul_eq_mul]; rfl)
  ext μ
  obtain ⟨w, dom⟩ := C.exists_dominant_wt μ
  refine (key w μ).trans (mul_eq_zero_of_right _ (by_contra fun ne => ?_))
  generalize w.wt μ = ν at dom ne
  have le (i) : 1 ≤ ν i := (dom i).lt_of_ne fun e => ne (by simpa [Root.refl_wt, ← e, CharZero.eq_neg_self_iff] using key (C.s i) ν)
  obtain ⟨i, no⟩ := Function.ne_iff.1 (show 1 ≠ ν from fun e => ne (e ▸ top))
  exact ne (m _ (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (le i) (reg_pos i).le)
    ⟨i, mem_univ _, mul_lt_mul_of_pos_right ((le i).lt_of_ne no) (reg_pos i)⟩))

variable (C) in
def jacobian : Poly ι := ∑ w : ι → C.Weyl, (of fun i => (w i).wt (Pi.single i 1)).det • X (∑ i, (w i).wt (Pi.single i 1))

theorem sign_sq : sign w * sign w = 1 := by induction w using Weyl.induction <;> simp_all [sign_mul]

theorem act_jacobian : act w (jacobian C) = sign w • jacobian C := by
  have (x : ι → ι → ℤ) : (of fun i => w.wt (x i)).det = sign w * (of x).det := by
    simpa only [Pi.basisFun_det_apply] using! (Pi.basisFun ℤ ι).det_comp w.wt.toLinearMap x
  rw [jacobian, map_sum, smul_sum]
  exact Fintype.sum_equiv (.mulLeft fun _ => w) _ _ fun v => by
    simp only [Equiv.coe_mulLeft, Pi.mul_apply, Weyl.mul_wt, this, smul_smul, ← mul_assoc, sign_sq, one_mul, map_zsmul, act_X, map_sum]

theorem exists_eq_jacobian {p} (m : p ∈ low C) (anti : ∀ w : C.Weyl, act w p = sign w • p) : ∃ c : ℂ, p = c • jacobian C := by
  have cone (w : C.Weyl) (i) := sub_wt_mem_cone w (Pi.single_nonneg (i := i) |>.2 zero_le_one)
  have pos (w : C.Weyl) (i) := IsDominant.nonneg (fun i => (C.A_reg_pos i).le) (cone w i)
  have one : ∑ i : ι, Pi.single i (1 : ℤ) = 1 := univ_sum_single 1
  have mem : jacobian C ∈ low C := sum_mem fun w _ => zsmul_mem (X_mem_low (by
    rw [← one, sum_dotProduct, sum_dotProduct]; exact sum_le_sum fun i _ => by simpa using pos (w i) i)) _
  have fix (w : ι → C.Weyl) (e : ∑ i, (w i).wt (Pi.single i 1) = 1) : (of fun i => (w i).wt (Pi.single i 1)) = 1 := by
    refine funext fun i => (sub_eq_zero.1 (by_contra fun ne => (cone_pos C.A_reg_pos (cone (w i) i) ne).ne' ?_)).symm.trans (funext fun _ => one_eq_pi_single.symm)
    exact (sum_eq_zero_iff_of_nonneg (s := univ) fun i _ => pos (w i) i).1 (by rw [← sum_dotProduct, sum_sub_distrib, e, one]; simp) i (mem_univ _)
  have ne : (jacobian C).coeff 1 ≠ 0 := by
    have : (jacobian C).coeff 1 = ∑ w : ι → C.Weyl, if ∑ i, (w i).wt (Pi.single i 1) = 1 then 1 else 0 := by
      simp +contextual only [jacobian, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_X,
        smul_ite, fix, det_one, one_smul, smul_zero]
    rw [this, sum_boole, Nat.cast_ne_zero]
    exact card_ne_zero_of_mem (a := 1) (by simp [one])
  refine ⟨p.coeff 1 / (jacobian C).coeff 1, sub_eq_zero.1 (eq_zero_of_low (sub_mem m (Submodule.smul_mem _ _ mem)) (fun w => ?_) (by simp [ne]))⟩
  rw [map_sub, map_smul, anti, act_jacobian, smul_sub, smul_comm]

def graph : Poly ι ⊗[ℂ] Poly ι →ₐ[ℂ] Poly ι := Algebra.TensorProduct.productMap (.id ℂ _) (act w)

@[simp] theorem graph_tmul (a b) : graph w (a ⊗ₜ b) = a * act w b := rfl

theorem exists_derivative {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (Z : (ι → ℤ) → A) (zero : Z 0 = 1) (add : ∀ μ ν, Z (μ + ν) = Z μ * Z ν)
    (one : ∀ μ, f (Z μ) = 1) (ν) : ∃ b : ι → A, ∑ j, b j * (Z (Pi.single j 1) - 1) = Z ν - 1 ∧ ∀ j, f (b j) = ν j := by
  have : ν ∈ AddSubgroup.closure (Set.range fun j => Pi.single j 1) :=
    (Submodule.span_int_eq_addSubgroupClosure _).le (by simpa using (Pi.basisFun ℤ ι).mem_span ν |> Submodule.span_mono (t := Set.range fun j => Pi.single j 1) (by rintro _ ⟨j, rfl⟩; simp))
  induction this using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨fun j => if j = i then 1 else 0, by simp, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, by simp [zero]⟩
  | add μ ν _ _ p q =>
    obtain ⟨⟨a, p, p'⟩, b, q, q'⟩ := And.intro p q
    exact ⟨fun j => Z ν * a j + b j, by simp only [add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum, p, q, add]; ring, by simp [*]⟩
  | neg μ _ p =>
    obtain ⟨a, p, p'⟩ := p
    exact ⟨fun j => -Z (-μ) * a j, by simp only [mul_assoc, ← Finset.mul_sum, p]; simp [mul_sub, ← add, zero]; ring, by simp [*]⟩

variable (C) in
theorem exists_kernel : ∃ k, graph (1 : C.Weyl) k = jacobian C ∧ ∀ w : C.Weyl, w ≠ 1 → graph w k = 0 := by
  choose b sum diag using exists_derivative (graph (1 : C.Weyl)).toRingHom (fun μ => X μ ⊗ₜ X (-μ)) (by simp [Algebra.TensorProduct.one_def])
    (by simp [X_add, mul_comm]) (by simp [X_neg])
  replace diag (ν j) : graph (1 : C.Weyl) (b ν j) = ν j := diag ν j
  refine ⟨(of fun i j => ∑ w : C.Weyl, 1 ⊗ₜ X (w.wt (Pi.single i 1)) * b (w.wt (Pi.single i 1)) j).det, ?_, fun w ne => ?_⟩ <;> rw [AlgHom.map_det]
  · refine .trans (congrArg _ ?_) ((detRowAlternating.toMultilinearMap.map_sum fun i (w : C.Weyl) j =>
      X (w.wt (Pi.single i 1)) * (w.wt (Pi.single i 1) j : Poly ι)).trans (sum_congr rfl fun w _ => ?_))
    · funext i j; simp [diag]
    · rw [zsmul_eq_mul', X_sum, Int.cast_det]; exact det_mul_column _ _
  refine exists_mulVec_eq_zero_iff.1 ⟨fun j => graph w (X (Pi.single j 1) ⊗ₜ X (-Pi.single j 1) - 1), fun e => ne ?_, funext fun i => ?_⟩
  · refine Weyl.ext (LinearMap.congr_fun (f := w.wt.toLinearMap) (g := .id) ((Pi.basisFun ℤ ι).ext fun j => by_contra fun no => ?_))
    exact X_ne 1 (sub_ne_zero.2 (Ne.symm no)) (by rw [map_one]; simpa [sub_eq_add_neg, X_add] using sub_eq_zero.1 ((map_sub _ _ _).symm.trans (congrFun e j)))
  simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, of_apply, ← map_mul, ← map_sum, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum, sum]
  simpa [mul_sub, X_neg, sub_eq_zero] using (Equiv.sum_comp (.mulLeft w) fun w => X (w.wt (Pi.single i 1))).symm

variable (C) in
def numer : Poly ι := X 1 * ∏ α : C.Root with α.Pos, (1 - u • X (-α.wt))

theorem act_numer : act (C.s i) (numer C u) * (1 - u • X (-C.A i)) = numer C u * (X (-C.A i) - algebraMap ℂ _ u) := by
  have : act (C.s i) (∏ α ∈ ({α | α.Pos} : Finset C.Root).erase (C.simple i), (1 - u • X (-α.wt))) =
      ∏ α ∈ ({α | α.Pos} : Finset C.Root).erase (C.simple i), (1 - u • X (-α.wt)) := by
    have : ∀ α ∈ ({α | α.Pos} : Finset C.Root).erase (C.simple i), C.s i • α ∈ ({α | α.Pos} : Finset C.Root).erase (C.simple i) := by
      simp only [mem_erase, mem_filter_univ]
      exact fun α ⟨ne, p⟩ => ⟨fun e => by simp [eq_inv_smul_iff.2 e] at p, p.smul ne⟩
    rw [map_prod]
    exact prod_nbij' _ _ this this (by simp) (by simp) (by simp)
  rw [numer, ← mul_prod_erase _ _ (show C.simple i ∈ _ by simp), map_mul, map_mul, this]
  generalize ∏ α ∈ ({α | α.Pos} : Finset C.Root).erase (C.simple i), (1 - u • X (-α.wt)) = P
  have a : (C.s i).wt 1 = 1 + -C.A i := by simp [Root.refl_wt, sub_eq_add_neg]
  have b : (C.s i).wt (-C.A i) = C.A i := by rw [map_neg, ← simple_wt, ← Root.smul_wt, Root.refl_self]; simp
  simp only [map_sub, map_one, map_smul, act_X, simple_wt, a, b, X_add]
  simp only [Algebra.smul_def]
  linear_combination -X 1 * P * algebraMap ℂ _ u * (1 - algebraMap ℂ _ u * X (-C.A i)) * X_neg (C.A i)

theorem sum_abs : ∑ α : C.Root with α.Pos, |w.wt α.wt ⬝ᵥ C.reg| = 2 ⬝ᵥ C.reg := by
  have key (w : C.Weyl) : 2 * ∑ α : C.Root with α.Pos, |w.wt α.wt ⬝ᵥ C.reg| = ∑ α : C.Root, |α.wt ⬝ᵥ C.reg| := by
    rw [← (MulAction.bijective w).sum_comp fun α : C.Root => |α.wt ⬝ᵥ C.reg|, ← sum_filter_add_sum_filter_not univ Root.Pos, two_mul]
    exact congrArg (_ + ·) (sum_equiv (.neg _) (by simp) (by simp))
  rw [mul_left_cancel₀ two_ne_zero ((key w).trans (key 1).symm), ← C.sum_pos_roots, sum_dotProduct]
  exact sum_congr rfl fun α m => abs_of_pos (mem_filter.1 m).2

theorem numer_mem_low : act w (numer C u) ∈ low C := by
  simp only [numer, sub_eq_add_neg, ← neg_smul, prod_one_add, Finset.mul_sum, prod_smul, ← X_sum, mul_smul_comm, ← X_add]
  rw [map_sum]
  refine sum_mem fun s m => ?_
  rw [map_smul, act_X]
  refine Submodule.smul_mem _ _ (X_mem_low ?_)
  have a := congr(w.wt $(C.sum_pos_roots) ⬝ᵥ C.reg)
  have b := sum_abs w
  have c := sum_le_sum (s := s) fun α _ => neg_le_abs (w.wt α.wt ⬝ᵥ C.reg)
  have d := sum_le_sum (s := ({α | α.Pos} : Finset C.Root) \ s) fun α _ => le_abs_self (w.wt α.wt ⬝ᵥ C.reg)
  rw [← sum_sdiff (mem_powerset.1 m), ← one_add_one_eq_two] at a b
  simp only [map_add, map_sum, map_neg, add_dotProduct, sum_dotProduct, neg_dotProduct, sum_neg_distrib] at a b c ⊢
  linarith

variable (C) in
theorem exists_alternant : ∃ c : ℂ, ∑ w : C.Weyl, sign w • act w (numer C u) = c • jacobian C := by
  refine exists_eq_jacobian (sum_mem fun w _ => zsmul_mem (numer_mem_low w u) _) fun w => ?_
  rw [map_sum, smul_sum]
  exact Fintype.sum_equiv (.mulLeft w) _ _ fun v => by simp only [Equiv.coe_mulLeft, sign_mul, smul_smul, ← mul_assoc, sign_sq, one_mul, map_zsmul, act_mul]

end ArthurParameters.Change.KatoIdentity
