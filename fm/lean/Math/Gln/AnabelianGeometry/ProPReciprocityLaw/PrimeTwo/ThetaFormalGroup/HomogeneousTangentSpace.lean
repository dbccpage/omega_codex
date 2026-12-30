import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Tangent.Smooth

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Homogeneous
open MvPolynomial Module Family.Tangent

variable {κ k G : Type} [Fintype κ] [Field k] {f : MvPolynomial κ k} {m : ℕ}

def gradient (p : κ → k) (f : MvPolynomial κ k) : (κ → k) →ₗ[k] k where
  toFun v := differential p v f
  map_add' := dotProduct_add _
  map_smul' c := dotProduct_smul c _

theorem gradient_apply (p v : κ → k) : gradient p f v = differential p v f := rfl

def tangentSpace (ρ : G → κ → k) (p : κ → k) : Submodule k (κ → k) where
  carrier := {v | ∀ f m, f.IsHomogeneous m → (∀ x, eval (ρ x) f = 0) → gradient p f v = 0}
  zero_mem' := by simp
  add_mem' h h' f m hf H := by simp [h f m hf H, h' f m hf H]
  smul_mem' c _ h f m hf H := by simp [h f m hf H]

theorem gradient_self (hf : f.IsHomogeneous m) (p : κ → k) : gradient p f p = m * eval p f := by
  simpa [gradient_apply, differential, mul_comm] using congrArg (eval p) hf.sum_X_mul_pderiv

omit [Fintype κ] in
theorem eval_smul (hf : f.IsHomogeneous m) (c : k) (p : κ → k) : eval (c • p) f = c ^ m * eval p f := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hf.degree_eq_sum_deg_support hd]
  ring

omit [Fintype κ] in
theorem eval_aeval (P : κ → MvPolynomial κ k) (p : κ → k) : eval p (aeval P f) = eval (fun i => eval p (P i)) f :=
  comp_aeval_apply P (aeval p) f

theorem gradient_aeval (P : κ → MvPolynomial κ k) (p v : κ → k) :
    gradient p (aeval P f) v = gradient (fun i => eval p (P i)) f fun i => gradient p (P i) v := by
  simp only [gradient_apply]
  induction f using MvPolynomial.induction_on <;> simp_all [↓eval_aeval, -aeval_eq_bind₁]

variable [AddGroup G] {ρ : G → κ → k}

variable (ρ) in
def IsRegularAt (x y : G) : Prop :=
  ∃ (n : ℕ) (P : κ → MvPolynomial κ k) (c : G → k), (∀ i, (P i).IsHomogeneous n) ∧ c y = 1 ∧
    ∀ z, (fun i => eval (ρ z) (P i)) = c z • ρ (z + x)

theorem finrank_tangentSpace_le (ne : ∀ x, ρ x ≠ 0) (regular : ∀ x y, IsRegularAt ρ x y) (x : G) :
    finrank k (tangentSpace ρ (ρ 0)) ≤ finrank k (tangentSpace ρ (ρ x)) := by
  obtain ⟨n, P, c, hP, hc, H⟩ := regular x 0
  obtain ⟨n', P', c', hP', hc', H'⟩ := regular (-x) x
  obtain ⟨j, hj : ρ 0 j ≠ 0⟩ := Function.ne_iff.1 (ne 0)
  have H₀ : (fun i => eval (ρ 0) (P i)) = ρ x := by simp [H, hc]
  have back (z i) : eval (ρ z) (aeval P (P' i)) = c z ^ n' * c' (z + x) * ρ z i := by
    rw [eval_aeval, H, eval_smul (hP' i), congrFun (H' _) i]
    simp [mul_assoc]
  let D := LinearMap.pi fun i => gradient (ρ 0) (P i)
  let L := D + (LinearMap.proj j : (κ → k) →ₗ[k] k).smulRight (((1 - n) / ρ 0 j) • ρ x)
  have chain (f v) : gradient (ρ 0) (aeval P f) v = gradient (ρ x) f (D v) := by
    rw [gradient_aeval, H₀]
    rfl
  have maps : ∀ v ∈ tangentSpace ρ (ρ 0), L v ∈ tangentSpace ρ (ρ x) := fun v hv f m hf zero => by
    have := hv _ _ (hf.aeval P hP) fun z => by rw [eval_aeval, H, eval_smul hf, zero, mul_zero]
    rw [chain] at this
    simp [L, this, gradient_self hf, zero]
  refine LinearMap.finrank_le_finrank_of_injective (f := L.restrict maps)
    ((injective_iff_map_eq_zero _).2 fun ⟨v, hv⟩ zero => Subtype.ext ?_)
  replace zero : L v = 0 := congrArg Subtype.val zero
  obtain ⟨a, ha⟩ : ∃ a : k, D v = a • ρ x :=
    ⟨_, (eq_neg_of_add_eq_zero_left zero).trans (by
      rw [LinearMap.smulRight_apply, smul_smul, ← neg_smul])⟩
  obtain ⟨b, rfl⟩ : ∃ b : k, v = b • ρ 0 := ⟨v j / ρ 0 j, funext fun i => by
    have form (i j) := ((hP' i).aeval P hP).mul (isHomogeneous_X k j)
    have := hv _ _ ((form i j).add ((form j i).C_mul (-1))) fun z => by
      simp only [map_add, map_mul, back, eval_X, eval_C]
      ring
    simp only [gradient_apply, differential_add, differential_mul, differential_C, differential_X] at this
    simp only [← gradient_apply, chain, ha, LinearMap.map_smul, gradient_self (hP' _), congrFun (H' _) _, back] at this
    simp [hc, hc'] at this ⊢
    field_simp
    linear_combination -this⟩
  have : L (ρ 0) = ρ x := funext fun i => by
    simp [L, D, gradient_self (hP i), congrFun H₀ i]
    field_simp
    ring
  simpa [this, ne] using zero

theorem finrank_le [IsAlgClosed k] {g n : ℕ} (ne : ∀ x, ρ x ≠ 0) (regular : ∀ x y, IsRegularAt ρ x y)
    (hilbert : ∀ j, HilbertLE (Set.range ρ) (2 ^ j) ((2 ^ j * n) ^ g)) :
    finrank k (tangentSpace ρ (ρ 0)) ≤ g + 1 := by
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := exists_finrank_le (Set.range_nonempty ρ) hilbert (tangentSpace ρ)
    fun f m hf zero _ _ v hv => hv f m hf (Set.forall_mem_range.1 zero)
  exact (finrank_tangentSpace_le ne regular x).trans h

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Homogeneous
