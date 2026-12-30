import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.Alternant
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
variable {n : ℕ}
theorem gl_alt : van n = alt (rho n) ∧ van n ≠ 0 ∧ ∀ w : Equiv.Perm (Fin n), (gl n).act w (van n) = (w.sign : ℤ) • van n := by
  have sm : ∀ (w : Equiv.Perm (Fin n)) (η : WeightLattice n), (gl n).act w (tm η) = tm (η ∘ w.symm) := fun w η => act_monomial₂ (y := gl n) w η
  have tpow : ∀ (η : WeightLattice n) (m : ℕ), tm η ^ m = tm (m • η) := fun η m => by
    induction m with
    | zero => simp [monomial_zero_weight]
    | succ m ih => rw [pow_succ, ih, ← monomial_add_weight, succ_nsmul]
  have tprod : ∀ (s : Finset (Fin n)) (a : Fin n → WeightLattice n), ∏ k ∈ s, tm (a k) = tm (∑ k ∈ s, a k) := fun s a => by
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_weight]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, monomial_add_weight]
  have tvp : ∀ a : Fin n → ℕ, ∏ k, tv k ^ a k = tm (fun k => (a k : ℤ)) := fun a => by
    simp only [tv, tpow, tprod]
    congr 1; funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have v1 : van n = (Matrix.vandermonde (tv ∘ Fin.rev)).det := by
    rw [Matrix.det_vandermonde, van]
    conv_lhs => rw [Finset.prod_comm' (s' := fun j => Finset.Iio j) (t' := Finset.univ) (fun i j => by simp)]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    refine Finset.prod_nbij' Fin.rev Fin.rev (fun a m => ?_) (fun a m => ?_) (fun a _ => Fin.rev_rev a) (fun a _ => Fin.rev_rev a) fun a _ => ?_
    · simpa [Fin.revPerm] using m
    · simp only [Finset.mem_Ioi, Finset.mem_Iio, Fin.revPerm_apply] at m ⊢; simpa using Fin.rev_lt_rev.2 m
    · simp [Fin.revPerm]
  have v2 : (Matrix.vandermonde (tv ∘ Fin.rev)).det = alt (rho n) := by
    rw [Matrix.det_apply, alt]
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := (MulAut.conj Fin.revPerm).toEquiv
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have se : Equiv.Perm.sign (e τ) = Equiv.Perm.sign τ := by
      show Equiv.Perm.sign (Fin.revPerm * τ * Fin.revPerm⁻¹) = Equiv.Perm.sign τ
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_comm (Equiv.Perm.sign Fin.revPerm), mul_assoc, Int.units_mul_self, mul_one]
    rw [se, Units.smul_def]
    congr 1
    simp only [Matrix.vandermonde_apply, Function.comp]
    have h1 : ∀ i, Fin.rev ((e τ) i) = τ (Fin.rev i) := fun i => by
      show Fin.rev ((Fin.revPerm * τ * Fin.revPerm⁻¹ : Equiv.Perm (Fin n)) i) = τ (Fin.rev i)
      simp [Equiv.Perm.mul_apply, Fin.revPerm]
    simp only [h1]
    rw [Fintype.prod_equiv Fin.revPerm _ (fun i => tv (τ i) ^ ((Fin.rev i : Fin n) : ℕ)) (fun i => by simp [Fin.revPerm])]
    have h2 := Equiv.prod_comp τ (fun k => tv k ^ ((Fin.rev (τ.symm k) : Fin n) : ℕ))
    simp only [Equiv.symm_apply_apply] at h2
    rw [h2, tvp]; rfl
  have va : van n = alt (rho n) := v1.trans v2
  have rinj : ∀ τ : Equiv.Perm (Fin n), rho n ∘ τ.symm = rho n → τ = 1 := fun τ h => by
    refine Equiv.ext fun k => ?_
    have := congrFun h (τ k)
    simp only [rho, Function.comp, Equiv.symm_apply_apply, Nat.cast_inj, Fin.val_inj, Fin.rev_inj] at this
    exact this.symm
  have nz : alt (rho n) ≠ 0 := fun z => by
    have := congrArg (co (rho n)) z
    rw [map_zero, co_ap] at this
    simp only [alt, co_sum, coeff_zsmul_laurent, coeff_monomial_weight] at this
    rw [Finset.sum_eq_single 1 (fun τ _ hτ => by rw [if_neg (fun h => hτ (rinj τ h)), mul_zero]) (by simp), if_pos (show rho n ∘ ⇑(Equiv.symm (1 : Equiv.Perm (Fin n))) = rho n from funext fun k => rfl), mul_one] at this
    simp at this
  refine ⟨va, va ▸ nz, fun w => ?_⟩
  rw [va, alt, map_sum, Finset.smul_sum]
  simp only [map_zsmul, sm]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun τ => ?_
  have e1 : (rho n ∘ τ.symm) ∘ w.symm = rho n ∘ (Equiv.mulLeft w τ).symm := by funext x; simp [Equiv.Perm.mul_def]
  rw [e1, smul_smul, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
end UnramifiedPlaces.ChamberAlternants
