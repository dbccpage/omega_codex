import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym.Nash

section one
open PowerSeries
variable {R F : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field F]
  [Algebra R F] [IsFractionRing R F]

theorem exists_eq_coeff {u : F⟦X⟧} (hu : IsAlmostIntegral R⟦X⟧ u) (n : ℕ) :
    ∃ r, algebraMap R F r = coeff n u := by
  have h₀ {u : F⟦X⟧} (hu : IsAlmostIntegral R⟦X⟧ u) : ∃ r, algebraMap R F r = constantCoeff u := by
    obtain ⟨c, hc, h⟩ := hu
    refine IsIntegrallyClosed.isIntegral_iff.1 (IsAlmostIntegral.isIntegral
      ⟨constantCoeff c.divXPowOrder, mem_nonZeroDivisors_of_ne_zero
        (mt constantCoeff_divXPowOrder_eq_zero_iff.1 (nonZeroDivisors.ne_zero hc)), fun m => ?_⟩)
    obtain ⟨a, ha⟩ := h m
    rw [← X_pow_order_mul_divXPowOrder (f := c)] at ha
    exact ⟨coeff c.order.toNat a, by
      simpa [-X_pow_order_mul_divXPowOrder, Algebra.smul_def, algebraMap_apply'', mul_assoc, coeff_X_pow_mul',
        show ∀ f : R⟦X⟧, constantCoeff (map (algebraMap R F) f) = algebraMap R F (constantCoeff f) from
          fun _ => rfl] using congr(coeff c.order.toNat $ha)⟩
  induction n generalizing u with
  | zero => simpa using h₀ hu
  | succ n ih =>
    obtain ⟨r, hr⟩ := h₀ hu
    obtain ⟨c, hc, h⟩ := (completeIntegralClosure R⟦X⟧ F⟦X⟧).sub_mem hu (Subalgebra.algebraMap_mem _ (C r))
    rw [algebraMap_apply'', map_C, hr, sub_const_eq_shift_mul_X] at h
    rw [← coeff_mk n fun p => coeff (p + 1) u]
    refine ih ⟨c, hc, fun m => ?_⟩
    obtain ⟨a, ha⟩ := h m
    refine ⟨mk fun p => coeff (p + m) a, ext fun p => ?_⟩
    simpa [Algebra.smul_def, algebraMap_apply'', mul_pow, ← mul_assoc] using congr(coeff (p + m) $ha)

variable (R) in
theorem isIntegrallyClosed_powerSeries : IsIntegrallyClosed R⟦X⟧ := by
  let F := FractionRing R
  have hi : Function.Injective (algebraMap R⟦X⟧ F⟦X⟧) := map_injective _ (IsFractionRing.injective R F)
  refine (isIntegrallyClosed_iff (FractionRing R⟦X⟧)).2 fun {u} hu => ?_
  have hj := IsFractionRing.injective F⟦X⟧ (FractionRing F⟦X⟧)
  let φ : FractionRing R⟦X⟧ →ₐ[R⟦X⟧] FractionRing F⟦X⟧ :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R⟦X⟧ _) (hj.comp hi)
  have hφ (a : R⟦X⟧) : φ (algebraMap _ _ a) = algebraMap F⟦X⟧ _ (algebraMap _ _ a) := φ.commutes a
  obtain ⟨v, hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R := F⟦X⟧)).1 (hu.map φ).tower_top
  obtain ⟨c, hc, h⟩ := hu.isAlmostIntegral
  choose r hr using exists_eq_coeff (u := v) ⟨c, hc, fun n => (h n).imp fun a ha => hj <| by
    rw [← hφ, ha, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hφ, map_pow, map_pow, hv]⟩
  refine ⟨mk r, φ.injective ((hφ _).trans (.trans (congrArg _ (ext fun n => ?_)) hv))⟩
  simp [algebraMap_apply'', hr]

end one

open MvPowerSeries
variable {σ k l : Type} [Field k] [Field l]

variable (k) in
theorem isIntegrallyClosed_mvPowerSeries (d : ℕ) : IsIntegrallyClosed (MvPowerSeries (Fin d) k) := by
  induction d with
  | zero => exact .of_equiv (isEmptyEquiv (Fin 0) k).symm.toRingEquiv
  | succ d ih =>
    have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin d) k)
    have := isIntegrallyClosed_powerSeries (MvPowerSeries (Fin d) k)
    exact .of_equiv (MvPowerSeries.finSuccEquiv k d).symm.toRingEquiv

theorem flat_expansion [Finite σ] (φ : MvPolynomial σ k →+* MvPowerSeries σ l) (ι : k →+* l) (ζ : σ → l)
    (hC : ∀ c, φ (.C c) = C (ι c)) (hX : ∀ i, φ (.X i) = X i + C (ζ i)) : φ.Flat := by
  let e : MvPolynomial σ l ≃ₐ[l] MvPolynomial σ l :=
    .ofAlgHom (MvPolynomial.aeval fun i => .X i + .C (ζ i)) (MvPolynomial.aeval fun i => .X i - .C (ζ i))
      (by ext1; simp) (by ext1; simp)
  obtain rfl : φ = (algebraMap (MvPolynomial σ l) _).comp (e.toRingEquiv.toRingHom.comp (MvPolynomial.map ι)) :=
    MvPolynomial.ringHom_ext (by simp [hC, e, algebraMap_apply']) (by simp [hX, e, algebraMap_apply'])
  refine .comp (.comp ?_ (.of_bijective e.bijective))
    (RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (toAdicCompletionAlgEquiv σ l).toLinearEquiv))
  let := ι.toAlgebra
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := k) (S := l)
  exact Module.Flat.isBaseChange k (MvPolynomial σ k) l (MvPolynomial σ l) Algebra.IsPushout.out

theorem exponent_induction {P : (σ →₀ ℕ) → Prop} (zero : P 0) (succ : ∀ α i, P α → P (α + .single i 1))
    (α : σ →₀ ℕ) : P α := by
  classical
  rw [← Finsupp.toMultiset_toFinsupp α]
  induction α.toMultiset using Multiset.induction with
  | empty => simpa using zero
  | cons i s ih => simpa [← Multiset.singleton_add, add_comm] using succ _ i ih

theorem coeff_succ [CharZero k] (f : MvPowerSeries σ k) (α : σ →₀ ℕ) (i : σ) :
    coeff (α + .single i 1) f = coeff α (pderiv i f) / (α i + 1) := by
  rw [coeff_pderiv, mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero _)]

theorem exists_isUnit_of_pderiv_mem [CharZero k] (I : Set (MvPowerSeries σ k))
    (hI : ∀ i, ∀ f ∈ I, pderiv i f ∈ I) (f : MvPowerSeries σ k) (hf : f ∈ I) (h : f ≠ 0) : ∃ g ∈ I, IsUnit g := by
  contrapose! h
  ext α
  induction α using exponent_induction generalizing f with
  | zero => simpa [isUnit_iff_constantCoeff] using h f hf
  | succ α i ih => simp [coeff_succ, ih _ (hI i f hf)]

end MainClauses.AnabelianReciprocity.Forms.Prym.Nash
