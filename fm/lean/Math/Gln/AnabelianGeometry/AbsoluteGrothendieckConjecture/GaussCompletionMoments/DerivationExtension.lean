import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open MvPolynomial

noncomputable section

@[instance_reducible]
def derivationOfLeibniz {L : Type*} [Field L] (D : L → L) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : Differential L where
  deriv :=
    { toFun := D
      map_add' := hadd
      map_smul' := fun n x => by
        have h := (AddMonoidHom.mk' D hadd).map_zsmul n x
        simp only [AddMonoidHom.mk'_apply, zsmul_eq_mul] at h
        simp only [Algebra.smul_def, eq_intCast]
        exact h
      map_one_eq_zero' := by
        have h := hmul 1 1
        simp only [one_mul, mul_one] at h
        linear_combination (-1 : L) * h
      leibniz' := fun x y => by
        simpa [smul_eq_mul] using hmul x y }

theorem derivationOfLeibniz_apply {L : Type*} [Field L] (D : L → L) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (x : L) :
    (derivationOfLeibniz D hadd hmul).deriv x = D x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem ext_sep (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] [Differential F] :
    ∃ D' : Derivation ℤ L L, ∀ c : F,
      D' (algebraMap F L c) = algebraMap F L (Differential.deriv c) := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hsurj : Function.Surjective (Polynomial.aeval (R := F) α) := by
    intro y
    have hy : y ∈ Algebra.adjoin F {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  have hp' : Polynomial.aeval α (Polynomial.derivative (minpoly F α)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F α).aeval_derivative_ne_zero (minpoly.aeval _ α)
  obtain ⟨v, hv⟩ := hsurj (-(Polynomial.aeval α (Differential.mapCoeffs (minpoly F α))) /
      Polynomial.aeval α (Polynomial.derivative (minpoly F α)))
  let f := (Polynomial.aeval (R := F) α).toRingHom.toIntAlgHom
  have hfx : ∀ x, f x = Polynomial.aeval α x := fun _ => rfl
  have hf : Function.Surjective f := hsurj
  have hd : ∀ x, f x = 0 → f (Differential.implicitDeriv v x) = 0 := by
    intro x hx
    rw [hfx] at hx
    obtain ⟨q, rfl⟩ := minpoly.dvd _ α hx
    simp only [Derivation.leibniz, smul_eq_mul, hfx, map_add, map_mul, minpoly.aeval, zero_mul,
      zero_add, Differential.implicitDeriv, Derivation.coe_add, Derivation.coe_smul,
      Pi.add_apply, Pi.smul_apply, Derivation.restrictScalars_apply,
      Polynomial.derivative'_apply, hv]
    rw [div_mul_cancel₀ _ hp', add_neg_cancel, mul_zero]
  refine ⟨Derivation.liftOfSurjective hf hd, fun c => ?_⟩
  have hc : algebraMap F L c = f (Polynomial.C c) := by
    rw [hfx, Polynomial.aeval_C]
  rw [hc, Derivation.liftOfSurjective_apply, Differential.implicitDeriv_C, hfx, Polynomial.aeval_C]

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

theorem partialsExtendToGalois_var (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (j : Fin (d + 1)) :
    ∃ D' : Derivation ℤ HH HH, ∀ f : GaussCompletion K d,
      D' (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f) := by
  let _ : Differential (GaussCompletion K d) := derivationOfLeibniz (gaussCompletionPderiv K d j) (gaussCompletionPderiv_add j) (gaussCompletionPderiv_mul j)
  obtain ⟨D', hD'⟩ := ext_sep (GaussCompletion K d) HH
  exact ⟨D', fun f => hD' f⟩

end
