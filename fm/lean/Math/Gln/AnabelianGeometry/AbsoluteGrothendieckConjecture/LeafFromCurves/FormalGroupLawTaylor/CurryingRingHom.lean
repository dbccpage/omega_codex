import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.CurryingCoefficients

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries

noncomputable section

variable {R σ τ : Type} [CommRing R] [DecidableEq σ] [DecidableEq τ]

theorem currySeries_mul (f g : MvPowerSeries (σ ⊕ τ) R) : cur (f * g) = cur f * cur g := by
  refine mvPowerSeries_ext_coeff_coeff fun I J => ?_
  rw [coeff_coeff_currySeries, coeff_mul, ← Finsupp.image_sumElim_product_antidiagonal, Finset.sum_image]
  · rw [coeff_mul, map_sum, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [coeff_mul]
    rfl
  · rintro ⟨⟨a, b⟩, c, d⟩ _ ⟨⟨a', b'⟩, c', d'⟩ _ h
    simp only [Prod.mk.injEq, formalGroupTaylor_sumElim_inj] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    rfl

theorem currySeries_one : cur (1 : MvPowerSeries (σ ⊕ τ) R) = 1 := by
  rw [← map_one (C (R := R) (σ := σ ⊕ τ)), currySeries_C, map_one, map_one]

def curryRingHom : MvPowerSeries (σ ⊕ τ) R →+* MvPowerSeries τ (MvPowerSeries σ R) where
  toFun := cur
  map_one' := currySeries_one
  map_mul' := currySeries_mul
  map_zero' := by
    refine mvPowerSeries_ext_coeff_coeff fun I J => ?_
    rw [coeff_coeff_currySeries]; simp
  map_add' := currySeries_add

theorem curryRingHom_apply (f : MvPowerSeries (σ ⊕ τ) R) : curryRingHom f = cur f := rfl

theorem coeff_currySeries_pderiv_inl (f : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) (s : σ) :
    coeff I (cur (pderiv (R := R) (Sum.inl s) f)) = pderiv (R := R) s (coeff I (cur f)) := by
  ext J
  rw [coeff_coeff_currySeries, coeff_pderiv, coeff_pderiv, coeff_coeff_currySeries]
  have e : Finsupp.sumElim J I + Finsupp.single (Sum.inl s) 1 =
      Finsupp.sumElim (J + Finsupp.single s 1) I := by
    ext (x | x) <;> simp [Finsupp.single_apply]
  rw [e]
  simp

theorem coeff_single_currySeries_eq_constantCoeff_pderiv_inr (f : MvPowerSeries (σ ⊕ τ) R) (t : τ) :
    coeff (Finsupp.single t 1) (cur f) = constantCoeff (cur (pderiv (R := R) (Sum.inr t) f)) := by
  ext J
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_currySeries, coeff_coeff_currySeries, coeff_pderiv]
  have e : Finsupp.sumElim J 0 + Finsupp.single (Sum.inr t) 1 =
      Finsupp.sumElim J (Finsupp.single t 1) := by
    ext (x | x) <;> simp [Finsupp.single_apply]
  rw [e]
  simp

end

end AbsoluteGrothendieck.TiltCurvesLeaf
