import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries

noncomputable section

variable {R σ τ : Type} [CommRing R] [DecidableEq σ] [DecidableEq τ]

theorem coeff_coeff_currySeries (f : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff J (coeff I (cur f)) = coeff (Finsupp.sumElim J I) f := rfl

theorem formalGroupTaylor_sumElim_inj (a c : σ →₀ ℕ) (b d : τ →₀ ℕ) :
    Finsupp.sumElim a b = Finsupp.sumElim c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    refine ⟨Finsupp.ext fun x => ?_, Finsupp.ext fun x => ?_⟩
    · simpa using congrArg (fun q => q (Sum.inl x)) h
    · simpa using congrArg (fun q => q (Sum.inr x)) h
  · rintro ⟨rfl, rfl⟩; rfl

theorem mvPowerSeries_ext_coeff_coeff {f g : MvPowerSeries τ (MvPowerSeries σ R)}
    (h : ∀ (I : τ →₀ ℕ) (J : σ →₀ ℕ), coeff J (coeff I f) = coeff J (coeff I g)) : f = g := by
  ext I J; exact h I J

theorem currySeries_add (f g : MvPowerSeries (σ ⊕ τ) R) : cur (f + g) = cur f + cur g := by
  refine mvPowerSeries_ext_coeff_coeff fun I J => ?_
  simp only [map_add, coeff_coeff_currySeries]

theorem currySeries_C (r : R) : cur (C r : MvPowerSeries (σ ⊕ τ) R) = C (C r) := by
  refine mvPowerSeries_ext_coeff_coeff fun I J => ?_
  rw [coeff_coeff_currySeries, coeff_C, coeff_C]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_C]
    by_cases hJ : J = 0
    · subst hJ; simp
    · rw [if_neg, if_neg hJ]
      intro h; exact hJ ((formalGroupTaylor_sumElim_inj J 0 0 0).1 (by simpa using h)).1
  · rw [if_neg, if_neg hI, map_zero]
    intro h; exact hI ((formalGroupTaylor_sumElim_inj J 0 I 0).1 (by simpa using h)).2

theorem currySeries_X_inl (s : σ) : cur (X (Sum.inl s) : MvPowerSeries (σ ⊕ τ) R) = C (X s) := by
  refine mvPowerSeries_ext_coeff_coeff fun I J => ?_
  rw [coeff_coeff_currySeries, coeff_X, coeff_C]
  have e : (Finsupp.single (Sum.inl s) 1 : σ ⊕ τ →₀ ℕ) = Finsupp.sumElim (Finsupp.single s 1) 0 := by
    simp
  simp only [e, formalGroupTaylor_sumElim_inj]
  by_cases hI : I = 0
  · subst hI; simp only [and_true, if_true, coeff_X]
  · simp [hI]

theorem currySeries_X_inr (t : τ) : cur (X (Sum.inr t) : MvPowerSeries (σ ⊕ τ) R) = X t := by
  refine mvPowerSeries_ext_coeff_coeff fun I J => ?_
  rw [coeff_coeff_currySeries, coeff_X, coeff_X]
  have e : (Finsupp.single (Sum.inr t) 1 : σ ⊕ τ →₀ ℕ) = Finsupp.sumElim 0 (Finsupp.single t 1) := by
    simp
  simp only [e, formalGroupTaylor_sumElim_inj]
  by_cases hI : I = Finsupp.single t 1
  · subst hI; simp only [and_true, if_true, coeff_one]
  · simp [hI]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
