import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.FractionValuation

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open UniformSpace

variable {R : Type} [CommRing R] {ν : R → ℝ}

abbrev completedFractionField [IsDomain R] (h : isMulUltrametricNorm ν) : Type := Completion (WithAbs (fractionRingAbsoluteValue₂ h))

noncomputable def toCompletedFractionField [IsDomain R] (h : isMulUltrametricNorm ν) : R →+* completedFractionField h :=
  (Completion.coeRingHom).comp (((WithAbs.equiv (fractionRingAbsoluteValue₂ h)).symm.toRingHom).comp
    (algebraMap R (FractionRing R)))

lemma toCompletedFractionField_apply [IsDomain R] (h : isMulUltrametricNorm ν) (f : R) :
    toCompletedFractionField h f = ((WithAbs.toAbs (fractionRingAbsoluteValue₂ h) (algebraMap R (FractionRing R) f) : WithAbs (fractionRingAbsoluteValue₂ h)) : completedFractionField h) := rfl

lemma norm_toCompletedFractionField [IsDomain R] (h : isMulUltrametricNorm ν) (f : R) : ‖toCompletedFractionField h f‖ = ν f := by
  rw [toCompletedFractionField_apply, Completion.norm_coe, WithAbs.norm_toAbs_eq, fractionRingAbsoluteValue_apply, fractionRingValuation_algebraMap]

lemma isUltrametricDist_completedFractionField [IsDomain R] (h : isMulUltrametricNorm ν) : IsUltrametricDist (completedFractionField h) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le
      (continuous_norm.comp (continuous_add : Continuous fun q : completedFractionField h × completedFractionField h => q.1 + q.2))
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · intro a b
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      fractionRingAbsoluteValue_apply, fractionRingAbsoluteValue_apply, fractionRingAbsoluteValue_apply, WithAbs.ofAbs_add]
    rcases le_max_iff.1 ((fractionRingValuation h).map_add a.ofAbs b.ofAbs) with e | e
    · exact le_max_of_le_left (NNReal.coe_le_coe.2 e)
    · exact le_max_of_le_right (NNReal.coe_le_coe.2 e)

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
