import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.CompletedField

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open UniformSpace

variable {R : Type} [CommRing R] {ν : R → ℝ}

lemma exists_fraction_near_completedFractionField [IsDomain R] (h : isMulUltrametricNorm ν) (z : completedFractionField h) (η : ℝ) (hη : 0 < η) :
    ∃ f g : R, g ≠ 0 ∧ ‖z - toCompletedFractionField h f / toCompletedFractionField h g‖ < η := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe z η hη
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) y.ofAbs
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  have e1 := map_div₀ (WithAbs.equiv (fractionRingAbsoluteValue₂ h)).symm (algebraMap R (FractionRing R) a)
    (algebraMap R (FractionRing R) b)
  rw [hab] at e1
  have e2 := map_div₀ (Completion.coeRingHom (α := WithAbs (fractionRingAbsoluteValue₂ h)))
    ((WithAbs.equiv (fractionRingAbsoluteValue₂ h)).symm (algebraMap R (FractionRing R) a))
    ((WithAbs.equiv (fractionRingAbsoluteValue₂ h)).symm (algebraMap R (FractionRing R) b))
  rw [← e1] at e2
  have e3 : toCompletedFractionField h a / toCompletedFractionField h b = (y : completedFractionField h) := e2.symm
  rw [e3, ← dist_eq_norm]
  exact hy

lemma exists_isometry_extension_completedFractionField [IsDomain R] (h : isMulUltrametricNorm ν) (φ : R →+* R) (hφ : ∀ f, ν (φ f) = ν f) :
    ∃ ψ : completedFractionField h →+* completedFractionField h, (∀ z, ‖ψ z‖ = ‖z‖) ∧ ∀ f, ψ (toCompletedFractionField h f) = toCompletedFractionField h (φ f) := by
  have hinj : Function.Injective φ := by
    intro a b e
    have : ν (a - b) = 0 := by rw [← hφ, map_sub, e, sub_self]; exact (h.zero 0).2 rfl
    exact sub_eq_zero.1 ((h.zero _).1 this)
  let φK : FractionRing R →+* FractionRing R := IsFractionRing.map hinj
  have hK : ∀ f, φK (algebraMap R _ f) = algebraMap R _ (φ f) := fun f => IsLocalization.map_eq _ _
  have hKn : ∀ x, fractionRingAbsoluteValue₂ h (φK x) = fractionRingAbsoluteValue₂ h x := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    rw [map_div₀ φK, hK, hK, map_div₀ (fractionRingAbsoluteValue₂ h), map_div₀ (fractionRingAbsoluteValue₂ h), fractionRingAbsoluteValue_apply, fractionRingAbsoluteValue_apply,
      fractionRingAbsoluteValue_apply, fractionRingAbsoluteValue_apply, fractionRingValuation_algebraMap, fractionRingValuation_algebraMap, fractionRingValuation_algebraMap, fractionRingValuation_algebraMap, hφ, hφ]
  let φW : WithAbs (fractionRingAbsoluteValue₂ h) →+* WithAbs (fractionRingAbsoluteValue₂ h) := WithAbs.map (fractionRingAbsoluteValue₂ h) (fractionRingAbsoluteValue₂ h) φK
  have hWn : ∀ x, ‖φW x‖ = ‖x‖ := fun x => by
    show ‖WithAbs.toAbs (fractionRingAbsoluteValue₂ h) (φK x.ofAbs)‖ = ‖x‖
    rw [WithAbs.norm_toAbs_eq, WithAbs.norm_eq_apply_ofAbs, hKn]
  have hc : Continuous φW := AddMonoidHomClass.continuous_of_bound φW 1 fun x => by rw [hWn, one_mul]
  refine ⟨Completion.mapRingHom φW hc, fun z => ?_, fun f => ?_⟩
  · refine Completion.induction_on z (isClosed_eq ?_ continuous_norm) fun a => ?_
    · rw [Completion.coe_mapRingHom]
      exact continuous_norm.comp Completion.continuous_map
    · rw [Completion.mapRingHom_coe, Completion.norm_coe, Completion.norm_coe, hWn]
  · rw [toCompletedFractionField_apply, toCompletedFractionField_apply, Completion.mapRingHom_coe]
    show ((WithAbs.toAbs (fractionRingAbsoluteValue₂ h) (φK (algebraMap R (FractionRing R) f)) : WithAbs (fractionRingAbsoluteValue₂ h)) : completedFractionField h) = _
    rw [hK]

theorem fractionFieldNormCompletion_holds₂ : FractionFieldNormCompletion := by
  intro R _ ν hm ha h0 hz hne
  obtain ⟨f0, hf0, hf1⟩ := hne
  have h : isMulUltrametricNorm ν := ⟨hm, ha, h0, hz⟩
  have : Nontrivial R := ⟨⟨f0, 0, fun e => hf0 (by rw [e]; exact (hz 0).2 rfl)⟩⟩
  have := noZeroDivisors_of_mulUltrametricNorm h
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  letI : NontriviallyNormedField (completedFractionField h) := NontriviallyNormedField.ofNormNeOne
    ⟨toCompletedFractionField h f0, fun e => hf0 (by rw [← norm_toCompletedFractionField h, e]; exact norm_zero), by rw [norm_toCompletedFractionField]; exact hf1⟩
  exact ⟨completedFractionField h, inferInstance, isUltrametricDist_completedFractionField h, inferInstance, toCompletedFractionField h, norm_toCompletedFractionField h, exists_fraction_near_completedFractionField h, exists_isometry_extension_completedFractionField h⟩

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
