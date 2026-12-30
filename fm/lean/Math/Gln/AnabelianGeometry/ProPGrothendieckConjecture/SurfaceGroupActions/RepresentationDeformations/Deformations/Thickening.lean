import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.IntegralSeriesEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.ScalarCentraliser

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
theorem th_one {R σ n : Type} [CommRing R] [DecidableEq n] (k l : n) : (1 : Matrix n n (MvPowerSeries σ R)) k l 0 = (1 : Matrix n n R) k l := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  exacts [map_one (MvPowerSeries.constantCoeff (σ := σ) (R := R)), rfl]
theorem th : FamiliesDerivationsFromGenerators → PowerSeriesEvaluationSubalgebra → LinearisedRelationProperties → RelationHenselLemma → FamilyThickening := by
  intro rp ek lk hr p _ X σ n _ _ _ _ ρ0 f0 t ρ1 a1 s1
  have f1 := isIntegralResiduallyTrivial_of_isSpecializationAt ek f0 a1
  obtain ⟨u, hu⟩ := exists_integral_lift_of_isIntegralResiduallyTrivial ρ0 f0
  obtain ⟨φ, hφ⟩ := exists_series_evaluation_of_norm_lt_one ek a1.1
  have e1 : ∀ q k l, (φ ((u q).1 k l) : ℂ_[p]) = ρ1 q k l 0 := fun q k l => (hφ _).1.unique (by have := a1.2 q k l; rw [← hu] at this; exact this)
  obtain ⟨o⟩ := ‹Nonempty n›
  obtain ⟨J, ξ, j0, H⟩ := exists_isGeneratorCorrectionData lk ((𝓞_ℂ_[p]).subtype.comp φ) o (surfaceRelation_comp_eq_one u)
    (fun Z z => eq_scalar_of_commute_constantCoeff f1 s1 Z fun i => by
      have : (vl (u ∘ X.a) (u ∘ X.b) i).map ((𝓞_ℂ_[p]).subtype.comp φ) = (ρ1 (X.z i)).map MvPowerSeries.constantCoeff := by
        rw [vl_comp_generators]; ext k l; exact e1 _ k l
      rw [← this]; exact z i)
    fun a => by
      obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝓞_ℂ_[p]) a
      refine ⟨b.1, fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z), fun i => ?_⟩
      obtain ⟨x, hx⟩ := h i
      exact ⟨MvPowerSeries.C x, by rw [RingHom.comp_apply, hφ.c]; exact hx⟩
  replace j0 : (φ J : ℂ_[p]) ≠ 0 := j0
  have j1 : J ≠ 0 := nonZeroDivisors.ne_zero H.1
  let N := Fintype.equivFin (X.I × n × n)
  let e : σ ↪ σ ⊕ Fin (Fintype.card (X.I × n × n)) := Function.Embedding.inl
  let ι := (MvPowerSeries.rename (R := 𝓞_ℂ_[p]) e).toRingHom
  let π := (MvPowerSeries.killCompl (R := 𝓞_ℂ_[p]) e).toRingHom
  have pi : ∀ x, π (ι x) = x := MvPowerSeries.killCompl_rename_app
  obtain ⟨α, β, r, c0, U⟩ := exists_universal_correction lk hr (isGeneratorCorrectionData_map lk H ι (fun x h => by rw [h, map_zero]; exact zero_mem _)
    (mem_nonZeroDivisors_of_ne_zero fun z => j1 (by rw [← pi J, z, map_zero]))) (surfaceRelation_map_eq_one ι (surfaceRelation_comp_eq_one u))
    (fun i => of fun k l => MvPowerSeries.X (.inr (N (i, k, l)))) fun i k l => MvPowerSeries.constantCoeff_X _
  simp only [vl_map_comp₂, vl_comp_generators] at c0 U
  obtain ⟨ρ, ⟨fa, hρ⟩, -⟩ := rp.1 p X _ n _ _ (surfaceRelation_map_eq_one (integralSeriesMap p _) r) fun i k l I => by
    rw [show (Sum.elim _ _ i : GL n _).1 = _ from vl_map_comp₂ (integralSeriesMap p _) α β i]
    refine ⟨padicComplexInt_norm_le_one _, ?_⟩
    convert ((f0 k l 0).2 (X.z i)).2 using 2
    have : (vl α β i k l 0 : ℂ_[p]) = ρ0 (X.z i) k l 0 := by
      rw [c0, ← hu]
      exact congrArg Subtype.val (MvPowerSeries.constantCoeff_rename e _)
    exact congrArg₂ (· - ·) this ((th_one k l).trans (th_one k l).symm)
  replace hρ : ∀ i, ρ (X.z i) = (vl α β i).map (integralSeriesMap p _) := fun i => (hρ i).trans (vl_map_comp₂ _ α β i)
  refine ⟨_, ρ, fa, fun q k l I => ?_, ‖(φ J : ℂ_[p]) ^ 2‖ / 2, half_pos (norm_pos_iff.2 (pow_ne_zero 2 j0)), fun ρ' f' nb => ?_⟩
  · have z := U _ π (u ∘ X.a) (u ∘ X.b) (fun x h => mem_jacobson_bot_of_constantCoeff_eq_zero _ (by
      rw [← h]; exact congrArg x (Finsupp.embDomain_zero e))) (by rw [pi]; exact H.1) (surfaceRelation_comp_eq_one u) fun i => by
        rw [vl_comp_generators]
        ext1 k l
        rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Matrix.map_apply, pi, Matrix.of_apply,
          show π _ = 0 from MvPowerSeries.killCompl_X_eq_zero (by simp [e]), mul_zero, add_zero]
    rw [monoidHom_series_ext_of_generators (ρ := ρ0) (ρ' := (MvPowerSeries.killCompl (R := ℂ_[p]) e).toRingHom.mapMatrix.toMonoidHom.comp ρ) (fun k l I => (f0 k l I).1)
      (fun k l I => (fa k l _).1) fun i => by rw [MonoidHom.comp_apply, hρ, ← hu, ← vl_comp_generators, ← z]; rfl]
    exact congrArg (ρ q k l) (Finsupp.embDomain_eq_mapDomain e I)
  · let s : X.I × n × n → ℂ_[p] := fun x => (ρ' (X.z x.1) - ρ1 (X.z x.1)) x.2.1 x.2.2 0 / (φ J : ℂ_[p]) ^ 2
    have ht : ∀ i, ‖Sum.elim t (s ∘ N.symm) i‖ < 1 := by
      rintro (i | i)
      · exact a1.1 i
      · have : 0 < ‖(φ J : ℂ_[p]) ^ 2‖ := norm_pos_iff.2 (pow_ne_zero 2 j0)
        show ‖_ / _‖ < 1
        rw [norm_div, div_lt_one this]
        exact (nb _ _ _).trans_lt (half_lt_self this)
    obtain ⟨ψ, hψ⟩ := exists_series_evaluation_of_norm_lt_one ek ht
    have m : ∀ x, ψ (ι x) = φ x := hψ.series_eval_rename e hφ
    obtain ⟨v, hv⟩ := exists_integral_lift_of_isIntegralResiduallyTrivial ρ' f'
    let w := (GeneralLinearGroup.map MvPowerSeries.constantCoeff).comp v
    have hw : ∀ q k l, ((w q).1 k l : ℂ_[p]) = ρ' q k l 0 := fun q k l => by rw [← hv]; rfl
    have z := U _ ψ (w ∘ X.a) (w ∘ X.b) hψ.jac (mem_nonZeroDivisors_of_ne_zero fun z => j0 (by rw [← m, z]; rfl)) (surfaceRelation_comp_eq_one w) fun i => by
      rw [vl_comp_generators]
      ext k l
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Matrix.map_apply, map_pow, m, m, Matrix.of_apply, hw]
      push_cast
      rw [hψ.x, e1, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply, mul_div_cancel₀ _ (pow_ne_zero 2 j0)]
      exact (add_sub_cancel _ _).symm
    refine ⟨_, at_of_hasSum_generators ek fa ht f' fun i k l => ?_⟩
    rw [← hw, ← vl_comp_generators, ← z, hρ]
    exact (hψ _).1
end ProPGrothendieck.SurfaceGroupOuterActions.B
