import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles

noncomputable section
namespace Grand
open Matrix NumberField 𝔸 MeasureTheory Set Automorphic
open GaussianFoundations.Ideles (Adele arch)

variable (n : ℕ) [HasField n]

theorem Restrict.measurePreserving_of_rat {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ] (e : (ι → Adele F) ≃ₜ+ (κ → 𝔸))
    (f : (ι → F) ≃ (κ → ℚ)) (h : ∀ t, e (fun i => algebraMap F _ (t i)) = rat (f t)) : MeasurePreserving e := by
  have m := e.toHomeomorph.measurableEmbedding
  have : (volume : Measure (ι → Adele F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele F))
  have E := Measure.isAddLeftInvariant_eq_smul (volume.map e) volume
  have k (t) : e.symm (rat (f t)) = fun i => algebraMap F _ (t i) := by rw [← h, e.symm_apply_apply]
  have one := volume_eq_one (s := e.symm ⁻¹' univ.pi fun _ => GaussianFoundations.Ideles.domain F)
    ((MeasurableSet.univ_pi fun _ => GaussianFoundations.Ideles.measurableSet_domain).preimage e.symm.continuous.measurable) fun x => f.bijective.existsUnique_iff.2 <| by
      simpa only [mem_univ_pi, mem_preimage, Pi.add_apply, map_add, k, Tate.rat_apply] using Tate.existsUnique_rat (e.symm x)
  have := congrArg (· (e.symm ⁻¹' univ.pi fun _ => GaussianFoundations.Ideles.domain F)) E
  simp only [Measure.coe_nnreal_smul_apply, one, mul_one] at this
  rw [show volume.map e _ = _ from m.map_apply volume _, show e.toHomeomorph ⁻¹' (e.symm ⁻¹' _) = _ from e.toEquiv.preimage_symm_preimage _, volume_pi_pi] at this
  simp only [GaussianFoundations.Ideles.volume_domain, Finset.prod_const_one, ENNReal.one_eq_coe] at this
  exact ⟨m.measurable, by rw [E, ← this, one_smul]⟩

theorem measurePreserving_adelicCoordinates : MeasurePreserving (adelicCoordinates n) := Restrict.measurePreserving_of_rat _ (restrictionCoordinates n).toEquiv (adelicCoordinates_rat n)

theorem measurePreserving_adeleCoordEquiv : MeasurePreserving (adeleCoordEquiv n) :=
  (Restrict.measurePreserving_of_rat (ι := Unit) (.trans ⟨AddEquiv.funUnique Unit _, continuous_apply _, continuous_pi fun _ => continuous_id⟩ (adeleCoordEquiv n))
    ((Equiv.funUnique Unit _).trans (fieldBasis n).equivFun.toEquiv) fun t => adeleCoordEquiv_algebraMap n (t ())).comp (volume_preserving_funUnique Unit _).symm

theorem integral_adelicCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin n → 𝔸) → E) : ∫ x, f (adelicCoordinates n x) = ∫ u, f u :=
  (measurePreserving_adelicCoordinates n).integral_comp (adelicCoordinates n).toHomeomorph.measurableEmbedding f

theorem exists_fieldLinearForm_eq_trace : ∃ δ : (Fld n)ˣ, ∀ x, fieldLinearForm n x = Algebra.trace ℚ (Fld n) (δ * x) := by
  obtain ⟨δ, e⟩ := ((Algebra.traceForm ℚ (Fld n)).toDual (traceForm_nondegenerate ℚ _)).surjective (fieldLinearForm n)
  have h (x) : fieldLinearForm n x = Algebra.trace ℚ (Fld n) (δ * x) := by rw [← e]; rfl
  exact ⟨.mk0 δ (by rintro rfl; simpa using h 1), h⟩

@[irreducible] def fdiff : (Fld n)ˣ := (exists_fieldLinearForm_eq_trace n).choose
theorem fieldLinearForm_eq_trace (x) : fieldLinearForm n x = Algebra.trace ℚ (Fld n) (fdiff n * x) := by unfold fdiff; exact (exists_fieldLinearForm_eq_trace n).choose_spec x

theorem real_adelicLinearForm₂ (z) : (adelicLinearForm₂ n z).1 = Tate.tr (mixedEmbedding (Fld n) (fdiff n) * arch z) := by
  induction z using (Restriction.adele n).induction with
  | pure r c =>
    change (adelicLinearForm₂ n (adeleInclusion n r * algebraMap (Fld n) _ c)).1 = Tate.tr (_ * arch (adeleInclusion n r * algebraMap (Fld n) _ c))
    rw [adelicLinearForm₂_adeleInclusion_mul, adelicLinearForm₂_algebraMap, map_mul arch, arch_adeleInclusion, GaussianFoundations.Ideles.arch_algebraMap, mul_left_comm, ← Algebra.smul_def, map_smul, ← map_mul,
      Tate.tr_embedding, fieldLinearForm_eq_trace]; rfl
  | add x y p q => simp only [map_add, mul_add, Prod.fst_add, p, q]

theorem psi_adelicLinearForm₂ (z) : psi (adelicLinearForm₂ n z) = Tate.psi (algebraMap (Fld n) _ (fdiff n) * z) := by
  revert z
  refine Restrict.ext_both (fun a b => ?_) (continuous_psi.comp (continuous_adelicLinearForm₂ n)) (Tate.continuous_psi.comp (continuous_const.mul continuous_id))
  have o (w) : GaussianFoundations.Ideles.ev w (adeleInclusion n (1, 0)) = 0 := by
    rw [adeleInclusion_eq, show toAdele (1, 0) = Restrict.both ℚ (1, 0) from GaussianFoundations.Ideles.Adele.ext (by simp) fun v => by
      rw [Restrict.ev_both, map_zero]; exact congrArg (· v) (map_zero toFinite), Restrict.adeleMap_both]; simp
  have e : Restrict.both (Fld n) (a, b) = adeleInclusion n (1, 0) * algebraMap (Fld n) _ (a - b) + algebraMap (Fld n) _ b :=
    GaussianFoundations.Ideles.Adele.ext (by simp [Prod.mk_one_one]) fun w => by simp [o]
  rw [e, map_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← map_mul (algebraMap (Fld n) _), adelicLinearForm₂_algebraMap, psi_algebraMap, Tate.psi_algebraMap,
    psi_of_mem (by simp [adelicLinearForm₂_adeleInclusion_mul]), Tate.psi_integral fun w => by simp [o], real_adelicLinearForm₂, map_mul arch (algebraMap _ _ _), GaussianFoundations.Ideles.arch_algebraMap]

theorem psi_adelicCoordinates (x y) : psi (adelicCoordinates n x ⬝ᵥ (twist n).1 *ᵥ adelicCoordinates n y) = Tate.psi (algebraMap (Fld n) _ (fdiff n) * (x ⬝ᵥ y)) := by
  rw [← adelicLinearForm₂_dot, psi_adelicLinearForm₂]

end Grand
