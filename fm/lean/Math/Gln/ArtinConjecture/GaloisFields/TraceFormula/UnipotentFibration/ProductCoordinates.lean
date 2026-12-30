import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.MiddleEntries
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

abbrev SectionCoordinates₂ (g : GlobalChoices k) (m : ℕ) : Type := (QL.InertMiddleCoordinates m 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex m 0 → RamanujanSelberg.Ad k)

theorem isEmpty_YF_zero (m : ℕ) : IsEmpty (QL.OffBlockIndex m 0) :=
  ⟨fun p => p.2.2.2.2 ⟨Nat.zero_le _, by have := p.1.2.isLt; omega⟩⟩

theorem map_middleEntries_eq_pi (g : GlobalChoices k) (h5 : (g.Z (N - 2 * r)).μU.map (fun u : AdelicUpperUnipotent k (N - 2 * r) => (u : RamanujanSelberg.G k (N - 2 * r))) =
      (νX g (N - 2 * r) 0).map (yfull (N - 2 * r) 0)) :
    (g.Z (N - 2 * r)).μU.map (middleEntries N r) = Measure.pi fun _ : QL.InertMiddleCoordinates N r => g.μ := by
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  haveI := isEmpty_YF_zero (N - 2 * r)
  rw [middleEntries_eq, ← Measure.map_map Psi_cont.measurable continuous_subtype_val.measurable]
  have h5' : (g.Z (N - 2 * r)).μU.map Subtype.val = (νX g (N - 2 * r) 0).map (yfull (N - 2 * r) 0) := h5
  rw [h5', Measure.map_map Psi_cont.measurable yfull_cont.measurable]
  have e : Psi N r ∘ yfull (N - 2 * r) 0 =
      (MeasurableEquiv.piCongrLeft (fun _ => RamanujanSelberg.Ad k) (sg N r)) ∘ Prod.fst := by
    funext c p
    simp only [Function.comp_apply]
    rw [Psi_yfull]
    obtain ⟨q, rfl⟩ := (sg N r).surjective p
    rw [Equiv.symm_apply_apply, MeasurableEquiv.coe_piCongrLeft]
    exact (Equiv.piCongrLeft_apply_apply (P := fun _ => RamanujanSelberg.Ad k) (sg N r) c.1 q).symm
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) measurable_fst]
  simp only [νX]
  rw [Measure.map_fst_prod, Measure.pi_univ]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  exact (measurePreserving_piCongrLeft (fun _ : QL.InertMiddleCoordinates N r => g.μ) (sg N r)).map_eq

theorem measurePreserving_middleMeasurableEquiv_trans (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r)) (ν : Measure (FixedAdelicUnipotent g (N - 2 * r)))
    (hP : UnipotentProductMeasure g (N - 2 * r) e ν)
    (h5 : (g.Z (N - 2 * r)).μU.map (fun u : AdelicUpperUnipotent k (N - 2 * r) => (u : RamanujanSelberg.G k (N - 2 * r))) =
      (νX g (N - 2 * r) 0).map (yfull (N - 2 * r) 0)) :
    MeasurePreserving ((middleMeasurableEquiv N r).trans e.symm) (Measure.pi fun _ : QL.InertMiddleCoordinates N r => g.μ) (ν.prod (μY g (N - 2 * r) 0)) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map e.symm.measurable (middleMeasurableEquiv N r).measurable]
  have h1 : (Measure.pi fun _ : QL.InertMiddleCoordinates N r => g.μ).map (middleMeasurableEquiv N r) = (g.Z (N - 2 * r)).μU := by
    rw [← map_middleEntries_eq_pi g h5]
    exact MeasurableEquiv.map_map_symm (middleMeasurableEquiv N r)
  rw [h1, hP.2.2, MeasurableEquiv.map_symm_map]

theorem sh_meas {X : Type*} [MeasurableSpace X] (q : X → Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k))
    (hq : ∀ a b, Measurable fun x => q x a b) (z : X → QL.OffBlockIndex N r → RamanujanSelberg.Ad k) (hz : Measurable z) :
    Measurable fun x => OuterCoordinateShear N r (q x) (z x) := by
  refine measurable_pi_iff.2 fun p => ?_
  simp only [OuterCoordinateShear, co, Matrix.mul_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
  · simp only [iM, of_apply]
    split_ifs
    · exact hq _ _
    · exact measurable_const
    · exact measurable_const
  · exact ((continuous_yM.matrix_elem _ _).measurable).comp
      ((Continuous.prodMk continuous_const continuous_id).measurable.comp hz)

theorem coe_mem_adelicUnipotent (g : GlobalChoices k) {m : ℕ} (p : FixedAdelicUnipotent g m) : (p : RamanujanSelberg.G k m) ∈ AdelicUpperUnipotent k m := (Subgroup.mem_inf.1 p.2).1

def qV (g : GlobalChoices k) {m : ℕ} (p : FixedAdelicUnipotent g m) : Matrix (Fin m) (Fin m) (RamanujanSelberg.Ad k) := p.1.val
def inverseFirstMatrix (g : GlobalChoices k) {m : ℕ} (p : FixedAdelicUnipotent g m) : Matrix (Fin m) (Fin m) (RamanujanSelberg.Ad k) := (p.1⁻¹).val

theorem measurable_qV (g : GlobalChoices k) {m : ℕ} (a b : Fin m) : Measurable fun p : FixedAdelicUnipotent g m => qV g p a b :=
  (Units.continuous_val.matrix_elem a b).measurable.comp continuous_subtype_val.measurable

theorem measurable_qI (g : GlobalChoices k) {m : ℕ} (a b : Fin m) : Measurable fun p : FixedAdelicUnipotent g m => inverseFirstMatrix g p a b :=
  (Units.continuous_coe_inv.matrix_elem a b).measurable.comp continuous_subtype_val.measurable

def OuterCoordinateShear₂ (g : GlobalChoices k) (N r : ℕ) :
    (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) ≃ᵐ
      (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) where
  toFun x := (x.1, OuterCoordinateShear N r (inverseFirstMatrix g x.1.1) x.2)
  invFun x := (x.1, OuterCoordinateShear N r (qV g x.1.1) x.2)
  left_inv x := by
    refine Prod.ext rfl ?_
    show OuterCoordinateShear N r (qV g x.1.1) (OuterCoordinateShear N r (inverseFirstMatrix g x.1.1) x.2) = x.2
    rw [Sh_mul (qV g x.1.1) (inverseFirstMatrix g x.1.1) (blockTriangular_and_diag_eq_one_of_unipotent (inv_mem (coe_mem_adelicUnipotent g x.1.1))).1 (blockTriangular_and_diag_eq_one_of_unipotent (inv_mem (coe_mem_adelicUnipotent g x.1.1))).2]
    simp only [qV, inverseFirstMatrix]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Sh_one]
  right_inv x := by
    refine Prod.ext rfl ?_
    show OuterCoordinateShear N r (inverseFirstMatrix g x.1.1) (OuterCoordinateShear N r (qV g x.1.1) x.2) = x.2
    rw [Sh_mul (inverseFirstMatrix g x.1.1) (qV g x.1.1) (blockTriangular_and_diag_eq_one_of_unipotent (coe_mem_adelicUnipotent g x.1.1)).1 (blockTriangular_and_diag_eq_one_of_unipotent (coe_mem_adelicUnipotent g x.1.1)).2]
    simp only [qV, inverseFirstMatrix]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Sh_one]
  measurable_toFun := measurable_fst.prodMk
    (sh_meas _ (fun a b => (measurable_qI g a b).comp measurable_fst.fst) _ measurable_snd)
  measurable_invFun := measurable_fst.prodMk
    (sh_meas _ (fun a b => (measurable_qV g a b).comp measurable_fst.fst) _ measurable_snd)

set_option maxHeartbeats 800000 in
theorem measurePreserving_fibrationShear (g : GlobalChoices k) (ρ : Measure (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r))) [SFinite ρ] :
    MeasurePreserving (OuterCoordinateShear₂ g N r) (ρ.prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ))
      (ρ.prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ)) := by
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  have hm : Measurable (Function.uncurry fun (x : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r))
      (z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) => OuterCoordinateShear N r (inverseFirstMatrix g x.1) z) :=
    sh_meas (X := (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) (fun p => inverseFirstMatrix g p.1.1)
      (fun a b => (measurable_qI g a b).comp measurable_fst.fst) (fun p => p.2) measurable_snd
  have hg : ∀ x : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r),
      Measure.map (OuterCoordinateShear N r (inverseFirstMatrix g x.1)) (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ) = Measure.pi fun _ => g.μ := fun x =>
    (shear_rank g.μ (fun p : QL.OffBlockIndex N r => p.1.1.val) (OuterCoordinateShear N r (inverseFirstMatrix g x.1))
      (sh_meas (X := QL.OffBlockIndex N r → RamanujanSelberg.Ad k) (fun _ => inverseFirstMatrix g x.1) (fun a b => measurable_const) id measurable_id)
      (fun p b b' h => Sh_shear (blockTriangular_and_diag_eq_one_of_unipotent (inv_mem (coe_mem_adelicUnipotent g x.1))).1 (blockTriangular_and_diag_eq_one_of_unipotent (inv_mem (coe_mem_adelicUnipotent g x.1))).2 p b b' h)).map_eq
  exact (MeasurePreserving.id ρ).skew_product hm (Filter.Eventually.of_forall hg)

def FibrationProductCoordinates (g : GlobalChoices k) (N r : ℕ) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r)) :
    YCo k N r ≃ᵐ (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) :=
  (MeasurableEquiv.prodCongr ((middleMeasurableEquiv N r).trans e.symm) (MeasurableEquiv.refl _)).trans (OuterCoordinateShear₂ g N r)

theorem Th_mp (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r)) (ν : Measure (FixedAdelicUnipotent g (N - 2 * r)))
    (hP : UnipotentProductMeasure g (N - 2 * r) e ν)
    (h5 : (g.Z (N - 2 * r)).μU.map (fun u : AdelicUpperUnipotent k (N - 2 * r) => (u : RamanujanSelberg.G k (N - 2 * r))) =
      (νX g (N - 2 * r) 0).map (yfull (N - 2 * r) 0)) :
    MeasurePreserving (FibrationProductCoordinates g N r e) (νX g N r)
      ((ν.prod (μY g (N - 2 * r) 0)).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ)) := by
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  haveI := hP.1
  haveI := hP.2.1
  exact (measurePreserving_fibrationShear g _).comp ((measurePreserving_middleMeasurableEquiv_trans g e ν hP h5).prod (MeasurePreserving.id _))

theorem Th_symm (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    (FibrationProductCoordinates g N r e).symm x = (middleEntries N r (e x.1), OuterCoordinateShear N r (qV g x.1.1) x.2) := rfl

end ArtinGaloisProofs.UnipotentBlockFibration
