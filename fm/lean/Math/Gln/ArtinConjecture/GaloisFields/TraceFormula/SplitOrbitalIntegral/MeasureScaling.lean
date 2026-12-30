import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.ShearCoordinates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal
open scoped Classical ComplexConjugate NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitUnipotentCoordinates

instance bK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable (Q : QS G) (n r : ℕ)

def lam' : Measure (SplitUnipotentCoordinates₂ Q n r) := ((Measure.pi fun _ : QL.InertMiddleCoordinates n r => Q.D.dx).prod
  (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx)).prod (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx)

def eE : (SplitCoordinateIndex n r → Q.x.K) ≃ᵐ SplitUnipotentCoordinates₂ Q n r :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SplitCoordinateIndex n r => Q.x.K)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ : QL.InertMiddleCoordinates n r ⊕ QL.OffBlockIndex n r => Q.x.K))
      (MeasurableEquiv.refl _))

theorem coe_eE_eq_eF : ⇑(eE Q n r) = eF Q n r := by funext y; rfl

theorem measurePreserving_eE : MeasurePreserving (eE Q n r) (Measure.pi fun _ => Q.D.dx) (lam' Q n r) := by
  have := Q.D.haar
  exact (MeasurePreserving.prod (measurePreserving_sumPiEquivProdPi (fun _ : QL.InertMiddleCoordinates n r ⊕ QL.OffBlockIndex n r => Q.D.dx))
    (MeasurePreserving.id _)).comp (measurePreserving_sumPiEquivProdPi (fun _ : SplitCoordinateIndex n r => Q.D.dx))

def A2 : Q.x.K ≃ₜ Q.x.K := Homeomorph.mulLeft₀ 2 two_ne_zero

def scE : SplitUnipotentCoordinates₂ Q n r ≃ᵐ SplitUnipotentCoordinates₂ Q n r :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrRight fun _ : QL.InertMiddleCoordinates n r => (A2 Q).toMeasurableEquiv) (MeasurableEquiv.refl _))
    (MeasurableEquiv.refl _)

theorem coe_scalingEquiv : ⇑(scE Q n r) = scF Q n r := by funext z; rfl

theorem exists_measurePreserving_scalingEquiv : ∃ c : ℝ≥0, 0 < c ∧ MeasurePreserving (scE Q n r) (lam' Q n r) (c • lam' Q n r) := by
  have := Q.D.haar
  let A := A2 Q
  have : (Q.D.dx.map A).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map Q.D.dx ({ A.toEquiv with map_add' := fun a b => mul_add 2 a b } : Q.x.K ≃+ Q.x.K)
      A.continuous A.symm.continuous
  let c := Measure.addHaarScalarFactor (Q.D.dx.map A) Q.D.dx
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hA : Q.D.dx.map A = c • Q.D.dx := Measure.isAddLeftInvariant_eq_smul _ _
  have hmp : MeasurePreserving (fun (y : QL.InertMiddleCoordinates n r → Q.x.K) p => A (y p))
      (Measure.pi fun _ => Q.D.dx) (Measure.pi fun _ => c • Q.D.dx) :=
    measurePreserving_pi _ _ fun _ => ⟨A.measurable, hA⟩
  have hs : (Measure.pi fun _ : QL.InertMiddleCoordinates n r => c • Q.D.dx) =
      (c ^ Fintype.card (QL.InertMiddleCoordinates n r)) • Measure.pi fun _ : QL.InertMiddleCoordinates n r => Q.D.dx := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]
  refine ⟨c ^ Fintype.card (QL.InertMiddleCoordinates n r), by positivity, ?_⟩
  have h2 := (hmp.prod (MeasurePreserving.id (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx))).prod
    (MeasurePreserving.id (Measure.pi fun _ : QL.OffBlockIndex n r => Q.D.dx))
  rw [hs, Measure.prod_smul_left, Measure.prod_smul_left] at h2
  exact h2

theorem T_mp' : ∃ c : ℝ≥0, 0 < c ∧ MeasurePreserving (Tm Q n r) (lam' Q n r) (c • lam' Q n r) ∧
    MeasurableEmbedding (Tm Q n r) := by
  have := Q.D.haar
  obtain ⟨c, hc, hsc⟩ := exists_measurePreserving_scalingEquiv Q n r
  obtain ⟨hT, eT⟩ := ArtinGaloisProofs.CayleyHaarScaling.sh_mp (rk n r) (fc Q n r) Q.D.dx (shear_eq_of_eq_on_lower_rank Q n r)
    (fun q => (continuous_shearCoordinate Q n r q).measurable) (3 * n)
  have hTm : Tm Q n r = scE Q n r ∘ eE Q n r ∘ ArtinGaloisProofs.CayleyHaarScaling.sh (rk n r) (fc Q n r) (3 * n) ∘ (eE Q n r).symm := by
    funext z
    have := coordinateChange_eq_scaling_shear Q n r ((eE Q n r).symm z)
    rw [← coe_eE_eq_eF Q n r, MeasurableEquiv.apply_symm_apply, ← coe_scalingEquiv Q n r] at this
    exact this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hTm]
    exact hsc.comp ((measurePreserving_eE Q n r).comp (hT.comp (MeasurePreserving.symm _ (measurePreserving_eE Q n r))))
  · rw [hTm]
    exact (scE Q n r).measurableEmbedding.comp ((eE Q n r).measurableEmbedding.comp
      (eT.comp (eE Q n r).symm.measurableEmbedding))

theorem lam_eq : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure Q n r =
    (ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ Fintype.card (QL.InertMiddleCoordinates n r)) • lam' Q n r := by
  have := Q.D.haar
  haveI : SigmaFinite (ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) • Q.D.dx) :=
    SMul.sigmaFinite (μ := Q.D.dx) (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))).toNNReal
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure lam'
  rw [← Measure.prod_smul_left, ← Measure.prod_smul_left]
  congr 2
  unfold QS.splitQuotientMeasure
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

theorem T_mp : ∃ c : ℝ≥0, 0 < c ∧ MeasurePreserving (Tm Q n r) (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure Q n r)
    (c • ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure Q n r) ∧ MeasurableEmbedding (Tm Q n r) := by
  obtain ⟨c, hc, hmp, he⟩ := T_mp' Q n r
  refine ⟨c, hc, ⟨hmp.measurable, ?_⟩, he⟩
  rw [lam_eq, Measure.map_smul, hmp.map_eq, smul_comm]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim))

end ArtinGaloisProofs.SplitUnipotentCoordinates
