import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.ScaledExchange
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)

instance sfO (n r m : ℕ) : SFinite (Q.FactoredOrbitalMeasure n r m) := by
  rw [← (measurePreserving_unflattenSixfold Q n r m).map_eq]; infer_instance

def Tm : (PP r Q.x.K × (W6 Q.x.K n r j × ((Fin r → Q.x.K) × (Fin r → Q.x.K)))) ≃ᵐ (PP r Q.x.K × W6 Q.x.K n r (j - 1)) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (unflattenSection Q.x.K n r j).symm).trans
    ((triangularShearEquiv (ht n r j) (fun x a => inc n r j (2 * Q.dv) x a) (continuous_shearIncrement (2 * Q.dv)) (increment_eq_of_eq_on_lower_height (2 * Q.dv) hr hj)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ((ScaledCoordinateExchange Q hr hj).trans (unflattenSixfold Q.x.K n r (j - 1)))))

theorem sectionChangeOfVariables_apply (x : PP r Q.x.K) (w : W6 Q.x.K n r j × ((Fin r → Q.x.K) × (Fin r → Q.x.K))) :
    Tm Q hr hj (x, w) = (x, unflattenSixfold Q.x.K n r (j - 1) (ScaledCoordinateExchange Q hr hj ((unflattenSection Q.x.K n r j).symm w +
      inc n r j (2 * Q.dv) x ((unflattenSection Q.x.K n r j).symm w)))) := rfl

theorem mp_fib (x : PP r Q.x.K) : MeasurePreserving (fun w => (Tm Q hr hj (x, w)).2)
    ((Q.FactoredOrbitalMeasure n r j).prod ((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx)))
    (Q.FactoredOrbitalMeasure n r (j - 1)) :=
  (measurePreserving_unflattenSixfold Q n r (j - 1)).comp ((measurePreserving_scaledCoordinateExchange Q hr hj).comp ((measurePreserving_triangularShearEquiv_snd (flatSectionMeasureFamily Q n r j) (ht n r j)
    (fun x a => inc n r j (2 * Q.dv) x a) (continuous_shearIncrement (2 * Q.dv)) (increment_eq_of_eq_on_lower_height (2 * Q.dv) hr hj) x).comp
    ((measurePreserving_unflattenSection Q n r j).symm (unflattenSection Q.x.K n r j))))

theorem mp_joint : MeasurePreserving (Tm Q hr hj)
    (((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx)).prod
      ((Q.FactoredOrbitalMeasure n r j).prod ((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx))))
    (((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx)).prod (Q.FactoredOrbitalMeasure n r (j - 1))) := by
  have := (MeasurePreserving.id ((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx))).skew_product
    (g := fun x w => (Tm Q hr hj (x, w)).2) (measurable_snd.comp (Tm Q hr hj).measurable)
    (Filter.Eventually.of_forall fun x => (mp_fib Q hr hj x).map_eq)
  convert this using 1
  funext p
  rfl

end ArtinGaloisProofs.TriangularShearMeasure
