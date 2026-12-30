import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.Phase
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.splitFibrewiseChangeAllFields_holds : ArtinGalois.EllipticWhittakerLocal.SplitFibrewiseChangeAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitFibrewiseChangeAllFields
  intro F k _ _ _ _ _
  unfold ArtinGalois.EllipticWhittakerLocal.SplitFibrewiseChangeOfVariables
  intro G Q n r j hn hr hj Φ
  refine ⟨ArtinGaloisProofs.TriangularShearMeasure.Tm Q hr hj, fun w => rfl, fun x => ArtinGaloisProofs.TriangularShearMeasure.mp_fib Q hr hj x,
    ArtinGaloisProofs.TriangularShearMeasure.mp_joint Q hr hj, ?_⟩
  intro x q ζ
  rw [ArtinGaloisProofs.TriangularShearMeasure.arg_eq Q hr hj q ζ x hn, mul_assoc, ArtinGaloisProofs.TriangularShearMeasure.phase Q hr hj q ζ x]
  ring
