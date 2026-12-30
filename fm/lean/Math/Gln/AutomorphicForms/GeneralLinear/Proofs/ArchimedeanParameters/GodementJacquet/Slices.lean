import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.MatrixCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.FourierSchwartz
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ExtensionByZero

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

theorem slice {ι E : Type} [Fintype ι] [MeasurableSpace E] [Inhabited E] (ν : Measure E) [SigmaFinite ν] (i : ι)
    (f g : (ι → E) → ℂ) (hf : Integrable f (Measure.pi fun _ => ν)) (hg : Integrable g (Measure.pi fun _ => ν)) (c d : ℂ)
    (h : ∀ X, c * ∫ t, f (Function.update X i t) ∂ν = d * ∫ t, g (Function.update X i t) ∂ν) :
    c * ∫ X, f X ∂(Measure.pi fun _ => ν) = d * ∫ X, g X ∂(Measure.pi fun _ => ν) := by
  let Q : ι → Prop := fun j => j = i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => E) Q
  have he : MeasurePreserving e (Measure.pi fun _ => ν) _ := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) Q
  have : Unique {j // Q j} := ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.2⟩
  have hu : MeasurePreserving (MeasurableEquiv.funUnique {j // Q j} E) (@Measure.pi _ _ (Subtype.fintype Q) _ fun _ : {j // Q j} => ν) ν := by
    convert measurePreserving_funUnique ν {j // Q j}
  have key : ∀ F : (ι → E) → ℂ, Integrable F (Measure.pi fun _ => ν) → ∫ X, F X ∂(Measure.pi fun _ => ν) =
      ∫ y, ∫ t, F (Function.update (e.symm (fun _ => default, y)) i t) ∂ν ∂(Measure.pi fun _ : {j // ¬ Q j} => ν) := by
    intro F hF
    rw [← (he.symm e).integral_comp' F]
    refine (integral_prod_symm _ ((he.symm e).integrable_comp_of_integrable hF)).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ∫ x, F (e.symm (x, y)) ∂_ = _
    refine ((hu.symm _).integral_comp' fun x => F (e.symm (x, y))).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show F _ = F _
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [e, Q, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique]
    · simp [e, Q, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
  rw [key f hf, key g hg, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => h _)

end GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
