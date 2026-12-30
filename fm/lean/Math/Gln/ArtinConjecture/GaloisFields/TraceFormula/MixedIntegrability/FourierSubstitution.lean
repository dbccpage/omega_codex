import Gln.ArtinConjecture.GaloisFields.TraceFormula.MixedIntegrability.FibrewiseSubstitution
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.RightReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MixedParameterIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS ArtinGaloisProofs.SplitOrbitStepPositive

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem continuous_upperLeftEmbedSplit_unitriangular {G : Glob F k} (Q : QS G) (l r : ℕ) :
    Continuous fun U : QL.Tri l → Q.x.K => Q.upperLeftEmbedSplit l r (Q.uT U) := by
  refine continuous_matrix fun i c => ?_
  simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
  split_ifs <;> first | exact continuous_const | exact continuous_apply _

theorem corner_inv {G : Glob F k} (Q : QS G) (l r : ℕ) (g : Q.x.G r) (U : QL.Tri l → Q.x.K) :
    (cornerG Q l r U g)⁻¹.val = Ring.inverse g.val.det • (Q.upperLeftEmbedSplit l r (Q.uT U) * g.val).adjugate := by
  rw [Matrix.coe_units_inv, cornerG_val, Matrix.inv_def, det_mul, det_upperLeftEmbedSplit_uT, one_mul]

theorem sr_subst {G : Glob F k} (Q : QS G) (n r j : ℕ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (g₁ g₂ : Q.x.G r)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (z : (Fin r → Q.x.K) × (Fin r → Q.x.K)) :
    SR Q n r j η g₁.val g₂.val U ((cornerG Q (j + r - n + 1) r U g₁).val *ᵥ z.1) (g₂.val *ᵥ z.2) =
      ((‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹ : ℝ) : ℂ) *
        ∫ y, η y * (Q.D.ψ (-(∑ i, y.1 i * z.1 i) + ∑ i, y.2 i * z.2 i) : ℂ) ∂muP Q.D r := by
  have h := pair_vecMul Q.D (cornerG Q (j + r - n + 1) r U g₁) g₂
    fun w => η w * (Q.D.ψ (-(∑ i, w.1 i * z.1 i) + ∑ i, w.2 i * z.2 i) : ℂ)
  have e : ∀ y : (Fin r → Q.x.K) × (Fin r → Q.x.K),
      (∑ i, (y.1 ᵥ* (cornerG Q (j + r - n + 1) r U g₁).val) i * z.1 i) =
        ∑ i, y.1 i * ((cornerG Q (j + r - n + 1) r U g₁).val *ᵥ z.1) i ∧
      (∑ i, (y.2 ᵥ* g₂.val) i * z.2 i) = ∑ i, y.2 i * (g₂.val *ᵥ z.2) i := fun y =>
    ⟨(dotProduct_mulVec y.1 _ z.1).symm, (dotProduct_mulVec y.2 g₂.val z.2).symm⟩
  simp only [(e _).1, (e _).2] at h
  have hd : (cornerG Q (j + r - n + 1) r U g₁).val.det = g₁.val.det := by
    rw [cornerG_val, det_mul, det_upperLeftEmbedSplit_uT, one_mul]
  rw [hd] at h
  unfold SR
  rw [← h]
  rfl

end ArtinGaloisProofs.MixedParameterIntegrability
