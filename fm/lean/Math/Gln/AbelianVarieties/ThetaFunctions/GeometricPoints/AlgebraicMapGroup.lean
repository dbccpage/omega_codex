import Gln.AbelianVarieties.ThetaFunctions.Assembly.Action
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapCriterion
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints

open NumberField Five CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : Fld}

theorem isAlg_id (A : AbVar K) : IsAlg (AddMonoidHom.id (Geo A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem IsAlg.comp {A : AbVar K} {B : AbVar F} {C : AbVar M} {ψ : Geo B →+ Geo C}
    {φ : Geo A →+ Geo B} (hψ : IsAlg ψ) (hφ : IsAlg φ) : IsAlg (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem IsAlg.add {A : AbVar K} {B : AbVar F} {φ ψ : Geo A →+ Geo B} (hφ : IsAlg φ)
    (hψ : IsAlg ψ) : IsAlg (φ + ψ) := by
  rw [StructureMorphism.isAlg_iff] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem IsAlg.neg {A : AbVar K} {B : AbVar F} {φ : Geo A →+ Geo B} (hφ : IsAlg φ) :
    IsAlg (-φ) := by
  rw [StructureMorphism.isAlg_iff] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end ThetaGeometricPoints
