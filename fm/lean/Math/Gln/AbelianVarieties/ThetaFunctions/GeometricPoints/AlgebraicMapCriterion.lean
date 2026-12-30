import Gln.AbelianVarieties.ThetaFunctions.Assembly.Action
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints.StructureMorphism

open Five CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : Fld}

theorem isAlg_iff {A : AbVar K} {B : AbVar F} {φ : Geo A →+ Geo B} : IsAlg φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMap (algebraMap K Qb)) ≫ specMap (algebraMap F Qb))
      ⟶ B.X, ∀ (P : Geo A) (s : spec (algebraMap F Qb) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.mor → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end ThetaGeometricPoints.StructureMorphism
