import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints.StructureMorphism

open Five CategoryTheory AlgebraicGeometry Limits MonObj

theorem specMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMap g ≫ specMap f = specMap (g.comp f) := by
  simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem mor_comp {A : AbVar K} {i : K →+* R} (P : AdditiveValuedPoints A i) : P.mor ≫ A.X.hom = specMap i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : Fld}
end ThetaGeometricPoints.StructureMorphism
