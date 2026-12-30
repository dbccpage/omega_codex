import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs

namespace Five.ActionOnPoints

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : AbVar F} {i : F →+* Ω}

noncomputable def gal (ψ : Fix (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def act (A : AbVar F) (ψ : Fix (Set.range i)) : A.Pts i →* A.Pts i where
  toFun P := gal ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem moves_iff (ψ : Fix (Set.range i)) {P Q : A.Pts i} : Moves ψ.1 P Q ↔ act A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end Five.ActionOnPoints
