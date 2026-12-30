import Gln.AnabelianGeometry.RiemannExistence.Statement

noncomputable section

namespace NonPolarizableAndCovers

def LocalRiemannExistence {A : Type} [CommRing A] [Algebra ℂ A] {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)) (g : A) : Prop :=
  (Localization.awayMap (toIntFun p) g).Etale ∧ (Localization.awayMap (toIntFun p) g).Finite ∧
  IsHomeomorph (fun y : {y : Y // (p y).hom g ≠ 0} =>
    (⟨ev p y.1, y.2⟩ : {φ : Pts (IntFun p) // φ.hom (toIntFun p g) ≠ 0}))

end NonPolarizableAndCovers

end
