import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.IdealSheafModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.OfPoint

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Picard
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW

abbrev graph {κ : Type} [Field κ] {C : Over (Spec (.of κ))} (P : specOver κ κ ⟶ C) :
    Spec (.of κ) ⟶ pullback C.hom (specOver κ κ).hom := graphOver C.hom P.left (Over.w P)

def PicVariety : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (C : Over (Spec (.of κ))) [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
  [IsIntegral C.left] (_ : specOver κ κ ⟶ C), ∃ (A : AbelianVariety κ) (a : C ⟶ A.X), ∀ P Q : List (specOver κ κ ⟶ C), P.length = Q.length →
    (P.map (· ≫ a)).prod = (Q.map (· ≫ a)).prod →
      Nonempty ((P.map fun p => (graph p).ker).prod.module ≅ (Q.map fun p => (graph p).ker).prod.module)

def PicRatio : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (I J : X.IdealSheafData), Nonempty (I.module ≅ J.module) →
  ∃ g : X.functionField, g ≠ 0 ∧ ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
    (∀ i ∈ I.ideal U, ∃ j ∈ J.ideal U, algebraMap Γ(X, U) X.functionField j = g * algebraMap Γ(X, U) X.functionField i) ∧
    (∀ j ∈ J.ideal U, ∃ i ∈ I.ideal U, algebraMap Γ(X, U) X.functionField j = g * algebraMap Γ(X, U) X.functionField i)

def PicLocal : Prop := ∀ (κ F : Type) [Field κ] [Field F] [Algebra κ F] (X : Scheme.{0}) [IsIntegral X] (c : X ⟶ Spec (.of κ))
  [SmoothOfRelativeDimension 1 c] (ξ : Spec (.of F) ⟶ X) (pt : Pl κ F → (Spec (.of κ) ⟶ X)),
  IsIso (Scheme.stalkClosedPointTo (R := .of F) ξ) → (∀ V, Value ξ V (pt V)) → (∀ V, IsClosedImmersion (pt V)) →
    ∃ e : X.functionField →+* F, ∀ V : Pl κ F, ∃ (U : X.affineOpens) (_ : Nonempty (U : X.Opens)) (ζ : Γ(X, U) →+* V.1),
      (∀ s, (ζ s : F) = e (algebraMap Γ(X, U) X.functionField s)) ∧ ((pt V).ker.ideal U).map ζ = IsLocalRing.maximalIdeal V.1 ∧
        ∀ W, W ≠ V → ((pt W).ker.ideal U).map ζ = ⊤

end SectionsAndComplements.Jac.Picard
