import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafInternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.CategoryTheory.PresheavesOfModules.LocalIsomorphismsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorHomTensorSectionsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.SectionRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrameMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorPowerMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.SheafCondition
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_rightUnitor_hom_app_tensorSections_monoidalV2

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_rightUnitor_hom_app_tensorSections_monoidalV2.AlgebraicGeometry"

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.Modules Scheme.Modules.tensorSections"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Γ Modules Opens PresheafOfModules Modules.sheafify Modules.tensorSections"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "tensor sheafify tensorSections"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace UnitorSections

open Opposite TensorProduct

variable {X : Scheme.{u}}

abbrev adj (X : Scheme.{u}) := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

abbrev ι (X : Scheme.{u}) := SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

lemma sheafify_map_val_app_unit {P P' : X.PresheafOfModules} (g : P ⟶ P') (V : (X.Opens)ᵒᵖ) (z : P.obj V) :
    (((Modules.sheafify X).map g).val.app V) (((adj X).unit.app P).app V z) =
      ((adj X).unit.app P').app V (g.app V z) := by
  have h := (adj X).unit.naturality g
  exact (congr($(h.symm).app V z) :)

lemma counit_val_app_unit (N : X.Modules) (V : (X.Opens)ᵒᵖ) (y : N.val.obj V) :
    (((adj X).counit.app N).val.app V) (((adj X).unit.app ((ι X).obj N)).app V y) = y := by
  have h := (adj X).right_triangle_components N
  exact (congr($(h).app V y) :)

variable (N : X.Modules)

def tensorUnitIso : (Modules.sheafify X).obj ((ι X).obj N ⊗ 𝟙_ X.PresheafOfModules) ≅ N ⊗ 𝟙_ X.Modules :=
  (Functor.Monoidal.μIso (Modules.sheafify X) ((ι X).obj N) (𝟙_ X.PresheafOfModules)).symm ≪≫
    ((asIso (adj X).counit).app N ⊗ᵢ (Functor.Monoidal.εIso (Modules.sheafify X)).symm)

lemma tensorUnitIso_hom_comp_rightUnitor_hom :
    (tensorUnitIso N).hom ≫ (ρ_ N).hom =
      (Modules.sheafify X).map (ρ_ ((ι X).obj N)).hom ≫ (adj X).counit.app N := by
  dsimp only [tensorUnitIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, asIso_hom,
    MonoidalCategory.tensorIso_hom, Iso.symm_inv]
  (try (rw [MonoidalCategory.tensorIso_hom, Iso.app_hom, asIso_hom, Iso.symm_hom]))
  rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv, Functor.Monoidal.map_rightUnitor,
    MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  erw [← MonoidalCategory.rightUnitor_naturality ((adj X).counit.app N)]
  all_goals rfl

theorem rightUnitor_hom_app_tensorSections {U : X.Opens} (n : Γ(N, U)) (g : Γ(X, U)) :
    (ρ_ N).hom.app U (Modules.tensorSections (L := N) (M := 𝟙_ X.Modules) n g) = g • n := by
  have h := congr($(tensorUnitIso_hom_comp_rightUnitor_hom N).val.app (op U)
    (((adj X).unit.app ((ι X).obj N ⊗ 𝟙_ X.PresheafOfModules)).app (op U)
      ((n : N.val.obj (op U)) ⊗ₜ[Γ(X, U)] (g : (𝟙_ X.PresheafOfModules).obj (op U)))))
  have h' : (ρ_ N).hom.val.app (op U) ((tensorUnitIso N).hom.val.app (op U)
      (((adj X).unit.app ((ι X).obj N ⊗ 𝟙_ X.PresheafOfModules)).app (op U)
        ((n : N.val.obj (op U)) ⊗ₜ[Γ(X, U)] (g : (𝟙_ X.PresheafOfModules).obj (op U))))) =
      ((adj X).counit.app N).val.app (op U) (((Modules.sheafify X).map (ρ_ ((ι X).obj N)).hom).val.app (op U)
        (((adj X).unit.app ((ι X).obj N ⊗ 𝟙_ X.PresheafOfModules)).app (op U)
          ((n : N.val.obj (op U)) ⊗ₜ[Γ(X, U)] (g : (𝟙_ X.PresheafOfModules).obj (op U))))) := h
  change (ρ_ N).hom.val.app (op U) ((tensorUnitIso N).hom.val.app (op U)
      (((adj X).unit.app ((ι X).obj N ⊗ 𝟙_ X.PresheafOfModules)).app (op U)
        ((n : N.val.obj (op U)) ⊗ₜ[Γ(X, U)] (g : (𝟙_ X.PresheafOfModules).obj (op U))))) = g • n
  rw [h']
  letI : CommRing ((X.ringCatSheaf.obj).obj (op U)) := inferInstanceAs (CommRing Γ(X, U))

  exact (congrArg (((adj X).counit.app N).val.app (op U))
      (sheafify_map_val_app_unit (ρ_ ((ι X).obj N)).hom (op U) _)).trans
    ((counit_val_app_unit N (op U) _).trans (ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _))

end UnitorSections

end AlgebraicGeometry.Scheme.Modules

end

open CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_rightUnitor_hom_app_tensorSections_monoidalV2.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_rightUnitor_hom_app_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules in

theorem solution
    {X : Scheme.{u}} {N : X.Modules} {U : X.Opens} (n : Γ(N, U)) (g : Γ(X, U)) :
    (ρ_ N).hom.app U (AlgebraicGeometry.Scheme.Modules.tensorSections (L := N) (M := 𝟙_ X.Modules) n g) = g • n :=
  UnitorSections.rightUnitor_hom_app_tensorSections N n g
end S_AlgebraicGeometry_Scheme_Modules_rightUnitor_hom_app_tensorSections_monoidalV2
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.rightUnitor_hom_app_tensorSections_monoidalV2
    {X : Scheme.{u}} {N : X.Modules} {U : X.Opens} (n : Γ(N, U)) (g : Γ(X, U)) :
    (ρ_ N).hom.app U (AlgebraicGeometry.Scheme.Modules.tensorSections (L := N) (M := 𝟙_ X.Modules) n g) = g • n := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_rightUnitor_hom_app_tensorSections_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_sheafify_mu_app_tensorSections_monoidalV2

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_sheafify_mu_app_tensorSections_monoidalV2.AlgebraicGeometry"

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.Modules Scheme.Modules.sheafify Scheme.Modules.tensorSections"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Γ Modules Opens PresheafOfModules Modules.sheafify Modules.tensorSections"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "tensor sheafify tensorIsoSheafify tensorSections"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace SheafifyMu

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory Opposite TensorProduct"

variable {X : Scheme.{u}}

abbrev adj (X : Scheme.{u}) := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

abbrev ι (X : Scheme.{u}) := SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

variable (L M : X.Modules)

def sheafifyTensorIso : (Modules.sheafify X).obj ((ι X).obj L ⊗ (ι X).obj M) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (Modules.sheafify X) ((ι X).obj L) ((ι X).obj M)).symm ≪≫
    ((asIso (adj X).counit).app L ⊗ᵢ (asIso (adj X).counit).app M)

variable {L M}

lemma tensorSections_eq {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    Modules.tensorSections s t = (sheafifyTensorIso L M).hom.val.app (op U)
      (((adj X).unit.app ((ι X).obj L ⊗ (ι X).obj M)).app (op U)
        ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U)))) := rfl

lemma sheafify_map_val_app_unit {P P' : X.PresheafOfModules} (g : P ⟶ P') (V : (X.Opens)ᵒᵖ) (z : P.obj V) :
    (((Modules.sheafify X).map g).val.app V) (((adj X).unit.app P).app V z) =
      ((adj X).unit.app P').app V (g.app V z) := by
  have h := (adj X).unit.naturality g
  exact (congr($(h.symm).app V z) :)

lemma map_tensorHom_unit_comp (P Q : X.PresheafOfModules) :
    (Modules.sheafify X).map ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) ≫
      (sheafifyTensorIso ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q)).hom ≫
        Functor.LaxMonoidal.μ (Modules.sheafify X) P Q = 𝟙 _ := by
  have hP : (Modules.sheafify X).map ((adj X).unit.app P) ≫ (adj X).counit.app ((Modules.sheafify X).obj P) =
      𝟙 _ := (adj X).left_triangle_components P
  have hQ : (Modules.sheafify X).map ((adj X).unit.app Q) ≫ (adj X).counit.app ((Modules.sheafify X).obj Q) =
      𝟙 _ := (adj X).left_triangle_components Q
  dsimp only [sheafifyTensorIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, asIso_hom,
    MonoidalCategory.tensorIso_hom]
  rw [Functor.Monoidal.μIso_inv]
  simp only [← Category.assoc]
  erw [← Functor.OplaxMonoidal.δ_natural (Modules.sheafify X) ((adj X).unit.app P) ((adj X).unit.app Q)]
  rw [Category.assoc (Functor.OplaxMonoidal.δ (Modules.sheafify X) _ _)]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, hP, hQ]
  erw [MonoidalCategory.id_tensorHom_id, Category.comp_id]
  exact Functor.Monoidal.δ_μ _ _ _

theorem sheafify_μ_app_tensorSections (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (op U)) (y : Q.obj (op U)) :
    (Functor.LaxMonoidal.μ (Modules.sheafify X) P Q).app U
      (Modules.tensorSections (L := (Modules.sheafify X).obj P) (M := (Modules.sheafify X).obj Q)
        (((adj X).unit.app P).app (op U) x) (((adj X).unit.app Q).app (op U) y)) =
    ((adj X).unit.app (P ⊗ Q)).app (op U) (x ⊗ₜ[Γ(X, U)] y) := by

  have H := congr($(map_tensorHom_unit_comp P Q).val.app (op U)
    (((adj X).unit.app (P ⊗ Q)).app (op U) (x ⊗ₜ[Γ(X, U)] y)))

  have h1 := (sheafify_map_val_app_unit ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) (op U)
      (x ⊗ₜ[Γ(X, U)] y)).trans
    (congrArg (((adj X).unit.app ((ι X).obj ((Modules.sheafify X).obj P) ⊗
        (ι X).obj ((Modules.sheafify X).obj Q))).app (op U))
      (ModuleCat.MonoidalCategory.tensorHom_tmul (((adj X).unit.app P).app (op U))
        (((adj X).unit.app Q).app (op U)) x y))
  exact (congrArg (fun z => (Functor.LaxMonoidal.μ (Modules.sheafify X) P Q).val.app (op U)
    ((sheafifyTensorIso ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q)).hom.val.app (op U) z))
      h1).symm.trans H

end SheafifyMu

end AlgebraicGeometry.Scheme.Modules

end

open CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_sheafify_mu_app_tensorSections_monoidalV2.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_sheafify_mu_app_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules TensorProduct in

theorem solution {X : AlgebraicGeometry.Scheme.{u}} (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (Opposite.op U)) (y : Q.obj (Opposite.op U)) :
    (Functor.LaxMonoidal.μ (AlgebraicGeometry.Scheme.Modules.sheafify X) P Q).app U
      (AlgebraicGeometry.Scheme.Modules.tensorSections
        (L := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj P)
        (M := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj Q)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app (Opposite.op U) x)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app (Opposite.op U) y)) =
    ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (P ⊗ Q)).app (Opposite.op U)
      (x ⊗ₜ[Γ(X, U)] y) :=
  SheafifyMu.sheafify_μ_app_tensorSections P Q x y
end S_AlgebraicGeometry_Scheme_Modules_sheafify_mu_app_tensorSections_monoidalV2
end FermatProofs
end
section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Scheme.Modules.sheafify_mu_app_tensorSections_monoidalV2
    {X : AlgebraicGeometry.Scheme.{u}} (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (Opposite.op U)) (y : Q.obj (Opposite.op U)) :
    (Functor.LaxMonoidal.μ (AlgebraicGeometry.Scheme.Modules.sheafify X) P Q).app U
      (AlgebraicGeometry.Scheme.Modules.tensorSections
        (L := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj P)
        (M := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj Q)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app (Opposite.op U) x)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app (Opposite.op U) y)) =
    ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (P ⊗ Q)).app (Opposite.op U)
      (x ⊗ₜ[Γ(X, U)] y) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_sheafify_mu_app_tensorSections_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_associator_hom_app_tensorSections_monoidalV2
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal'
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_associator_hom_app_tensorSections_monoidalV2.AlgebraicGeometry"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom Scheme Scheme.Modules.Hom.app Scheme.Modules Scheme.Modules.tensorSections"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Hom Γ Hom.app Modules.Hom Modules.Hom.app Modules Opens PresheafOfModules Modules.sheafify Modules.tensorSections"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "presheaf Hom Hom.app sheafify tensorSections sheafify_mu_app_tensorSections_monoidalV2 tensorHom_app_tensorSections_monoidalV2"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace AssocSections

open Opposite TensorProduct

variable {X : Scheme.{u}}

abbrev adj (X : Scheme.{u}) := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

abbrev ι (X : Scheme.{u}) := SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

abbrev eta (P : X.PresheafOfModules) (U : X.Opens) (x : P.obj (op U)) : Γ((Modules.sheafify X).obj P, U) :=
  ((adj X).unit.app P).app (op U) x

lemma comp_app_apply {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C) (U : X.Opens) (a : Γ(A, U)) :
    (f ≫ g).app U a = g.app U (f.app U a) := rfl

lemma id_app_apply {A : X.Modules} (U : X.Opens) (a : Γ(A, U)) : (𝟙 A : A ⟶ A).app U a = a := rfl

lemma iso_app_injective {A B : X.Modules} (e : A ≅ B) (U : X.Opens) : Function.Injective (e.hom.app U) := by
  intro a b h
  have h2 := congrArg (e.inv.app U) h
  rw [← comp_app_apply, ← comp_app_apply, e.hom_inv_id, id_app_apply, id_app_apply] at h2
  exact h2

lemma whiskerLeft_app_tensorSections {L M M' : X.Modules} (f : M ⟶ M') {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ◁ f).app U (tensorSections s t) = tensorSections s (f.app U t) := by
  rw [← id_tensorHom, tensorHom_app_tensorSections_monoidalV2]
  rfl

lemma whiskerRight_app_tensorSections {L L' M : X.Modules} (f : L ⟶ L') {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    (f ▷ M).app U (tensorSections s t) = tensorSections (f.app U s) t := by
  rw [← tensorHom_id, tensorHom_app_tensorSections_monoidalV2]
  rfl

lemma sheafify_map_app_eta {P P' : X.PresheafOfModules} (g : P ⟶ P') (U : X.Opens) (z : P.obj (op U)) :
    ((Modules.sheafify X).map g).app U (eta P U z) = eta P' U (g.app (op U) z) := by
  have h := (adj X).unit.naturality g
  exact (congr($(h.symm).app (op U) z) :)

lemma counit_app_eta (N : X.Modules) (U : X.Opens) (y : Γ(N, U)) :
    Scheme.Modules.Hom.app (M := (Modules.sheafify X).obj ((ι X).obj N)) (N := N)
      ((adj X).counit.app N) U (eta ((ι X).obj N) U y) = y := by
  have h := (adj X).right_triangle_components N
  exact (congr($(h).app (op U) y) :)

theorem associator_sheafify (P Q R : X.PresheafOfModules) (U : X.Opens)
    (x : P.obj (op U)) (y : Q.obj (op U)) (z : R.obj (op U)) :
    (α_ ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q) ((Modules.sheafify X).obj R)).hom.app U
        (tensorSections (tensorSections (eta P U x) (eta Q U y)) (eta R U z)) =
      tensorSections (eta P U x) (tensorSections (eta Q U y) (eta R U z)) := by
  let F := Modules.sheafify X
  apply iso_app_injective
    (whiskerLeftIso (F.obj P) (Functor.Monoidal.μIso F Q R) ≪≫ Functor.Monoidal.μIso F P (Q ⊗ R)) U
  have hassoc := Functor.LaxMonoidal.associativity F P Q R
  rw [Iso.trans_hom, whiskerLeftIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_hom]
  rw [← comp_app_apply, ← hassoc, comp_app_apply, comp_app_apply, whiskerRight_app_tensorSections,
    sheafify_mu_app_tensorSections_monoidalV2, sheafify_mu_app_tensorSections_monoidalV2,
    sheafify_map_app_eta, comp_app_apply, whiskerLeft_app_tensorSections,
    sheafify_mu_app_tensorSections_monoidalV2, sheafify_mu_app_tensorSections_monoidalV2]
  rfl

theorem associator_hom_app_tensorSections {L M N : X.Modules} {U : X.Opens}
    (l : Γ(L, U)) (m : Γ(M, U)) (n : Γ(N, U)) :
    (α_ L M N).hom.app U (tensorSections (L := L ⊗ M) (M := N) (tensorSections l m) n) =
      tensorSections (L := L) (M := M ⊗ N) l (tensorSections m n) := by
  let εL : (Modules.sheafify X).obj ((ι X).obj L) ⟶ L := (adj X).counit.app L
  let εM : (Modules.sheafify X).obj ((ι X).obj M) ⟶ M := (adj X).counit.app M
  let εN : (Modules.sheafify X).obj ((ι X).obj N) ⟶ N := (adj X).counit.app N
  have hnat := MonoidalCategory.associator_naturality εL εM εN
  have hl : εL.app U (eta ((ι X).obj L) U l) = l := counit_app_eta L U l
  have hm : εM.app U (eta ((ι X).obj M) U m) = m := counit_app_eta M U m
  have hn : εN.app U (eta ((ι X).obj N) U n) = n := counit_app_eta N U n
  have h1 : ((εL ⊗ₘ εM) ⊗ₘ εN).app U
      (tensorSections (tensorSections (eta ((ι X).obj L) U l) (eta ((ι X).obj M) U m)) (eta ((ι X).obj N) U n)) =
      tensorSections (tensorSections l m) n := by
    rw [tensorHom_app_tensorSections_monoidalV2, tensorHom_app_tensorSections_monoidalV2, hl, hm, hn]
  have h2 : (εL ⊗ₘ (εM ⊗ₘ εN)).app U
      (tensorSections (eta ((ι X).obj L) U l) (tensorSections (eta ((ι X).obj M) U m) (eta ((ι X).obj N) U n))) =
      tensorSections l (tensorSections m n) := by
    rw [tensorHom_app_tensorSections_monoidalV2, tensorHom_app_tensorSections_monoidalV2, hl, hm, hn]
  rw [← h1, ← comp_app_apply, hnat, comp_app_apply, associator_sheafify, h2]

end AssocSections

end AlgebraicGeometry.Scheme.Modules

end

open CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_associator_hom_app_tensorSections_monoidalV2.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_associator_hom_app_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {X : Scheme.{u}} {L M N : X.Modules} {U : X.Opens} (l : Γ(L, U)) (m : Γ(M, U)) (n : Γ(N, U)) :
    (α_ L M N).hom.app U
        (AlgebraicGeometry.Scheme.Modules.tensorSections (L := L ⊗ M) (M := N)
          (AlgebraicGeometry.Scheme.Modules.tensorSections l m) n) =
      AlgebraicGeometry.Scheme.Modules.tensorSections (L := L) (M := M ⊗ N) l
        (AlgebraicGeometry.Scheme.Modules.tensorSections m n) :=
  AssocSections.associator_hom_app_tensorSections l m n
end S_AlgebraicGeometry_Scheme_Modules_associator_hom_app_tensorSections_monoidalV2
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal'
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.associator_hom_app_tensorSections_monoidalV2
    {X : Scheme.{u}} {L M N : X.Modules} {U : X.Opens} (l : Γ(L, U)) (m : Γ(M, U)) (n : Γ(N, U)) :
    (α_ L M N).hom.app U
        (AlgebraicGeometry.Scheme.Modules.tensorSections (L := L ⊗ M) (M := N)
          (AlgebraicGeometry.Scheme.Modules.tensorSections l m) n) =
      AlgebraicGeometry.Scheme.Modules.tensorSections (L := L) (M := M ⊗ N) l
        (AlgebraicGeometry.Scheme.Modules.tensorSections m n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_associator_hom_app_tensorSections_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_tensorPowAdd_hom_app_tensorSections_tensorPowSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} (g : Γ(L, U)) (m n : ℕ) :
    (Scheme.Modules.tensorPowAdd L m n).hom.app U
        (Scheme.Modules.tensorSections (L := L.tensorPow m) (M := L.tensorPow n)
          (Scheme.Modules.tensorPowSection g m) (Scheme.Modules.tensorPowSection g n)) =
      Scheme.Modules.tensorPowSection g (m + n) := by
  induction n with
  | zero =>
    have h := rightUnitor_hom_app_tensorSections_monoidalV2 (N := L.tensorPow m) (U := U)
      (tensorPowSection g m) (1 : Γ(X, U))
    rw [one_smul] at h
    exact h
  | succ n ih =>
    show ((α_ (L.tensorPow m) (L.tensorPow n) L).symm ≪≫ whiskerRightIso (tensorPowAdd L m n) L).hom.app U
        (tensorSections (L := L.tensorPow m) (M := L.tensorPow n ⊗ L) (tensorPowSection g m)
          (tensorSections (L := L.tensorPow n) (M := L) (tensorPowSection g n) g)) =
      tensorSections (L := L.tensorPow (m + n)) (M := L) (tensorPowSection g (m + n)) g
    have hα : (α_ (L.tensorPow m) (L.tensorPow n) L).inv.app U
        (tensorSections (L := L.tensorPow m) (M := L.tensorPow n ⊗ L) (tensorPowSection g m)
          (tensorSections (L := L.tensorPow n) (M := L) (tensorPowSection g n) g)) =
        tensorSections (L := L.tensorPow m ⊗ L.tensorPow n) (M := L)
          (tensorSections (L := L.tensorPow m) (M := L.tensorPow n) (tensorPowSection g m) (tensorPowSection g n)) g := by
      rw [← associator_hom_app_tensorSections_monoidalV2, ← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        Iso.hom_inv_id, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]
    rw [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, hα,
      ← tensorHom_id, tensorHom_app_tensorSections_monoidalV2, ih, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]
end S_AlgebraicGeometry_Scheme_Modules_tensorPowAdd_hom_app_tensorSections_tensorPowSection
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry open AlgebraicGeometry.Scheme.Modules hiding rightUnitor_hom_app_tensorSections_monoidalV2 associator_hom_app_tensorSections_monoidalV2 tensorHom_app_tensorSections_monoidalV2

theorem AlgebraicGeometry.Scheme.Modules.tensorPowAdd_hom_app_tensorSections_tensorPowSection
    {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} (g : Γ(L, U)) (m n : ℕ) :
    (Scheme.Modules.tensorPowAdd L m n).hom.app U
        (Scheme.Modules.tensorSections (L := L.tensorPow m) (M := L.tensorPow n)
          (Scheme.Modules.tensorPowSection g m) (Scheme.Modules.tensorPowSection g n)) =
      Scheme.Modules.tensorPowSection g (m + n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_tensorPowAdd_hom_app_tensorSections_tensorPowSection.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

noncomputable section

namespace SectionRingConstruction

open Opposite DirectSum

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)

theorem app_map {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    N.presheaf.map i.op (φ.app U s) = φ.app V (M.presheaf.map i.op s) := by
  have h := φ.mapPresheaf.naturality i.op
  exact (congrFun (congrArg (fun k => (ConcreteCategory.hom k : Γ(M, U) → Γ(N, V))) h) s).symm

set_option linter.unusedVariables false in

def Sec (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules) (n : ℕ) : Type u := Γ(L.tensorPow n, ⊤)

scoped instance (n : ℕ) : AddCommGroup (Sec f L n) := inferInstanceAs (AddCommGroup Γ(L.tensorPow n, ⊤))

scoped instance (n : ℕ) : Module Γ(X, ⊤) (Sec f L n) := inferInstanceAs (Module Γ(X, ⊤) Γ(L.tensorPow n, ⊤))

def baseHom : S →+* Γ(X, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom

theorem baseHom_apply (s : S) : baseHom f s = GradedOAlgebra.baseScalar f s := rfl

scoped instance (n : ℕ) : Module S (Sec f L n) := Module.compHom (Sec f L n) (baseHom f)

theorem smul_def (n : ℕ) (s : S) (a : Sec f L n) :
    s • a = (GradedOAlgebra.baseScalar f s • (a : Γ(L.tensorPow n, ⊤)) : Γ(L.tensorPow n, ⊤)) := rfl

def mulSec {m n : ℕ} (a : Sec f L m) (b : Sec f L n) : Sec f L (m + n) :=
  ((tensorPowAdd L m n).hom.app ⊤ (tensorSections (L := L.tensorPow m) (M := L.tensorPow n) a b) :
    Γ(L.tensorPow (m + n), ⊤))

scoped instance : GradedMonoid.GMul (Sec f L) where
  mul a b := mulSec f L a b

scoped instance : GradedMonoid.GOne (Sec f L) where
  one := (unitSection ⊤ : Γ(𝟙_ X.Modules, ⊤))

theorem gradedMul_sec_def {m n : ℕ} (a : Sec f L m) (b : Sec f L n) :
    GradedMonoid.GMul.mul a b =
      ((tensorPowAdd L m n).hom.app ⊤ (tensorSections (L := L.tensorPow m) (M := L.tensorPow n) a b) :
        Γ(L.tensorPow (m + n), ⊤)) := rfl

theorem gone_def : (GradedMonoid.GOne.one : Sec f L 0) = (unitSection ⊤ : Γ(𝟙_ X.Modules, ⊤)) := rfl

scoped instance : DirectSum.GNonUnitalNonAssocSemiring (Sec f L) where
  mul_zero a := by
    rw [gradedMul_sec_def]
    erw [tensorSections_zero_right]
    exact ((tensorPowAdd L _ _).hom.app ⊤).hom.map_zero
  zero_mul b := by
    rw [gradedMul_sec_def]
    erw [tensorSections_zero_left]
    exact ((tensorPowAdd L _ _).hom.app ⊤).hom.map_zero
  mul_add a b c := by
    rw [gradedMul_sec_def, gradedMul_sec_def, gradedMul_sec_def]
    erw [tensorSections_add_right]
    exact ((tensorPowAdd L _ _).hom.app ⊤).hom.map_add _ _
  add_mul a b c := by
    rw [gradedMul_sec_def, gradedMul_sec_def, gradedMul_sec_def]
    erw [tensorSections_add_left]
    exact ((tensorPowAdd L _ _).hom.app ⊤).hom.map_add _ _

section Frames

variable [Fact (Scheme.Modules.IsInvertible L)]

def frU (x : X) : X.Opens :=
  (IsInvertible.exists_isFrameOn_monoidalV2 (Fact.out : Scheme.Modules.IsInvertible L) x).choose

def frG (x : X) : Γ(L, frU L x) :=
  (IsInvertible.exists_isFrameOn_monoidalV2 (Fact.out : Scheme.Modules.IsInvertible L) x).choose_spec.choose

theorem mem_frU (x : X) : x ∈ frU L x :=
  (IsInvertible.exists_isFrameOn_monoidalV2 (Fact.out : Scheme.Modules.IsInvertible L) x).choose_spec.choose_spec.1

theorem isFrameOn_frG (x : X) : IsFrameOn (frG L x) (frU L x) :=
  (IsInvertible.exists_isFrameOn_monoidalV2 (Fact.out : Scheme.Modules.IsInvertible L) x).choose_spec.choose_spec.2

theorem top_le_iSup_frU : (⊤ : X.Opens) ≤ ⨆ x, frU L x :=
  fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, mem_frU L y⟩

def frG' (x : X) : Γ(L, frU L x) := L.presheaf.map (homOfLE (le_refl (frU L x))).op (frG L x)

def frE (x : X) (n : ℕ) : Γ(L.tensorPow n, frU L x) := tensorPowSection (frG' L x) n

theorem bijective_smul_frE (x : X) (n : ℕ) :
    Function.Bijective fun g : Γ(X, frU L x) => g • frE L x n := by
  have h := ((isFrameOn_frG L x).tensorPowSection_monoidalV2 n) (le_refl _) (le_refl _)
  have e : (L.tensorPow n).presheaf.map (homOfLE (le_refl (frU L x))).op (tensorPowSection (frG L x) n) =
      frE L x n := map_tensorPowSection _ _ _
  simpa only [e] using h

def resU (x : X) (n : ℕ) (c : Γ(L.tensorPow n, ⊤)) : Γ(L.tensorPow n, frU L x) :=
  (L.tensorPow n).presheaf.map (homOfLE (le_top : frU L x ≤ ⊤)).op c

def coef (x : X) (n : ℕ) (c : Γ(L.tensorPow n, ⊤)) : Γ(X, frU L x) :=
  (Equiv.ofBijective _ (bijective_smul_frE L x n)).symm (resU L x n c)

theorem coef_smul_frE (x : X) (n : ℕ) (c : Γ(L.tensorPow n, ⊤)) :
    coef L x n c • frE L x n = resU L x n c :=
  (Equiv.ofBijective _ (bijective_smul_frE L x n)).apply_symm_apply (resU L x n c)

theorem coef_eq_of_smul_eq (x : X) (n : ℕ) (c : Γ(L.tensorPow n, ⊤)) (a : Γ(X, frU L x))
    (h : a • frE L x n = resU L x n c) : coef L x n c = a :=
  (bijective_smul_frE L x n).1 ((coef_smul_frE L x n c).trans h.symm)

theorem coef_zero (x : X) (n : ℕ) : coef L x n 0 = 0 :=
  coef_eq_of_smul_eq L x n 0 0 (by rw [zero_smul, resU, map_zero])

theorem coef_add (x : X) (n : ℕ) (c d : Γ(L.tensorPow n, ⊤)) :
    coef L x n (c + d) = coef L x n c + coef L x n d :=
  coef_eq_of_smul_eq L x n _ _ (by rw [add_smul, coef_smul_frE, coef_smul_frE, resU, resU, resU, map_add])

theorem coef_smul (x : X) (n : ℕ) (r : Γ(X, ⊤)) (c : Γ(L.tensorPow n, ⊤)) :
    coef L x n (r • c) = X.presheaf.map (homOfLE (le_top : frU L x ≤ ⊤)).op r * coef L x n c :=
  coef_eq_of_smul_eq L x n _ _ (by rw [mul_smul, coef_smul_frE, resU, resU, Scheme.Modules.map_smul])

theorem coef_gradedMul (x : X) {m n : ℕ} (a : Sec f L m) (b : Sec f L n) :
    coef L x (m + n) (GradedMonoid.GMul.mul a b) = coef L x m a * coef L x n b := by
  apply coef_eq_of_smul_eq
  rw [resU, gradedMul_sec_def, app_map, map_homOfLE_tensorSections]
  change (coef L x m a * coef L x n b) • frE L x (m + n) =
    (tensorPowAdd L m n).hom.app (frU L x) (tensorSections (resU L x m a) (resU L x n b))
  rw [← coef_smul_frE, ← coef_smul_frE, tensorSections_smul_left, tensorSections_smul_right, Hom.app_smul,
    Hom.app_smul, smul_smul]
  simp only [frE]
  rw [tensorPowAdd_hom_app_tensorSections_tensorPowSection]

theorem coef_gone (x : X) : coef L x 0 (GradedMonoid.GOne.one : Sec f L 0) = 1 :=
  coef_eq_of_smul_eq L x 0 _ _ (by
    rw [one_smul, gone_def, resU]
    exact (map_unitSection (homOfLE (le_top : frU L x ≤ ⊤))).symm)

theorem eq_zero_of_forall_coef_eq_zero {n : ℕ} (c : Γ(L.tensorPow n, ⊤)) (h : ∀ x, coef L x n c = 0) : c = 0 := by
  refine (AlgebraicGeometry.Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible (L.tensorPow n)
    (frU L) ⊤ (fun _ => le_top) (top_le_iSup_frU L)).1 c 0 fun x => ?_
  rw [map_zero]
  change resU L x n c = 0
  rw [← coef_smul_frE, h x, zero_smul]

abbrev Tgt : Type u := ∀ x : X, Polynomial Γ(X, frU L x)

def coefHom (n : ℕ) : Sec f L n →+ Tgt L where
  toFun c := fun x => Polynomial.monomial n (coef L x n c)
  map_zero' := by funext x; simp only [Pi.zero_apply]; erw [coef_zero]; exact map_zero _
  map_add' c d := by funext x; simp only [Pi.add_apply]; erw [coef_add]; exact map_add _ _ _

theorem coefHom_apply (n : ℕ) (c : Sec f L n) (x : X) :
    coefHom f L n c x = Polynomial.monomial n (coef L x n c) := rfl

def F : (⨁ n, Sec f L n) →+ Tgt L := DirectSum.toAddMonoid (coefHom f L)

theorem F_of (n : ℕ) (c : Sec f L n) : F f L (DirectSum.of (Sec f L) n c) = coefHom f L n c :=
  DirectSum.toAddMonoid_of _ _ _

theorem F_mul (r s : ⨁ n, Sec f L n) : F f L (r * s) = F f L r * F f L s := by
  induction r using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add r₁ r₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | of m a =>
    induction s using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add s₁ s₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | of n b =>
      rw [DirectSum.of_mul_of, F_of, F_of, F_of]
      funext x
      rw [Pi.mul_apply, coefHom_apply, coefHom_apply, coefHom_apply, Polynomial.monomial_mul_monomial,
        coef_gradedMul]

theorem F_one : F f L 1 = 1 := by
  rw [DirectSum.one_def, F_of]
  funext x
  rw [coefHom_apply, Pi.one_apply, coef_gone, Polynomial.monomial_zero_one]

theorem F_apply_coeff (r : ⨁ n, Sec f L n) (x : X) (n : ℕ) :
    (F f L r x).coeff n = coef L x n (r n) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of r]
  rw [map_sum, Finset.sum_apply, Polynomial.finsetSum_coeff]
  simp only [F_of, coefHom_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' r.support n]
  split_ifs with h
  · rfl
  · rw [DFinsupp.notMem_support_iff.1 h]
    exact (coef_zero L x n).symm

theorem F_injective : Function.Injective (F f L) := by
  intro r s h
  rw [← sub_eq_zero]
  have h0 : F f L (r - s) = 0 := by rw [map_sub, h, sub_self]
  ext n
  change ((r - s) n : Γ(L.tensorPow n, ⊤)) = 0
  apply eq_zero_of_forall_coef_eq_zero L
  intro x
  rw [← F_apply_coeff, h0, Pi.zero_apply, Polynomial.coeff_zero]

end Frames

end SectionRingConstruction
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing.SectionRingConstruction"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing.SectionRingConstruction"

noncomputable section

namespace SectionRingConstruction

open Opposite DirectSum

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
variable [Fact (Scheme.Modules.IsInvertible L)]

theorem one_mul' (a : ⨁ n, Sec f L n) : 1 * a = a :=
  F_injective f L (by rw [F_mul, F_one, one_mul])

theorem mul_one' (a : ⨁ n, Sec f L n) : a * 1 = a :=
  F_injective f L (by rw [F_mul, F_one, mul_one])

theorem mul_assoc' (a b c : ⨁ n, Sec f L n) : a * b * c = a * (b * c) :=
  F_injective f L (by rw [F_mul, F_mul, F_mul, F_mul, mul_assoc])

theorem mul_comm' (a b : ⨁ n, Sec f L n) : a * b = b * a :=
  F_injective f L (by rw [F_mul, F_mul, mul_comm])

scoped instance instCommRing : CommRing (⨁ n, Sec f L n) :=
  { (inferInstance : NonUnitalNonAssocSemiring (⨁ n, Sec f L n)),
    (inferInstance : AddCommGroup (⨁ n, Sec f L n)),
    (inferInstance : One (⨁ n, Sec f L n)) with
    one_mul := one_mul' f L
    mul_one := mul_one' f L
    mul_assoc := mul_assoc' f L
    mul_comm := mul_comm' f L }

def cS (s : S) : Tgt L := fun x =>
  Polynomial.C (X.presheaf.map (homOfLE (le_top : frU L x ≤ ⊤)).op (GradedOAlgebra.baseScalar f s))

theorem F_smul (s : S) (r : ⨁ n, Sec f L n) : F f L (s • r) = cS f L s * F f L r := by
  induction r using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add r₁ r₂ h₁ h₂ => rw [smul_add, map_add, map_add, mul_add, h₁, h₂]
  | of n a =>
    rw [← DirectSum.of_smul, F_of, F_of]
    funext x
    rw [Pi.mul_apply, coefHom_apply, coefHom_apply, cS, Polynomial.C_mul_monomial, smul_def]
    erw [coef_smul]

theorem smul_mul' (s : S) (a b : ⨁ n, Sec f L n) : s • a * b = s • (a * b) :=
  F_injective f L (by rw [F_mul, F_smul, F_smul, F_mul, mul_assoc])

theorem mul_smul' (s : S) (a b : ⨁ n, Sec f L n) : a * s • b = s • (a * b) :=
  F_injective f L (by rw [F_mul, F_smul, F_smul, F_mul, mul_left_comm])

scoped instance instAlgebra : Algebra S (⨁ n, Sec f L n) := Algebra.ofModule (smul_mul' f L) (mul_smul' f L)

def 𝓡 (n : ℕ) : Submodule S (⨁ n, Sec f L n) where
  carrier := Set.range (DirectSum.of (Sec f L) n)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  smul_mem' := by
    rintro s _ ⟨a, rfl⟩
    exact ⟨s • a, DirectSum.of_smul _ _ _ _⟩

omit [Fact (Scheme.Modules.IsInvertible L)] in
theorem mem_𝓡_iff {n : ℕ} (r : ⨁ n, Sec f L n) : r ∈ 𝓡 f L n ↔ ∃ a, DirectSum.of (Sec f L) n a = r := Iff.rfl

scoped instance : SetLike.GradedMonoid (𝓡 f L) where
  one_mem := ⟨GradedMonoid.GOne.one, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨GradedMonoid.GMul.mul a b, (DirectSum.of_mul_of a b).symm⟩

def toPiece (n : ℕ) : Sec f L n →+ 𝓡 f L n where
  toFun a := ⟨DirectSum.of (Sec f L) n a, a, rfl⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

def decomposeHom : (⨁ n, Sec f L n) →+ ⨁ n, 𝓡 f L n :=
  DirectSum.toAddMonoid fun n => (DirectSum.of (fun n => 𝓡 f L n) n).comp (toPiece f L n)

theorem decomposeHom_of (n : ℕ) (a : Sec f L n) :
    decomposeHom f L (DirectSum.of (Sec f L) n a) = DirectSum.of (fun n => 𝓡 f L n) n (toPiece f L n a) :=
  DirectSum.toAddMonoid_of _ _ _

theorem coe_comp_decomposeHom :
    (DirectSum.coeAddMonoidHom (𝓡 f L)).comp (decomposeHom f L) = AddMonoidHom.id _ := by
  classical
  refine DirectSum.addHom_ext fun n a => ?_
  rw [AddMonoidHom.comp_apply, decomposeHom_of, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
  rfl

theorem decomposeHom_comp_coe :
    (decomposeHom f L).comp (DirectSum.coeAddMonoidHom (𝓡 f L)) = AddMonoidHom.id _ := by
  classical
  refine DirectSum.addHom_ext fun n y => ?_
  obtain ⟨_, a, rfl⟩ := y
  rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
  exact decomposeHom_of f L n a

scoped instance : DirectSum.Decomposition (𝓡 f L) where
  decompose' := decomposeHom f L
  left_inv r := by
    have := congrArg (fun k => k r) (coe_comp_decomposeHom f L)
    exact this
  right_inv y := by
    have := congrArg (fun k => k y) (decomposeHom_comp_coe f L)
    exact this

scoped instance instGradedAlgebra : GradedAlgebra (𝓡 f L) :=
  { (inferInstance : SetLike.GradedMonoid (𝓡 f L)), (inferInstance : DirectSum.Decomposition (𝓡 f L)) with }

def ι (n : ℕ) (x : 𝓡 f L n) : Γ(L.tensorPow n, ⊤) := ((x : ⨁ n, Sec f L n) n : Sec f L n)

omit [Fact (Scheme.Modules.IsInvertible L)] in
theorem ι_of (n : ℕ) (a : Sec f L n) (h : DirectSum.of (Sec f L) n a ∈ 𝓡 f L n) :
    ι f L n ⟨DirectSum.of (Sec f L) n a, h⟩ = a :=
  DirectSum.of_eq_same n a

theorem isSectionRing : GradedOAlgebra.IsSectionRing f L (⨁ n, Sec f L n) (𝓡 f L) (ι f L) where
  bijective n := by
    constructor
    · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
      rw [ι_of, ι_of] at h
      subst h
      rfl
    · intro c
      exact ⟨⟨DirectSum.of (Sec f L) n c, c, rfl⟩, ι_of f L n c _⟩
  map_add n x y := DirectSum.add_apply _ _ _
  map_smul n s x := by
    change ((s • (x : ⨁ n, Sec f L n)) n : Sec f L n) = GradedOAlgebra.baseScalar f s • ι f L n x
    rw [DirectSum.smul_apply]
    rfl
  map_one := by
    change ((1 : ⨁ n, Sec f L n) 0 : Sec f L 0) = unitSection ⊤
    rw [DirectSum.one_def, DirectSum.of_eq_same]
    rfl
  map_mul m n x y := by
    obtain ⟨_, a, rfl⟩ := x
    obtain ⟨_, b, rfl⟩ := y
    change ((DirectSum.of (Sec f L) m a * DirectSum.of (Sec f L) n b) (m + n) : Sec f L (m + n)) =
      (tensorPowAdd L m n).hom.app ⊤ (tensorSections (ι f L m ⟨_, a, rfl⟩) (ι f L n ⟨_, b, rfl⟩))
    rw [DirectSum.of_mul_of, DirectSum.of_eq_same, ι_of, ι_of]
    rfl

end SectionRingConstruction
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing.SectionRingConstruction"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing.SectionRingConstruction"

open scoped DirectSum in

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra S R) (𝓡 : ℕ → Submodule S R) (_ : GradedAlgebra 𝓡)
      (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)), AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι := by
  haveI : Fact (Scheme.Modules.IsInvertible L) := ⟨hL⟩
  exact ⟨⨁ n, SectionRingConstruction.Sec f L n, inferInstance, inferInstance, SectionRingConstruction.𝓡 f L, inferInstance,
    SectionRingConstruction.ι f L, SectionRingConstruction.isSectionRing f L⟩
end S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem AlgebraicGeometry.GradedOAlgebra.exists_isSectionRing
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra S R) (𝓡 : ℕ → Submodule S R) (_ : GradedAlgebra 𝓡)
      (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)), AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_exists_isSectionRing.solution
end
