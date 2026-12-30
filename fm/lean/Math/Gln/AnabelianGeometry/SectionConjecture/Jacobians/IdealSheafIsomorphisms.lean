import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LineBundles.RationalPresentationsProportional
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ModuleInclusionRange

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Picard
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

variable {X : Scheme.{0}} {M : X.Modules}

def ratioSec (ι : M ⟶ 𝟙_ X.Modules) (U : X.Opens) : Γ(M, U) →+ Γ(X, U) := (Scheme.Modules.Hom.app ι U).hom

theorem ratioSec_smul (ι : M ⟶ 𝟙_ X.Modules) (U : X.Opens) (a : Γ(X, U)) (m : Γ(M, U)) :
    ratioSec ι U (a • m) = a * ratioSec ι U m := Scheme.Modules.Hom.app_smul ι a m

theorem ratioSec_res (ι : M ⟶ 𝟙_ X.Modules) {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) :
    ratioSec ι V (M.presheaf.map (homOfLE h).op m) = X.presheaf.map (homOfLE h).op (ratioSec ι U m) :=
  ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf ι).naturality (homOfLE h).op) m

theorem ratioSec_injective (ι : M ⟶ 𝟙_ X.Modules) [Mono ι] (U : X.Opens) : Function.Injective (ratioSec ι U) := by
  have h : Mono ((Scheme.Modules.toPresheaf X).map ι) := inferInstance
  have h' := (NatTrans.mono_iff_mono_app _).mp h (.op U)
  exact (AddCommGrpCat.mono_iff_injective _).mp h'

variable [IsIntegral X]

open Classical in
def ratioFn (ι : M ⟶ 𝟙_ X.Modules) (U : X.Opens) : Γ(M, U) →+ (X.functionField : Type) :=
  if _ : Nonempty U then (algebraMap Γ(X, U) X.functionField).toAddMonoidHom.comp (ratioSec ι U) else 0

theorem ratioFn_apply (ι : M ⟶ 𝟙_ X.Modules) (U : X.Opens) [h : Nonempty U] (m : Γ(M, U)) :
    ratioFn ι U m = algebraMap Γ(X, U) X.functionField (ratioSec ι U m) := by
  rw [ratioFn, dite_eq_left h]
  rfl

theorem ratioFn_res (ι : M ⟶ 𝟙_ X.Modules) (U V : X.Opens) (h : V ≤ U) (hV : Nonempty V) (m : Γ(M, U)) :
    ratioFn ι V (M.presheaf.map (homOfLE h).op m) = ratioFn ι U m := by
  have : Nonempty U := hV.elim fun x => ⟨⟨x.1, h x.2⟩⟩
  rw [ratioFn_apply, ratioFn_apply, ratioSec_res]
  exact X.presheaf.germ_res_apply (homOfLE h) _ _ _

theorem ratioFn_smul (ι : M ⟶ 𝟙_ X.Modules) (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)) :
    ratioFn ι U (a • m) = algebraMap Γ(X, U) X.functionField a * ratioFn ι U m := by
  rw [ratioFn_apply, ratioFn_apply, ratioSec_smul, map_mul]

theorem ratioFn_injective (ι : M ⟶ 𝟙_ X.Modules) [Mono ι] (U : X.Opens) (_ : Nonempty U) : Function.Injective (ratioFn ι U) := by
  intro m m' h
  rw [ratioFn_apply, ratioFn_apply] at h
  exact ratioSec_injective ι U (X.germToFunctionField_injective U h)

theorem exists_ratio (ι ι' : M ⟶ 𝟙_ X.Modules) [Mono ι] [Mono ι'] : ∃ g : X.functionField, g ≠ 0 ∧ ∀ (U : X.Opens) [Nonempty U] (m : Γ(M, U)),
    algebraMap Γ(X, U) X.functionField (ratioSec ι' U m) = g * algebraMap Γ(X, U) X.functionField (ratioSec ι U m) := by
  by_cases h : ∃ (U : X.Opens) (m : Γ(M, U)), m ≠ 0
  · obtain ⟨g, hg, H⟩ := Scheme.Modules.exists_forall_eq_mul_of_presentations M (ratioFn ι) (ratioFn ι') (ratioFn_res ι) (ratioFn_res ι')
      (ratioFn_smul ι) (ratioFn_smul ι') (ratioFn_injective ι) (ratioFn_injective ι') h
    exact ⟨g, hg, fun U _ m => by rw [← ratioFn_apply, ← ratioFn_apply, H]⟩
  · refine ⟨1, one_ne_zero, fun U _ m => ?_⟩
    obtain rfl : m = 0 := by_contra fun hm => h ⟨U, m, hm⟩
    simp only [map_zero, mul_zero]

theorem picRatio : PicRatio := by
  rintro X _ I J ⟨e⟩
  have hm : ∀ I : X.IdealSheafData, Mono I.moduleι := fun I =>
    inferInstanceAs (Mono (kernel.ι I.subschemeι.unitToPushforwardUnit))
  have hr : ∀ (I : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U)), s ∈ I.ideal U ↔ ∃ m, ratioSec I.moduleι U m = s := fun I U s =>
    (Set.ext_iff.mp (I.range_moduleIota_app_and_injective U).1 s).symm
  obtain ⟨g, hg, H⟩ := exists_ratio I.moduleι (e.hom ≫ J.moduleι)
  refine ⟨g, hg, fun U _ => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨m, rfl⟩ := (hr I U i).mp hi
    exact ⟨_, (hr J U _).mpr ⟨Scheme.Modules.Hom.app e.hom U m, rfl⟩, H U m⟩
  · obtain ⟨m, rfl⟩ := (hr J U j).mp hj
    refine ⟨_, (hr I U _).mpr ⟨Scheme.Modules.Hom.app e.inv U m, rfl⟩, Eq.trans ?_ (H U _)⟩
    congr 1
    change _ = ratioSec (e.inv ≫ e.hom ≫ J.moduleι) U m
    rw [e.inv_hom_id_assoc]

end SectionsAndComplements.Jac.Picard
