import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.BaseChangeHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.AdjunctionUnitComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleBaseChange.IndependentOfPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleBaseChange.OpenImmersion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.IsomorphismOnCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.OpenImmersionUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TildePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.TildePushforwardLocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.MumfordProjectiveKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.ProjectiveSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.GlobalSectionsH0
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.AffineSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TildePullbackGlobalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.SectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AlgebraicallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurveFiniteMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.LocallyFreeOfRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.ThetaBundle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurve
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.SubfunctorBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.PullbackBaseChangeIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.AffineOpenPullbackSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFiniteGeneration
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.CohomologyOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.FiniteMapBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.CohomologyFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.RelativeEffective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.FibreCohomologyPullback
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_baseChangeHom_comp_horizontal

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_baseChangeHom_comp_horizontal.AlgebraicGeometry"
namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.app Scheme.Modules Scheme.Modules.pullbackComp Scheme.Modules.baseChangeHom Scheme.Modules.unit_app_comp_pullbackComp_inv"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.pushforward Modules.pullback Hom Modules.Hom.comp_app Hom.app Modules.Hom Modules.Hom.app Hom.comp_app Modules Opens Modules.pullbackComp Modules.baseChangeHom Modules.unit_app_comp_pullbackComp_inv"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pushforward pullback presheaf Hom.comp_app Hom Hom.app pullbackPushforwardAdjunction pullbackComp baseChangeHom unit_app_app_comp_baseChangeHom_app unit_app_comp_pullbackComp_inv"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem map_eqToHom_comp_app₂ {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens}
    (e : U = V) :
    M.presheaf.map (eqToHom e).op ≫ φ.app U = φ.app V ≫ N.presheaf.map (eqToHom e).op := by
  subst e; simp

theorem map_eqToHom_comp_map_eqToHom {Y : Scheme.{u}} (M : Y.Modules) {A₁ A₂ B₁ : Y.Opens}
    (a : A₁ = A₂) (b : B₁ = A₁) :
    M.presheaf.map (eqToHom a).op ≫ M.presheaf.map (eqToHom b).op =
      M.presheaf.map (eqToHom (b.trans a)).op := by
  subst a; subst b; simp

theorem ext_of_unit_app_comp {T T' : Scheme.{u}} (ψ : T' ⟶ T) {M : T.Modules} {N : T'.Modules}
    (f₁ f₂ : (pullback ψ).obj M ⟶ N)
    (h : ∀ U : T.Opens, ((pullbackPushforwardAdjunction ψ).unit.app M).app U ≫ f₁.app (ψ ⁻¹ᵁ U) =
      ((pullbackPushforwardAdjunction ψ).unit.app M).app U ≫ f₂.app (ψ ⁻¹ᵁ U)) : f₁ = f₂ := by
  apply ((pullbackPushforwardAdjunction ψ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  exact h U

theorem inv_app_map_eqToHom_hom_app {Y : Scheme.{u}} {P Q : Y.Modules} (c : P ≅ Q) {W₁ W₃ : Y.Opens}
    (e : W₃ = W₁) :
    c.inv.app W₁ ≫ P.presheaf.map (eqToHom e).op ≫ c.hom.app W₃ = Q.presheaf.map (eqToHom e).op := by
  subst e
  simp [← Scheme.Modules.Hom.comp_app]

set_option maxHeartbeats 1600000 in
theorem _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_baseChangeHom_comp_horizontal.solution
    {X T X' T' X'' T'' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    {ψ' : T'' ⟶ T'} {π'' : X'' ⟶ T''} {g'' : X'' ⟶ X'}
    (h₁ : g' ≫ π = π' ≫ ψ) (h₂ : g'' ≫ π' = π'' ≫ ψ') (h₁₂ : (g'' ≫ g') ≫ π = π'' ≫ (ψ' ≫ ψ))
    (F : X.Modules) :
    Scheme.Modules.baseChangeHom h₁₂ F =
      (Scheme.Modules.pullbackComp ψ' ψ).inv.app ((Scheme.Modules.pushforward π).obj F) ≫
        (Scheme.Modules.pullback ψ').map (Scheme.Modules.baseChangeHom h₁ F) ≫
          Scheme.Modules.baseChangeHom h₂ ((Scheme.Modules.pullback g').obj F) ≫
            (Scheme.Modules.pushforward π'').map ((Scheme.Modules.pullbackComp g'' g').hom.app F) := by
  apply ext_of_unit_app_comp (ψ' ≫ ψ)
  intro U
  have e₁ : (π' ≫ ψ) ⁻¹ᵁ U = (g' ≫ π) ⁻¹ᵁ U := by rw [h₁]
  have e₂ : (π'' ≫ ψ') ⁻¹ᵁ (ψ ⁻¹ᵁ U) = (g'' ≫ π') ⁻¹ᵁ (ψ ⁻¹ᵁ U) := by rw [h₂]
  have e₁g : g'' ⁻¹ᵁ ((π' ≫ ψ) ⁻¹ᵁ U) = g'' ⁻¹ᵁ ((g' ≫ π) ⁻¹ᵁ U) := by rw [h₁]

  rw [unit_app_app_comp_baseChangeHom_app π (ψ' ≫ ψ) π'' (g'' ≫ g') h₁₂ F U]

  have s0 : ((pullbackPushforwardAdjunction (ψ' ≫ ψ)).unit.app ((pushforward π).obj F)).app U ≫ ((pullbackComp ψ' ψ).inv.app ((pushforward π).obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) = ((pullbackPushforwardAdjunction ψ).unit.app ((pushforward π).obj F)).app U ≫ ((pullbackPushforwardAdjunction ψ').unit.app ((pullback ψ).obj ((pushforward π).obj F))).app (ψ ⁻¹ᵁ U) :=
    Scheme.Modules.unit_app_comp_pullbackComp_inv ψ' ψ ((pushforward π).obj F) U
  show _ = (((pullbackPushforwardAdjunction (ψ' ≫ ψ)).unit.app ((pushforward π).obj F)).app U ≫ ((pullbackComp ψ' ψ).inv.app ((pushforward π).obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U)) ≫ ((pullback ψ').map (baseChangeHom h₁ F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) ≫ (baseChangeHom h₂ ((pullback g').obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [s0]

  have s1 : ((pullbackPushforwardAdjunction ψ').unit.app ((pullback ψ).obj ((pushforward π).obj F))).app (ψ ⁻¹ᵁ U) ≫ ((pullback ψ').map (baseChangeHom h₁ F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) = (baseChangeHom h₁ F).app (ψ ⁻¹ᵁ U) ≫ ((pullbackPushforwardAdjunction ψ').unit.app ((pushforward π').obj ((pullback g').obj F))).app (ψ ⁻¹ᵁ U) := by
    have n := congrArg (fun t => Scheme.Modules.Hom.app t (ψ ⁻¹ᵁ U))
      ((pullbackPushforwardAdjunction ψ').unit.naturality (baseChangeHom h₁ F))
    simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app] at n
    exact n.symm
  show _ = ((pullbackPushforwardAdjunction ψ).unit.app ((pushforward π).obj F)).app U ≫ (((pullbackPushforwardAdjunction ψ').unit.app ((pullback ψ).obj ((pushforward π).obj F))).app (ψ ⁻¹ᵁ U) ≫ ((pullback ψ').map (baseChangeHom h₁ F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U)) ≫ (baseChangeHom h₂ ((pullback g').obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [s1]

  have t1 : ((pullbackPushforwardAdjunction ψ).unit.app ((pushforward π).obj F)).app U ≫ (baseChangeHom h₁ F).app (ψ ⁻¹ᵁ U) = ((pullbackPushforwardAdjunction g').unit.app F).app (π ⁻¹ᵁ U) ≫ ((pullback g').obj F).presheaf.map (eqToHom e₁).op :=
    unit_app_app_comp_baseChangeHom_app π ψ π' g' h₁ F U
  show _ = (((pullbackPushforwardAdjunction ψ).unit.app ((pushforward π).obj F)).app U ≫ (baseChangeHom h₁ F).app (ψ ⁻¹ᵁ U)) ≫ ((pullbackPushforwardAdjunction ψ').unit.app ((pushforward π').obj ((pullback g').obj F))).app (ψ ⁻¹ᵁ U) ≫ (baseChangeHom h₂ ((pullback g').obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [t1]

  have t2 : ((pullbackPushforwardAdjunction ψ').unit.app ((pushforward π').obj ((pullback g').obj F))).app (ψ ⁻¹ᵁ U) ≫ (baseChangeHom h₂ ((pullback g').obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U) = ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)).app (π' ⁻¹ᵁ (ψ ⁻¹ᵁ U)) ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₂).op :=
    unit_app_app_comp_baseChangeHom_app π' ψ' π'' g'' h₂ ((pullback g').obj F) (ψ ⁻¹ᵁ U)
  show _ = ((pullbackPushforwardAdjunction g').unit.app F).app (π ⁻¹ᵁ U) ≫ ((pullback g').obj F).presheaf.map (eqToHom e₁).op ≫ (((pullbackPushforwardAdjunction ψ').unit.app ((pushforward π').obj ((pullback g').obj F))).app (ψ ⁻¹ᵁ U) ≫ (baseChangeHom h₂ ((pullback g').obj F)).app ((ψ' ≫ ψ) ⁻¹ᵁ U)) ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [t2]

  have u4 : ((pullback g').obj F).presheaf.map (eqToHom e₁).op ≫ ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)).app (π' ⁻¹ᵁ (ψ ⁻¹ᵁ U)) = ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)).app (g' ⁻¹ᵁ (π ⁻¹ᵁ U)) ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₁g).op :=
    map_eqToHom_comp_app₂ ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)) e₁
  show _ = ((pullbackPushforwardAdjunction g').unit.app F).app (π ⁻¹ᵁ U) ≫ (((pullback g').obj F).presheaf.map (eqToHom e₁).op ≫ ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)).app (π' ⁻¹ᵁ (ψ ⁻¹ᵁ U))) ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₂).op ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [u4]

  have s3 : ((pullbackPushforwardAdjunction (g'' ≫ g')).unit.app F).app (π ⁻¹ᵁ U) ≫ ((pullbackComp g'' g').inv.app F).app ((g'' ≫ g') ⁻¹ᵁ (π ⁻¹ᵁ U)) = ((pullbackPushforwardAdjunction g').unit.app F).app (π ⁻¹ᵁ U) ≫ ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)).app (g' ⁻¹ᵁ (π ⁻¹ᵁ U)) :=
    Scheme.Modules.unit_app_comp_pullbackComp_inv g'' g' F (π ⁻¹ᵁ U)
  show _ = (((pullbackPushforwardAdjunction g').unit.app F).app (π ⁻¹ᵁ U) ≫ ((pullbackPushforwardAdjunction g'').unit.app ((pullback g').obj F)).app (g' ⁻¹ᵁ (π ⁻¹ᵁ U))) ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₁g).op ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₂).op ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [← s3]

  have m : ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₁g).op ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₂).op = ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom (e₂.trans e₁g)).op :=
    map_eqToHom_comp_map_eqToHom ((pullback g'').obj ((pullback g').obj F)) e₁g e₂
  show _ = ((pullbackPushforwardAdjunction (g'' ≫ g')).unit.app F).app (π ⁻¹ᵁ U) ≫ ((pullbackComp g'' g').inv.app F).app ((g'' ≫ g') ⁻¹ᵁ (π ⁻¹ᵁ U)) ≫ (((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₁g).op ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom e₂).op) ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U))
  erw [m]

  have fin : ((pullbackComp g'' g').inv.app F).app ((g'' ≫ g') ⁻¹ᵁ (π ⁻¹ᵁ U)) ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom (e₂.trans e₁g)).op ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U)) = ((pullback (g'' ≫ g')).obj F).presheaf.map (eqToHom (e₂.trans e₁g)).op :=
    inv_app_map_eqToHom_hom_app ((pullbackComp g'' g').app F) (e₂.trans e₁g)
  show _ = ((pullbackPushforwardAdjunction (g'' ≫ g')).unit.app F).app (π ⁻¹ᵁ U) ≫ (((pullbackComp g'' g').inv.app F).app ((g'' ≫ g') ⁻¹ᵁ (π ⁻¹ᵁ U)) ≫ ((pullback g'').obj ((pullback g').obj F)).presheaf.map (eqToHom (e₂.trans e₁g)).op ≫ ((pullbackComp g'' g').hom.app F).app (π'' ⁻¹ᵁ ((ψ' ≫ ψ) ⁻¹ᵁ U)))
  erw [fin]
  rfl

end AlgebraicGeometry.Scheme.Modules
end S_AlgebraicGeometry_Scheme_Modules_baseChangeHom_comp_horizontal
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.baseChangeHom_comp_horizontal
    {X T X' T' X'' T'' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    {ψ' : T'' ⟶ T'} {π'' : X'' ⟶ T''} {g'' : X'' ⟶ X'}
    (h₁ : g' ≫ π = π' ≫ ψ) (h₂ : g'' ≫ π' = π'' ≫ ψ') (h₁₂ : (g'' ≫ g') ≫ π = π'' ≫ (ψ' ≫ ψ))
    (F : X.Modules) :
    Scheme.Modules.baseChangeHom h₁₂ F =
      (Scheme.Modules.pullbackComp ψ' ψ).inv.app ((Scheme.Modules.pushforward π).obj F) ≫
        (Scheme.Modules.pullback ψ').map (Scheme.Modules.baseChangeHom h₁ F) ≫
          Scheme.Modules.baseChangeHom h₂ ((Scheme.Modules.pullback g').obj F) ≫
            (Scheme.Modules.pushforward π'').map ((Scheme.Modules.pullbackComp g'' g').hom.app F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_baseChangeHom_comp_horizontal.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_forall_exists_isPullback

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_forall_exists_isPullback.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.app IsOpenImmersion Scheme.Hom.opensRange_comp_of_isIso Scheme.Modules Scheme.Opens Scheme.Opens.opensRange_ι Scheme.Modules.baseChangeHom"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom Modules.Hom.comp_app Hom.app Modules.Hom Modules.Hom.app Hom.comp_app Hom.opensRange_comp_of_isIso Modules Opens Opens.opensRange_ι restrict Modules.baseChangeHom"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pullback Hom.comp_app Hom Hom.app Hom.isIso_iff_isIso_app pullbackPushforwardAdjunction restrict pullbackComp baseChangeHom baseChangeHom_comp_horizontal isIso_baseChangeHom_iff_of_isPullback isIso_baseChangeHom_of_isOpenImmersion Hom.isIso_of_isIso_app_of_iSup_eq_top bijective_unit_app_of_le_opensRange"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem isIso_baseChangeHom_congr_bottom {X T X' T' : Scheme.{u}} {π : X ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    {b b' : T' ⟶ T} (eb : b = b') (h : g' ≫ π = π' ≫ b) (h' : g' ≫ π = π' ≫ b') (F : X.Modules) :
    IsIso (baseChangeHom h F) ↔ IsIso (baseChangeHom h' F) := by
  subst eb
  exact Iff.rfl

theorem isIso_app_of_isIso_pullback_map {T' S' : Scheme.{u}} (j : S' ⟶ T') [IsOpenImmersion j]
    {M N : T'.Modules} (β : M ⟶ N) (hβ : IsIso ((pullback j).map β)) (V : T'.Opens) (hV : V ≤ j.opensRange) :
    IsIso (β.app V) := by
  have n := congrArg (fun t => Scheme.Modules.Hom.app t V) ((pullbackPushforwardAdjunction j).unit.naturality β)
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj, Scheme.Modules.Hom.comp_app] at n

  have i1 : IsIso (((pullbackPushforwardAdjunction j).unit.app M).app V) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_unit_app_of_le_opensRange j M V hV)
  have i2 : IsIso (((pullbackPushforwardAdjunction j).unit.app N).app V) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_unit_app_of_le_opensRange j N V hV)
  have i3 : IsIso (((pushforward j).map ((pullback j).map β)).app V) := (Hom.isIso_iff_isIso_app.mp hβ) _
  have hc : IsIso ((((pullbackPushforwardAdjunction j).unit.app M).app V) ≫
      ((pushforward j).map ((pullback j).map β)).app V) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ i1 i3
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ i2 hc n

set_option maxHeartbeats 3200000 in
theorem _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_forall_exists_isPullback.solution
    {X T X' T' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    (hcart : IsPullback g' π' π ψ) (F : X.Modules)
    (h : ∀ y : T', ∃ (W : T.Opens) (W' : T'.Opens) (_ : y ∈ W') (S S' Y Y' : Scheme.{u})
      (e : S ≅ W.toScheme) (e' : S' ≅ W'.toScheme) (φ : S' ⟶ S)
      (_ : (e'.hom ≫ W'.ι) ≫ ψ = φ ≫ e.hom ≫ W.ι)
      (ρ : Y ⟶ S) (u : Y ⟶ X) (_ : IsPullback u ρ π (e.hom ≫ W.ι))
      (ρ' : Y' ⟶ S') (v : Y' ⟶ Y) (hv : IsPullback v ρ' ρ φ),
      IsIso (Scheme.Modules.baseChangeHom hv.w ((Scheme.Modules.pullback u).obj F))) :
    IsIso (Scheme.Modules.baseChangeHom hcart.w F) := by
  choose W W' hy S S' Y Y' e e' φ heq ρ u hu ρ' v hv hiso using h

  refine Hom.isIso_of_isIso_app_of_iSup_eq_top _ W' ?_ ?_
  · exact eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hy y⟩
  intro y V hVle

  haveI : IsOpenImmersion ((e' y).hom ≫ (W' y).ι) := inferInstance
  haveI : IsOpenImmersion ((e y).hom ≫ (W y).ι) := inferInstance

  have sqj := IsPullback.of_hasPullback π' ((e' y).hom ≫ (W' y).ι)
  have norms_le_uniformBound : IsPullback (pullback.fst π' ((e' y).hom ≫ (W' y).ι) ≫ g') (pullback.snd π' ((e' y).hom ≫ (W' y).ι))
      π (((e' y).hom ≫ (W' y).ι) ≫ ψ) := sqj.paste_horiz hcart
  have ph1 := baseChangeHom_comp_horizontal hcart.w sqj.w norms_le_uniformBound.w F

  haveI ioi1 : IsIso (baseChangeHom sqj.w ((pullback g').obj F)) :=
    isIso_baseChangeHom_of_isOpenImmersion sqj ((pullback g').obj F)

  have hvu : IsPullback (v y ≫ u y) (ρ' y) π (((e' y).hom ≫ (W' y).ι) ≫ ψ) := by
    rw [heq y]
    exact (hv y).paste_horiz (hu y)
  have h12 : (v y ≫ u y) ≫ π = ρ' y ≫ (φ y ≫ (e y).hom ≫ (W y).ι) := ((hv y).paste_horiz (hu y)).w
  have ph2 := baseChangeHom_comp_horizontal (hu y).w (hv y).w h12 F
  haveI ioi2 : IsIso (baseChangeHom (hu y).w F) := isIso_baseChangeHom_of_isOpenImmersion (hu y) F
  haveI : IsIso (baseChangeHom (hv y).w ((pullback (u y)).obj F)) := hiso y

  have hA : IsIso (baseChangeHom h12 F) := by
    rw [ph2]
    have j1 : IsIso ((pullbackComp (φ y) ((e y).hom ≫ (W y).ι)).inv.app ((pushforward π).obj F)) := inferInstance
    have j2 : IsIso ((pullback (φ y)).map (baseChangeHom (hu y).w F)) := @Functor.map_isIso _ _ _ _ _ _ _ _ ioi2
    have j3 : IsIso (baseChangeHom (hv y).w ((pullback (u y)).obj F)) := hiso y
    have j4 : IsIso ((pushforward (ρ' y)).map ((pullbackComp (v y) (u y)).hom.app F)) := Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ j1 (@IsIso.comp_isIso _ _ _ _ _ _ _ j2 (@IsIso.comp_isIso _ _ _ _ _ _ _ j3 j4))
  have hB : IsIso (baseChangeHom hvu.w F) :=
    (isIso_baseChangeHom_congr_bottom (heq y).symm h12 hvu.w F).mp hA

  have hC : IsIso (baseChangeHom norms_le_uniformBound.w F) := (isIso_baseChangeHom_iff_of_isPullback norms_le_uniformBound hvu F).mpr hB

  have hD : IsIso ((pullback ((e' y).hom ≫ (W' y).ι)).map (baseChangeHom hcart.w F)) := by
    rw [ph1] at hC

    have h1 := IsIso.of_isIso_comp_left ((pullbackComp ((e' y).hom ≫ (W' y).ι) ψ).inv.app ((pushforward π).obj F))
      ((pullback ((e' y).hom ≫ (W' y).ι)).map (baseChangeHom hcart.w F) ≫
        baseChangeHom sqj.w ((pullback g').obj F) ≫
          (pushforward (pullback.snd π' ((e' y).hom ≫ (W' y).ι))).map
            ((pullbackComp (pullback.fst π' ((e' y).hom ≫ (W' y).ι)) g').hom.app F))
    have k2 : IsIso ((pushforward (pullback.snd π' ((e' y).hom ≫ (W' y).ι))).map
        ((pullbackComp (pullback.fst π' ((e' y).hom ≫ (W' y).ι)) g').hom.app F)) := Functor.map_isIso _ _
    have k12 : IsIso (baseChangeHom sqj.w ((pullback g').obj F) ≫
        (pushforward (pullback.snd π' ((e' y).hom ≫ (W' y).ι))).map
          ((pullbackComp (pullback.fst π' ((e' y).hom ≫ (W' y).ι)) g').hom.app F)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ ioi1 k2
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((pullback ((e' y).hom ≫ (W' y).ι)).map (baseChangeHom hcart.w F))
      (baseChangeHom sqj.w ((pullback g').obj F) ≫
        (pushforward (pullback.snd π' ((e' y).hom ≫ (W' y).ι))).map
          ((pullbackComp (pullback.fst π' ((e' y).hom ≫ (W' y).ι)) g').hom.app F)) k12 h1

  have hVr : V ≤ ((e' y).hom ≫ (W' y).ι).opensRange := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
    exact hVle
  exact isIso_app_of_isIso_pullback_map ((e' y).hom ≫ (W' y).ι) (baseChangeHom hcart.w F) hD V hVr

end AlgebraicGeometry.Scheme.Modules
end S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_forall_exists_isPullback
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.isIso_baseChangeHom_of_forall_exists_isPullback
    {X T X' T' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    (hcart : IsPullback g' π' π ψ) (F : X.Modules)
    (h : ∀ y : T', ∃ (W : T.Opens) (W' : T'.Opens) (_ : y ∈ W') (S S' Y Y' : Scheme.{u})
      (e : S ≅ W.toScheme) (e' : S' ≅ W'.toScheme) (φ : S' ⟶ S)
      (_ : (e'.hom ≫ W'.ι) ≫ ψ = φ ≫ e.hom ≫ W.ι)
      (ρ : Y ⟶ S) (u : Y ⟶ X) (_ : IsPullback u ρ π (e.hom ≫ W.ι))
      (ρ' : Y' ⟶ S') (v : Y' ⟶ Y) (hv : IsPullback v ρ' ρ φ),
      IsIso (Scheme.Modules.baseChangeHom hv.w ((Scheme.Modules.pullback u).obj F))) :
    IsIso (Scheme.Modules.baseChangeHom hcart.w F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_forall_exists_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover
attribute [-simp] TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry Opposite TopologicalSpace TensorProduct"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Modules.pushforward Scheme.Modules.pullback tilde.adjunction Scheme.Hom moduleSpecΓFunctor Spec Spec.map isIso_fromTildeΓ_iff Scheme.Modules.mapPresheaf_app Scheme pullbackSpecIso Scheme.Modules.fromTildeΓ Flat modulesSpecToSheaf Scheme.Modules.pullbackPushforwardAdjunction tilde.functor IsAffineOpen Scheme.Modules tilde Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.Modules.baseChangeHom tilde.pullbackSpecIso Scheme.Modules.IsInvertible Scheme.Modules.isIso_baseChangeHom_iff_of_isPullback"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pushforward Modules.pullback Hom Γ Modules.mapPresheaf_app Modules.fromTildeΓ Modules.pullbackPushforwardAdjunction Modules Opens ΓSpecIso Hom.appLE_eq_app TwoAffineOpenCover TwoAffineOpenCover.specMap Modules.baseChangeHom Modules.IsInvertible Modules.isIso_baseChangeHom_iff_of_isPullback"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pullback presheaf Hom mapPresheaf_app fromTildeΓ pullbackPushforwardAdjunction map_smul baseChangeHom unit_app_app_comp_baseChangeHom_app IsInvertible isIso_fromTildeGamma_pushforward_of_locallyTrivial projective_sections_of_locallyTrivial exists_linearEquiv_sections_baseChange_of_locallyTrivial isIso_baseChange_sections_of_isIso_fromTildeGamma isIso_baseChangeHom_iff_of_isPullback"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem isIso_of_isIso_moduleSpecΓFunctor_map {A : Type u} [CommRing A]
    {M N : (Spec (CommRingCat.of A)).Modules}
    (hM : IsIso (Scheme.Modules.fromTildeΓ (R := .of A) M)) (hN : IsIso (Scheme.Modules.fromTildeΓ (R := .of A) N))
    (f : M ⟶ N) (hf : IsIso ((moduleSpecΓFunctor (R := .of A)).map f)) : IsIso f := by

  have hnat : (tilde.functor (.of A)).map ((moduleSpecΓFunctor (R := .of A)).map f) ≫
      Scheme.Modules.fromTildeΓ (R := .of A) N = Scheme.Modules.fromTildeΓ (R := .of A) M ≫ f :=
    (tilde.adjunction (R := .of A)).counit.naturality f
  let e : M ≅ N := (@asIso _ _ _ _ _ hM).symm ≪≫ (tilde.functor (.of A)).mapIso (@asIso _ _ _ _ _ hf) ≪≫
    @asIso _ _ _ _ _ hN
  have he : e.hom = f := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, asIso_inv]
    exact (@IsIso.inv_comp_eq _ _ _ _ _ _ hM _ _).mpr hnat
  rw [← he]
  infer_instance

namespace Hom p2m_export "AlgebraicGeometry.Scheme.Modules.Hom" "mapPresheaf app" end Hom
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.Hom" in

lemma Hom.app_presheaf_map {X : Scheme.{u}} {F G : X.Modules} (η : F ⟶ G) {U V : X.Opens} (i : V ⟶ U) (s : Γ(F, U)) :
    (η.app V).hom (F.presheaf.map i.op s) = G.presheaf.map i.op ((η.app U).hom s) := by
  have h := η.mapPresheaf.naturality i.op
  simp only [Scheme.Modules.mapPresheaf_app] at h
  simpa [CategoryTheory.comp_apply] using ConcreteCategory.congr_hom h s

section resM
variable {X : Scheme.{u}} (M : X.Modules)

noncomputable abbrev resM {W W' : X.Opens} (h : W' ≤ W) : Γ(M, W) → Γ(M, W') :=
  fun s => M.presheaf.map (homOfLE h).op s

variable {M}

lemma presheaf_map_eq_restrictSection {W W' : X.Opens} (i : W' ⟶ W) (s : Γ(M, W)) : M.presheaf.map i.op s = resM M i.le s := by
  rw [Subsingleton.elim i (homOfLE i.le)]

lemma restrictSection_restrictSection₂ {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (s : Γ(M, W)) :
    resM M h' (resM M h s) = resM M (h'.trans h) s := by
  change (M.presheaf.map (homOfLE h).op ≫ M.presheaf.map (homOfLE h').op) s = _
  rw [← Functor.map_comp, ← op_comp]
  rfl

lemma restrictSection_refl {W : X.Opens} (h : W ≤ W) (s : Γ(M, W)) : resM M h s = s := by
  change M.presheaf.map (homOfLE h).op s = s
  rw [Subsingleton.elim (homOfLE h) (𝟙 W), op_id, CategoryTheory.Functor.map_id]
  rfl

lemma presheaf_map_map_eq (M : X.Modules) {U V W : X.Opens} (a : V ⟶ U) (b : W ⟶ V) (c : W ⟶ U)
    (s : Γ(M, U)) : M.presheaf.map b.op (M.presheaf.map a.op s) = M.presheaf.map c.op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (b ≫ a) c]

end resM

private theorem _root_.Module.Flat.prod_of_flat {R : Type u} [CommRing R] (M N : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ f hf
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := N) f hf
  have hsq : ∀ x, TensorProduct.prodRight R R Q M N (f.rTensor (M × N) x) =
      ((f.rTensor M).prodMap (f.rTensor N)) (TensorProduct.prodRight R R P M N x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p mn => simp [LinearMap.rTensor_tmul, LinearMap.prodMap_apply, TensorProduct.prodRight_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  have h := congrArg (TensorProduct.prodRight R R Q M N) hxy
  rw [hsq, hsq] at h
  have hinj : Function.Injective ((f.rTensor M).prodMap (f.rTensor N)) := h1.prodMap h2
  exact (TensorProduct.prodRight R R P M N).injective (hinj h)

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.Module.Flat.prod_of_flat" "Module.Flat.prod_of_flat"

section bridge
variable {A : Type u} [CommRing A] (A' : Type u) [CommRing A'] [Algebra A A']

noncomputable def restrictScalarsSelfEquiv :
    A' ≃ₗ[A'] ((ModuleCat.restrictScalars (CommRingCat.ofHom (algebraMap A A')).hom).obj (ModuleCat.of A' A')) :=
  LinearEquiv.refl A' A'

scoped instance instIsScalarTowerCarrierCarrierOfObjModuleCatRestrictScalarsHomOfHomAlgebraMapOf : IsScalarTower A A'
    ((ModuleCat.restrictScalars (CommRingCat.ofHom (algebraMap A A')).hom).obj (ModuleCat.of A' A')) :=
  ⟨fun a a' x => by
    change (a • a') • x = ((algebraMap A A') a) • (a' • x)
    rw [Algebra.smul_def, mul_smul]⟩

noncomputable def extendScalarsAlgebraMapEquiv (N : ModuleCat.{u} A) :
    (A' ⊗[A] N) ≃ₗ[A'] (ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap A A')).hom).obj N :=
  TensorProduct.AlgebraTensorModule.congr (restrictScalarsSelfEquiv (A := A) A') (LinearEquiv.refl A N)

theorem extendScalarsAlgebraMapEquiv_tmul (N : ModuleCat.{u} A) (a' : A') (n : N) :
    extendScalarsAlgebraMapEquiv (A := A) A' N (a' ⊗ₜ n) =
      ((a' : ((ModuleCat.restrictScalars (CommRingCat.ofHom (algebraMap A A')).hom).obj (ModuleCat.of A' A'))) ⊗ₜ[A] n :
        (ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap A A')).hom).obj N) := by
  rfl

end bridge

section main

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))

noncomputable abbrev globalSectionsModule (F : X.Modules) : ModuleCat A :=
  ((modulesSpecToSheaf (R := .of A)).obj ((Scheme.Modules.pushforward π).obj F)).presheaf.obj (op ⊤)

noncomputable def globalSectionsEquiv (F : X.Modules) :
    letI := moduleSectionsOfHom π F ⊤
    globalSectionsModule π F ≃ₗ[A] Γ(F, ⊤) :=
  letI := moduleSectionsOfHom π F ⊤
  { toFun := fun s => (show Γ(F, ⊤) from s)
    invFun := fun s => (show globalSectionsModule π F from s)
    map_add' := fun _ _ => rfl
    map_smul' := fun a s => by
      show (show Γ(X, ⊤) from ((π.app ⊤).hom ((((Spec (CommRingCat.of A)).presheaf.map
          (homOfLE (le_top (a := ⊤))).op).hom) ((Scheme.ΓSpecIso (.of A)).inv.hom a)))) • (show Γ(F, ⊤) from s) =
        ((π.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) • (show Γ(F, ⊤) from s)
      congr 1
      have h1 : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)) = 𝟙 _ :=
        Subsingleton.elim _ _
      have e1 : (Spec (CommRingCat.of A)).presheaf.map (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of A)).Opens)))).op = 𝟙 _ := by
        rw [h1, op_id, CategoryTheory.Functor.map_id]
      have e2 : π.appLE ⊤ ⊤ le_top = π.app ⊤ := Scheme.Hom.appLE_eq_app _
      rw [e2, e1]
      rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable abbrev ΓMod (N : (Spec (CommRingCat.of A)).Modules) : ModuleCat A :=
  (moduleSpecΓFunctor (R := .of A)).obj N

variable (A' : Type u) [CommRing A'] [Algebra A A']

noncomputable abbrev φA : CommRingCat.of A ⟶ CommRingCat.of A' := CommRingCat.ofHom (algebraMap A A')

lemma specMap_eq : Scheme.TwoAffineOpenCover.specMap A A' = Spec.map (φA (A := A) A') := rfl

theorem exists_linearEquiv_tensor_ΓMod_pullback (N : (Spec (CommRingCat.of A)).Modules)
    (hN : IsIso (Scheme.Modules.fromTildeΓ (R := .of A) N)) :
    ∃ σ : A' ⊗[A] (ΓMod N) ≃ₗ[A']
        ((moduleSpecΓFunctor (R := .of A')).obj ((pullback (Spec.map (φA (A := A) A'))).obj N)),
      ∀ m : ΓMod N, σ ((1 : A') ⊗ₜ[A] m) =
        ((((pullbackPushforwardAdjunction (Spec.map (φA (A := A) A'))).unit.app N).app ⊤).hom m :) := by
  have hiso := isIso_baseChange_sections_of_isIso_fromTildeGamma (φA (A := A) A') N hN
  let τ := @asIso _ _ _ _ _ hiso
  refine ⟨(extendScalarsAlgebraMapEquiv (A := A) A' (ΓMod N)).trans τ.toLinearEquiv, fun m => ?_⟩
  rw [LinearEquiv.trans_apply, extendScalarsAlgebraMapEquiv_tmul]
  refine Eq.trans (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply τ.hom m).symm ?_
  simp only [τ, asIso_hom, Equiv.apply_symm_apply]
  rfl

theorem exists_linearEquiv_ker_baseChange_cechDiff (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    (Function.Surjective ((𝒱.pullback π A').sectionsOf
          (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap A A'))
          ((Scheme.Modules.pullback (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A A'))).obj F)).cechDiff →
      Function.Surjective ((𝒱.sectionsOf π F).cechDiff.baseChange A')) ∧
    ∃ κ : LinearMap.ker ((𝒱.sectionsOf π F).cechDiff.baseChange A') ≃ₗ[A']
        LinearMap.ker ((𝒱.pullback π A').sectionsOf
          (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap A A'))
          ((Scheme.Modules.pullback (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A A'))).obj F)).cechDiff,
      ∀ (x : (𝒱.sectionsOf π F).M0 × (𝒱.sectionsOf π F).M1)
        (hx : (1 : A') ⊗ₜ[A] x ∈ LinearMap.ker ((𝒱.sectionsOf π F).cechDiff.baseChange A')),
        (κ ⟨(1 : A') ⊗ₜ[A] x, hx⟩).1 =
          ((((Scheme.Modules.pullbackPushforwardAdjunction
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A A'))).unit.app F).app 𝒱.U0).hom x.1,
           (((Scheme.Modules.pullbackPushforwardAdjunction
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A A'))).unit.app F).app 𝒱.U1).hom x.2) := by
  classical
  set S := 𝒱.sectionsOf π F with hS
  set fK := Limits.pullback.fst π (specMap A A') with hfK
  set FK : (Limits.pullback π (specMap A A')).Modules := (Scheme.Modules.pullback fK).obj F with hFK
  set SK := (𝒱.pullback π A').sectionsOf (Limits.pullback.snd π (specMap A A')) FK with hSK
  let η := (Scheme.Modules.pullbackPushforwardAdjunction fK).unit.app F
  letI := moduleSectionsOfHom π F 𝒱.U0
  letI := moduleSectionsOfHom π F 𝒱.U1
  letI := moduleSectionsOfHom π F (𝒱.U0 ⊓ 𝒱.U1)
  letI := moduleSectionsOfHom (Limits.pullback.snd π (specMap A A')) FK (fK ⁻¹ᵁ 𝒱.U0)
  letI := moduleSectionsOfHom (Limits.pullback.snd π (specMap A A')) FK (fK ⁻¹ᵁ 𝒱.U1)
  letI := moduleSectionsOfHom (Limits.pullback.snd π (specMap A A')) FK (fK ⁻¹ᵁ (𝒱.U0 ⊓ 𝒱.U1))
  obtain ⟨ε0, hε0⟩ := exists_linearEquiv_sections_baseChange_of_locallyTrivial π F htriv 𝒱.U0
    𝒱.isAffineOpen_U0 A'
  obtain ⟨ε1, hε1⟩ := exists_linearEquiv_sections_baseChange_of_locallyTrivial π F htriv 𝒱.U1
    𝒱.isAffineOpen_U1 A'
  obtain ⟨ε01, hε01⟩ := exists_linearEquiv_sections_baseChange_of_locallyTrivial π F htriv (𝒱.U0 ⊓ 𝒱.U1)
    𝒱.isAffineOpen_inf A'
  let e0 : A' ⊗[A] (S.M0 × S.M1) ≃ₗ[A'] (SK.M0 × SK.M1) :=
    (TensorProduct.prodRight A A' A' S.M0 S.M1).trans (ε0.prodCongr ε1)
  let e1 : A' ⊗[A] S.M01 ≃ₗ[A'] SK.M01 := ε01
  have hr0 : ∀ s : S.M0, SK.r0 (ε0 ((1 : A') ⊗ₜ[A] s)) = ε01 ((1 : A') ⊗ₜ[A] (S.r0 s)) := by
    intro s
    rw [hε0, hε01]
    exact (Hom.app_presheaf_map η (homOfLE inf_le_left) s).symm
  have hr1 : ∀ s : S.M1, SK.r1 (ε1 ((1 : A') ⊗ₜ[A] s)) = ε01 ((1 : A') ⊗ₜ[A] (S.r1 s)) := by
    intro s
    rw [hε1, hε01]
    exact (Hom.app_presheaf_map η (homOfLE inf_le_right) s).symm
  have he0 : ∀ (s0 : S.M0) (s1 : S.M1),
      e0 ((1 : A') ⊗ₜ[A] (s0, s1)) = (ε0 ((1 : A') ⊗ₜ[A] s0), ε1 ((1 : A') ⊗ₜ[A] s1)) := by
    intro s0 s1
    simp only [e0, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul]
    rfl
  have hcomm : SK.cechDiff ∘ₗ e0.toLinearMap = e1.toLinearMap ∘ₗ S.cechDiff.baseChange A' := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul k x => ?_
    obtain ⟨s0, s1⟩ := x
    have hk : ∀ {N : Type u} [AddCommGroup N] [Module A N] (y : N),
        (k ⊗ₜ[A] y : A' ⊗[A] N) = k • ((1 : A') ⊗ₜ[A] y) := fun y => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [hk, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
    congr 1
    have he1 : ∀ y, e1 y = ε01 y := fun _ => rfl
    rw [he0, he1, LinearMap.baseChange_tmul, TwoChartCech.Sections.cechDiff_apply,
      TwoChartCech.Sections.cechDiff_apply]
    dsimp only
    rw [TensorProduct.tmul_sub, hr0, hr1]
    exact (map_sub ε01 _ _).symm

  have hmem : ∀ y, y ∈ LinearMap.ker (S.cechDiff.baseChange A') ↔ e0 y ∈ LinearMap.ker SK.cechDiff := by
    intro y
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have h1 : SK.cechDiff (e0 y) = e1 (S.cechDiff.baseChange A' y) :=
      congrArg (fun φ : _ →ₗ[A'] _ => φ y) hcomm
    rw [h1]
    exact ⟨fun h => by rw [h, map_zero], fun h => e1.injective (by rw [h, map_zero])⟩
  let κ₀ : LinearMap.ker (S.cechDiff.baseChange A') →ₗ[A'] LinearMap.ker SK.cechDiff :=
    (e0.toLinearMap ∘ₗ (LinearMap.ker (S.cechDiff.baseChange A')).subtype).codRestrict _
      (fun y => (hmem y.1).mp y.2)
  have hκ₀ : Function.Bijective κ₀ := by
    refine ⟨fun y z h => Subtype.ext (e0.injective (congrArg Subtype.val h)), fun z => ?_⟩
    refine ⟨⟨e0.symm z.1, (hmem _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact z.2)⟩, ?_⟩
    exact Subtype.ext (e0.apply_symm_apply z.1)
  refine ⟨fun hs => ?_, LinearEquiv.ofBijective κ₀ hκ₀, fun x hx => ?_⟩
  · have hd : ∀ y, S.cechDiff.baseChange A' y = e1.symm (SK.cechDiff (e0 y)) := fun y => by
      have h1 : SK.cechDiff (e0 y) = e1 (S.cechDiff.baseChange A' y) :=
        congrArg (fun φ : _ →ₗ[A'] _ => φ y) hcomm
      rw [h1, LinearEquiv.symm_apply_apply]
    intro z
    obtain ⟨w, hw⟩ := hs (e1 z)
    exact ⟨e0.symm w, by rw [hd, LinearEquiv.apply_symm_apply, hw, LinearEquiv.symm_apply_apply]⟩
  obtain ⟨s0, s1⟩ := x
  rw [LinearEquiv.ofBijective_apply]
  change e0 ((1 : A') ⊗ₜ[A] (s0, s1)) = _
  rw [he0, hε0, hε1]
  rfl

set_option maxHeartbeats 3200000 in

theorem isIso_fromTildeΓ_pullback_pushforward (F : X.Modules)
    (hF : IsIso (Scheme.Modules.fromTildeΓ (R := .of A) ((pushforward π).obj F))) :
    IsIso (Scheme.Modules.fromTildeΓ (R := .of A')
      ((pullback (Spec.map (φA (A := A) A'))).obj ((pushforward π).obj F))) := by
  rw [isIso_fromTildeΓ_iff]
  let H : ModuleCat A := ΓMod ((pushforward π).obj F)
  let e1 : tilde H ≅ (pushforward π).obj F := @asIso _ _ _ _ _ hF
  let e2 : (pullback (Spec.map (φA (A := A) A'))).obj (tilde H) ≅
      tilde ((ModuleCat.extendScalars (φA (A := A) A').hom).obj H) := tilde.pullbackSpecIso (φA (A := A) A') H
  refine ⟨(ModuleCat.extendScalars (φA (A := A) A').hom).obj H, ⟨?_⟩⟩
  exact e2.symm ≪≫ (pullback (Spec.map (φA (A := A) A'))).mapIso e1

set_option maxHeartbeats 6400000 in

theorem isIso_baseChangeHom_of_twoAffineOpenCover_aux
    [IsNoetherianRing A] [Flat π] (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H1) :
    IsIso (Scheme.Modules.baseChangeHom
      (Limits.pullback.condition (f := π) (g := Scheme.TwoAffineOpenCover.specMap A A')) F) := by
  set ψ := Scheme.TwoAffineOpenCover.specMap A A' with hψ
  set fA := Limits.pullback.fst π ψ
  set sA := Limits.pullback.snd π ψ
  set FA := (Scheme.Modules.pullback fA).obj F

  have hsrc : IsIso (Scheme.Modules.fromTildeΓ (R := .of A') ((pullback ψ).obj ((pushforward π).obj F))) :=
    isIso_fromTildeΓ_pullback_pushforward π A' F
      (isIso_fromTildeGamma_pushforward_of_locallyTrivial π 𝒱 F htriv)

  have htrivA : ∀ x : (Limits.pullback π ψ : Scheme.{u}), ∃ (V : (Limits.pullback π ψ).Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj FA ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) :=
    ((⟨htriv⟩ : Scheme.Modules.IsInvertible F).pullback fA).exists_trivialization
  have htgt : IsIso (Scheme.Modules.fromTildeΓ (R := .of A') ((pushforward sA).obj FA)) :=
    isIso_fromTildeGamma_pushforward_of_locallyTrivial sA (𝒱.pullback π A') FA htrivA

  have key : IsIso ((moduleSpecΓFunctor (R := .of A')).map
      (Scheme.Modules.baseChangeHom (Limits.pullback.condition (f := π) (g := ψ)) F)) := by
    classical
    set β := Scheme.Modules.baseChangeHom (Limits.pullback.condition (f := π) (g := ψ)) F with hβ
    set S := 𝒱.sectionsOf π F with hS
    set SA := (𝒱.pullback π A').sectionsOf sA FA with hSA

    have flat_sections : ∀ (U : X.Opens), IsAffineOpen U →
        letI := moduleSectionsOfHom π F U; Module.Flat A Γ(F, U) := by
      intro U hU
      letI := algebraOfHom π U
      letI := moduleSectionsOfHom π F U
      haveI : IsScalarTower A Γ(X, U) Γ(F, U) := isScalarTower_sections π F U
      haveI : Module.Flat A Γ(X, U) := flat_sections_of_flat π U hU
      haveI : Module.Projective Γ(X, U) Γ(F, U) := projective_sections_of_locallyTrivial F htriv ⟨U, hU⟩
      exact Module.Flat.trans A Γ(X, U) Γ(F, U)
    haveI : Module.Flat A S.M0 := flat_sections 𝒱.U0 𝒱.isAffineOpen_U0
    haveI : Module.Flat A S.M1 := flat_sections 𝒱.U1 𝒱.isAffineOpen_U1
    haveI : Module.Flat A S.M01 := flat_sections (𝒱.U0 ⊓ 𝒱.U1) 𝒱.isAffineOpen_inf
    haveI : Module.Flat A (S.M0 × S.M1) := Module.Flat.prod_of_flat S.M0 S.M1
    haveI : Module.Finite A (LinearMap.ker S.cechDiff) := hfin.1
    haveI : Module.Finite A (S.M01 ⧸ LinearMap.range S.cechDiff) := hfin.2

    have hsq : ∀ (K : Type u) [Field K] [Algebra A K], Function.Surjective (S.cechDiff.baseChange K) := by
      intro K _ _
      refine (exists_linearEquiv_ker_baseChange_cechDiff π K 𝒱 F htriv).1 ?_
      rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
      exact exists_place_above₆ K
    obtain ⟨-, hbc, -⟩ := TwoChartCech.Mumford.projective_ker_of_fibre_surjective S.cechDiff hsq
    have hb : Function.Bijective (TwoChartCech.kerBaseChangeHom S.cechDiff A') := hbc A'

    obtain ⟨-, κ, hκ⟩ := exists_linearEquiv_ker_baseChange_cechDiff π A' 𝒱 F htriv
    obtain ⟨σ, hσ⟩ := exists_linearEquiv_tensor_ΓMod_pullback A' ((pushforward π).obj F)
      (isIso_fromTildeGamma_pushforward_of_locallyTrivial π 𝒱 F htriv)
    letI := moduleSectionsOfHom π F ⊤
    letI := moduleSectionsOfHom sA FA ⊤
    obtain ⟨eX, heX⟩ := exists_linearEquiv_sectionsOf_H0 𝒱 π F
    obtain ⟨eP, heP⟩ := exists_linearEquiv_sectionsOf_H0 (𝒱.pullback π A') sA FA
    let gX := globalSectionsEquiv π F
    let gP := globalSectionsEquiv sA FA

    let Γβ : ΓMod ((pullback ψ).obj ((pushforward π).obj F)) →ₗ[A'] ΓMod ((pushforward sA).obj FA) :=
      ((moduleSpecΓFunctor (R := .of A')).map β).hom

    let L₁ : A' ⊗[A] (ΓMod ((pushforward π).obj F)) →ₗ[A'] LinearMap.ker SA.cechDiff :=
      eP.toLinearMap ∘ₗ gP.toLinearMap ∘ₗ Γβ ∘ₗ σ.toLinearMap
    let L₂ : A' ⊗[A] (ΓMod ((pushforward π).obj F)) →ₗ[A'] LinearMap.ker SA.cechDiff :=
      κ.toLinearMap ∘ₗ TwoChartCech.kerBaseChangeHom S.cechDiff A' ∘ₗ
        (LinearEquiv.baseChange A A' _ _ (gX.trans eX)).toLinearMap
    have hL : L₁ = L₂ := by
      refine LinearMap.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
      | tmul a' m => ?_
      have hk : (a' ⊗ₜ[A] m : A' ⊗[A] (ΓMod ((pushforward π).obj F))) = a' • ((1 : A') ⊗ₜ[A] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hk, _root_.map_smul, _root_.map_smul]
      congr 1
      apply Subtype.ext

      have hR : (L₂ ((1 : A') ⊗ₜ[A] m)).1 =
          ((((pullbackPushforwardAdjunction fA).unit.app F).app 𝒱.U0).hom
              (F.presheaf.map (homOfLE (le_top (a := 𝒱.U0))).op m),
           (((pullbackPushforwardAdjunction fA).unit.app F).app 𝒱.U1).hom
              (F.presheaf.map (homOfLE (le_top (a := 𝒱.U1))).op m)) := by
        have hx := heX (gX m)
        have hmem : (1 : A') ⊗ₜ[A] ((eX (gX m) : S.M0 × S.M1)) ∈ LinearMap.ker (S.cechDiff.baseChange A') := by
          rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, (LinearMap.mem_ker).mp (eX (gX m)).2,
            TensorProduct.tmul_zero]
        have hkbc : TwoChartCech.kerBaseChangeHom S.cechDiff A' ((1 : A') ⊗ₜ[A] (eX (gX m))) =
            ⟨(1 : A') ⊗ₜ[A] ((eX (gX m) : S.M0 × S.M1)), hmem⟩ := by
          apply Subtype.ext
          rw [TwoChartCech.kerBaseChangeHom_apply_coe, LinearMap.baseChange_tmul]
          rfl
        simp only [L₂, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        erw [LinearEquiv.baseChange_tmul]
        rw [LinearEquiv.trans_apply, hkbc, hκ _ hmem]
        rw [hx]
        rfl
      have hLft : (L₁ ((1 : A') ⊗ₜ[A] m)).1 =
          ((((pullbackPushforwardAdjunction fA).unit.app F).app 𝒱.U0).hom
              (F.presheaf.map (homOfLE (le_top (a := 𝒱.U0))).op m),
           (((pullbackPushforwardAdjunction fA).unit.app F).app 𝒱.U1).hom
              (F.presheaf.map (homOfLE (le_top (a := 𝒱.U1))).op m)) := by
        simp only [L₁, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        rw [hσ m]

        have h4 := unit_app_app_comp_baseChangeHom_app π ψ sA fA
          (Limits.pullback.condition (f := π) (g := ψ)) F ⊤
        have h4m := ConcreteCategory.congr_hom h4 m
        simp only [CategoryTheory.comp_apply] at h4m

        rw [heP]
        change (resM FA (le_top (a := fA ⁻¹ᵁ 𝒱.U0)) (Γβ _), resM FA (le_top (a := fA ⁻¹ᵁ 𝒱.U1)) (Γβ _)) = _
        have hΓβ : ∀ z, Γβ z = ((β.app ⊤).hom z :) := fun _ => rfl
        rw [hΓβ]
        erw [h4m]
        dsimp only [resM]
        erw [Hom.app_presheaf_map ((pullbackPushforwardAdjunction fA).unit.app F) (homOfLE (le_top (a := 𝒱.U0))) m,
          Hom.app_presheaf_map ((pullbackPushforwardAdjunction fA).unit.app F) (homOfLE (le_top (a := 𝒱.U1))) m]
        exact Prod.ext (presheaf_map_map_eq _ _ _ _ _) (presheaf_map_map_eq _ _ _ _ _)
      exact hLft.trans hR.symm

    have h2 : Function.Bijective L₂ :=
      κ.bijective.comp (hb.comp (LinearEquiv.baseChange A A' _ _ (gX.trans eX)).bijective)
    have hΓβ' : (Γβ : _ → _) = gP.symm ∘ eP.symm ∘ L₂ ∘ σ.symm := by
      funext x
      rw [← hL]
      simp only [L₁, Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      rfl
    have hbij : Function.Bijective Γβ := by
      rw [hΓβ']
      exact gP.symm.bijective.comp (eP.symm.bijective.comp (h2.comp σ.symm.bijective))
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact isIso_of_isIso_moduleSpecΓFunctor_map hsrc htgt _ key

end main

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry"

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [Flat π]
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H1)
    (A' : Type u) [CommRing A'] [Algebra A A'] {X' : Scheme.{u}} (π' : X' ⟶ Spec (.of A')) (g' : X' ⟶ X)
    (hcart : IsPullback g' π' π (Scheme.TwoAffineOpenCover.specMap A A')) :
    IsIso (Scheme.Modules.baseChangeHom hcart.w F) :=
  (Scheme.Modules.isIso_baseChangeHom_iff_of_isPullback hcart
    (IsPullback.of_hasPullback π (Scheme.TwoAffineOpenCover.specMap A A')) F).mpr
    (isIso_baseChangeHom_of_twoAffineOpenCover_aux π A' 𝒱 F htriv hfin exists_place_above₆)

end S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

theorem AlgebraicGeometry.Scheme.Modules.isIso_baseChangeHom_of_twoAffineOpenCover
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [Flat π]
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H1)
    (A' : Type u) [CommRing A'] [Algebra A A'] {X' : Scheme.{u}} (π' : X' ⟶ Spec (.of A')) (g' : X' ⟶ X)
    (hcart : IsPullback g' π' π (Scheme.TwoAffineOpenCover.specMap A A')) :
    IsIso (Scheme.Modules.baseChangeHom hcart.w F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_twoAffineOpenCover.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_isIso_baseChangeHom_pushforward_of_forall_fibre
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicGeometry.SmoothProperCurve"

namespace PushforwardBaseChange

variable {R : Type u} [CommRing R]

theorem isPullback_baseChangeSnd {C T T' : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t) :
    IsPullback (baseChangeSnd c ψ) (pullback.snd c t') (pullback.snd c t) ψ.1 := by
  refine IsPullback.of_right (h₁₂ := pullback.fst c t) (v₁₃ := c) (h₂₂ := t) ?_
    (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ)) (IsPullback.of_hasPullback c t)
  rw [RelPicard.BaseChange.baseChangeSnd_fst' (cc := c) (ψ := ψ), ψ.2]
  exact IsPullback.of_hasPullback c t'

theorem fromSpec_comp_eq_specMap {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (W : T.Opens)
    (hW : IsAffineOpen W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom t W
    hW.fromSpec ≫ t = Scheme.TwoAffineOpenCover.specMap R Γ(T, W) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom t W
  have h := IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hW (le_top (a := W))
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  change _ = Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appLE ⊤ W le_top).hom)
  rw [CommRingCat.ofHom_hom]
  exact h.symm

end PushforwardBaseChange

open PushforwardBaseChange in
set_option maxHeartbeats 3200000 in
theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)} [LocallyOfFiniteType t]
    (ψ : SchemeHomOver t' t) (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    IsIso (Scheme.Modules.baseChangeHom
      (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ)) F) := by
  have hcart := isPullback_baseChangeSnd c ψ
  refine Scheme.Modules.isIso_baseChangeHom_of_forall_exists_isPullback hcart F ?_
  intro y

  obtain ⟨W, hW, hyW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show ψ.1.base y ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨W', hW', hyW', hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.isBasis_affineOpens
    (show y ∈ ψ.1 ⁻¹ᵁ W from hyW)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom t W
  letI := Scheme.TwoAffineOpenCover.algebraOfHom t' W'
  letI algW : Algebra Γ(T, W) Γ(T', W') := (ψ.1.appLE W W' hle).hom.toAlgebra
  haveI : Algebra.FiniteType R Γ(T, W) := Scheme.TwoAffineOpenCover.finiteType_algebraOfHom t W hW
  haveI : IsNoetherianRing Γ(T, W) := Algebra.FiniteType.isNoetherianRing R Γ(T, W)

  obtain ⟨u, hu, -⟩ := Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom c t W hW

  have hφ' : hW'.fromSpec ≫ ψ.1 = Scheme.TwoAffineOpenCover.specMap Γ(T, W) Γ(T', W') ≫ hW.fromSpec := by
    change _ = Spec.map (CommRingCat.ofHom (ψ.1.appLE W W' hle).hom) ≫ hW.fromSpec
    rw [CommRingCat.ofHom_hom]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec ψ.1 hW hW' hle).symm
  have hφ : (hW'.isoSpec.symm.hom ≫ Scheme.Opens.ι W') ≫ ψ.1 =
      Scheme.TwoAffineOpenCover.specMap Γ(T, W) Γ(T', W') ≫ hW.isoSpec.symm.hom ≫ Scheme.Opens.ι W := by
    rw [Iso.symm_hom, Iso.symm_hom, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι]
    exact hφ'
  have hφR : Scheme.TwoAffineOpenCover.specMap Γ(T, W) Γ(T', W') ≫ Scheme.TwoAffineOpenCover.specMap R Γ(T, W) =
      Scheme.TwoAffineOpenCover.specMap R Γ(T', W') := by
    rw [← fromSpec_comp_eq_specMap t W hW, ← fromSpec_comp_eq_specMap t' W' hW', ← Category.assoc, ← hφ',
      Category.assoc, ψ.2]
  let ψW : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R Γ(T', W'))
      (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)) :=
    ⟨Scheme.TwoAffineOpenCover.specMap Γ(T, W) Γ(T', W'), hφR⟩
  have hv : IsPullback (baseChangeSnd c ψW) (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T', W')))
      (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)))
      (Scheme.TwoAffineOpenCover.specMap Γ(T, W) Γ(T', W')) :=
    isPullback_baseChangeSnd c ψW
  refine ⟨W, W', hyW', Spec (CommRingCat.of Γ(T, W)), Spec (CommRingCat.of Γ(T', W')),
    pullback c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)),
    pullback c (Scheme.TwoAffineOpenCover.specMap R Γ(T', W')), hW.isoSpec.symm, hW'.isoSpec.symm,
    Scheme.TwoAffineOpenCover.specMap Γ(T, W) Γ(T', W'), hφ,
    pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)), u, hu,
    pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T', W')), baseChangeSnd c ψW, hv, ?_⟩

  haveI : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  haveI : Flat (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W))) := inferInstance
  obtain ⟨𝔉, -⟩ := h𝔉 0
  obtain ⟨𝔉A, -, -, -, -⟩ := 𝔉.exists_baseChange Γ(T, W)
  have hFu : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback u).obj F) := hF.pullback u
  have hfin := 𝔉A.finite_H0_H1_sectionsOf ((Scheme.Modules.pullback u).obj F) hFu.exists_trivialization
  refine Scheme.Modules.isIso_baseChangeHom_of_twoAffineOpenCover
    (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W))) 𝔉A.twoAffineOpenCover
    ((Scheme.Modules.pullback u).obj F) hFu.exists_trivialization hfin ?_ Γ(T', W')
    (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T', W'))) (baseChangeSnd c ψW) hv

  intro K _ _
  obtain ⟨θ, hθ, -, hmod⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback (pullback.snd c t)
    (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W))) u hW.fromSpec hu
    (Scheme.TwoAffineOpenCover.specMap Γ(T, W) K)
  obtain ⟨𝒱, -, -, -, ⟨e1⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (Scheme.TwoAffineOpenCover.specMap Γ(T, W) K ≫ hW.fromSpec))
    (fibreAt c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)) (Scheme.TwoAffineOpenCover.specMap Γ(T, W) K)) θ hθ
    (𝔉A.twoAffineOpenCover.pullback (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W))) K)
    (fibreModule c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)) (Scheme.TwoAffineOpenCover.specMap Γ(T, W) K)
      ((Scheme.Modules.pullback u).obj F))
    (fibreModule c t (Scheme.TwoAffineOpenCover.specMap Γ(T, W) K ≫ hW.fromSpec) F) (hmod F).some
  obtain ⟨h1, -⟩ := exists_place_above₆ K (Scheme.TwoAffineOpenCover.specMap Γ(T, W) K ≫ hW.fromSpec) 𝒱
  exact e1.symm.toEquiv.subsingleton
end S_AlgebraicGeometry_RelPicard_isIso_baseChangeHom_pushforward_of_forall_fibre
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra MonoidalCategory
  AlgebraicGeometry.SmoothProperCurve

theorem AlgebraicGeometry.RelPicard.isIso_baseChangeHom_pushforward_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)} [LocallyOfFiniteType t]
    (ψ : SchemeHomOver t' t) (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    IsIso (Scheme.Modules.baseChangeHom
      (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ)) F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_isIso_baseChangeHom_pushforward_of_forall_fibre.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_pullback_map_counit_app_ne_zero_of_forall_fibre
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_pullback_map_counit_app_ne_zero_of_forall_fibre.AlgebraicGeometry AlgebraicGeometry.RelPicard FermatProofs.S_AlgebraicGeometry_RelPicard_pullback_map_counit_app_ne_zero_of_forall_fibre.AlgebraicGeometry.RelPicard NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicGeometry.SmoothProperCurve"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_preimage Scheme.Modules.Hom.zero_app SmoothOfRelativeDimension Scheme.Modules.pushforward IsProper Scheme.Modules.pullback Scheme.Modules.Hom LocallyOfFiniteType Spec Spec.map Scheme Scheme.Modules.Hom.app Spec.preimage Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Modules.IsInvertible SmoothProperCurve.FiniteMapData mapOnProdOver isPullback_mapOnProdOver RelPicard.BaseChange.baseChangeSnd_snd' Scheme.Modules.pullbackTwoSquare Scheme.Modules.baseChangeHom Scheme.Modules.baseChangeHom_counit RelPicard.isIso_baseChangeHom_pushforward_of_forall_fibre RelPicard.exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "baseChangeSnd fibreAt fibreModule BaseChange.baseChangeSnd_snd' isIso_baseChangeHom_pushforward_of_forall_fibre exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback"
namespace CounitNonvanishing
p2m_open "AlgebraicGeometry.RelPicard AlgebraicGeometry"

variable {Y S : Scheme.{u}} (π : Y ⟶ S)

theorem app_top_eq_zero_of_counit_eq_zero (N : Y.Modules)
    (h : (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app N = 0) (m : Γ(N, ⊤)) : m = 0 := by
  have tri := (Scheme.Modules.pullbackPushforwardAdjunction π).right_triangle_components N

  have e1 := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ (show Γ((Scheme.Modules.pushforward π).obj N, ⊤) from m)) tri

  change (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app N) (π ⁻¹ᵁ ⊤))
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _) ⊤)
        (show Γ((Scheme.Modules.pushforward π).obj N, ⊤) from m))
    = (show Γ((Scheme.Modules.pushforward π).obj N, ⊤) from m) at e1
  have e3 := congrArg (fun φ => Scheme.Modules.Hom.app φ (π ⁻¹ᵁ ⊤)
    ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _) ⊤)
      (show Γ((Scheme.Modules.pushforward π).obj N, ⊤) from m))) h

  simp only [Scheme.Modules.Hom.zero_app] at e3
  have e4 : (show Γ((Scheme.Modules.pushforward π).obj N, ⊤) from m) = 0 :=
    e1.symm.trans (e3.trans (by
      first
        | rfl
        | (rw [Scheme.Modules.Hom.zero_app]; rfl)
        | simp [Scheme.Modules.Hom.zero_app]
        | exact map_zero _))
  exact e4

end AlgebraicGeometry.RelPicard.CounitNonvanishing

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_preimage Scheme.Modules.Hom.zero_app SmoothOfRelativeDimension Scheme.Modules.pushforward IsProper Scheme.Modules.pullback Scheme.Modules.Hom LocallyOfFiniteType Spec Spec.map Scheme Scheme.Modules.Hom.app Spec.preimage Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Modules.IsInvertible SmoothProperCurve.FiniteMapData mapOnProdOver isPullback_mapOnProdOver RelPicard.BaseChange.baseChangeSnd_snd' Scheme.Modules.pullbackTwoSquare Scheme.Modules.baseChangeHom Scheme.Modules.baseChangeHom_counit RelPicard.isIso_baseChangeHom_pushforward_of_forall_fibre RelPicard.exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "baseChangeSnd fibreAt fibreModule BaseChange.baseChangeSnd_snd' isIso_baseChangeHom_pushforward_of_forall_fibre exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback"
namespace CounitNonvanishing
p2m_open "AlgebraicGeometry.RelPicard AlgebraicGeometry"

theorem main
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ T) :
    (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) ≠ 0 := by
  intro h0

  haveI hbc := RelPicard.isIso_baseChangeHom_pushforward_of_forall_fibre R c ε h𝔉
    (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t) M hM 1 exists_place_above₆

  have key := Scheme.Modules.baseChangeHom_counit (π := pullback.snd c t) (ψ := x) (π' := pullback.snd c (x ≫ t))
    (g' := baseChangeSnd c (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t))
    (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t))) M
  have h0' : (Scheme.Modules.pullback (baseChangeSnd c (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t))).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) = 0 := h0
  have key2 : (Scheme.Modules.pullback (pullback.snd c (x ≫ t))).map
        (Scheme.Modules.baseChangeHom
          (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t))) M) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c (x ≫ t))).counit.app
        ((Scheme.Modules.pullback (baseChangeSnd c (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t))).obj M) = 0 := by
    refine key.trans ?_
    refine (congrArg (fun φ => (Scheme.Modules.pullbackTwoSquare
      (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t)))).natTrans.app
        ((Scheme.Modules.pushforward (pullback.snd c t)).obj M) ≫ φ) h0').trans ?_
    exact Limits.comp_zero
  have hcounit : (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c (x ≫ t))).counit.app
      ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M) = 0 := by
    have := (cancel_epi ((Scheme.Modules.pullback (pullback.snd c (x ≫ t))).map
      (Scheme.Modules.baseChangeHom
        (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := (⟨x, rfl⟩ : SchemeHomOver (x ≫ t) t))) M))).mp
      (key2.trans (Limits.comp_zero).symm)
    exact this

  have hsec : ∀ m : Γ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M, ⊤), m = 0 :=
    app_top_eq_zero_of_counit_eq_zero (pullback.snd c (x ≫ t)) _ hcounit

  letI : Algebra R k := (Spec.preimage (x ≫ t)).hom.toAlgebra
  have hx : Spec.map (CommRingCat.ofHom (algebraMap R k)) = x ≫ t := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage (x ≫ t)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨𝔉, -⟩ := h𝔉 0
  obtain ⟨𝔉k, -, -, -, -⟩ := 𝔉.exists_baseChange k
  let 𝒱 : (pullback c (x ≫ t)).TwoAffineOpenCover := hx ▸ 𝔉k.twoAffineOpenCover

  obtain ⟨𝒲, ⟨e0⟩, -⟩ := RelPicard.exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback c t M x
    (pullback.snd c (x ≫ t)) (mapOnProdOver c x rfl) (isPullback_mapOnProdOver c x rfl)
    ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M) (Iso.refl _) 𝒱
  obtain ⟨-, h1⟩ := exists_place_above₆ k x 𝒲
  have hrank : Module.finrank k (𝒱.sectionsOf (pullback.snd c (x ≫ t))
      ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M)).H0 = 1 := e0.finrank_eq.trans h1

  obtain ⟨eΓ, -⟩ := 𝒱.exists_linearEquiv_sectionsOf_H0 (pullback.snd c (x ≫ t))
    ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M)
  haveI : Nontrivial (𝒱.sectionsOf (pullback.snd c (x ≫ t))
      ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M)).H0 := Module.nontrivial_of_finrank_eq_succ hrank
  obtain ⟨a, b, hab⟩ := exists_pair_ne (𝒱.sectionsOf (pullback.snd c (x ≫ t))
      ((Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj M)).H0
  apply hab
  rw [← eΓ.apply_symm_apply a, ← eΓ.apply_symm_apply b, hsec (eΓ.symm a), hsec (eΓ.symm b)]

end AlgebraicGeometry.RelPicard.CounitNonvanishing

end

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ T) :
    (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) ≠ 0 :=
  AlgebraicGeometry.RelPicard.CounitNonvanishing.main R c ε h𝔉 t M hM exists_place_above₆ x
end S_AlgebraicGeometry_RelPicard_pullback_map_counit_app_ne_zero_of_forall_fibre
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry open AlgebraicGeometry.RelPicard hiding isIso_baseChangeHom_pushforward_of_forall_fibre open NeronModelInfra MonoidalCategory AlgebraicGeometry.SmoothProperCurve

theorem AlgebraicGeometry.RelPicard.pullback_map_counit_app_ne_zero_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ T) :
    (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_pullback_map_counit_app_ne_zero_of_forall_fibre.solution
end
