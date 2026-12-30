import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.AffineLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.FinitelyGeneratedSubalgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.SpecLimitFinitelyGenerated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.OverTotalPresheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.LocalRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SubalgebraTensorStage
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.StageHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.StageStructureSheafBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.StageSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.InvertibleSectionsProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.InvertibleIsoOfSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.SubfunctorRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AlgebraicallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Subpresheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurveFiniteMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.ChartSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.SubfunctorGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.ThetaBundle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.RelativeEffective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.SumOfPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.IdealSheafModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CurveModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PicardZeroLimitSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.CartierOpenChartFromDivisors
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.FibreEulerCharacteristicOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.ChartVanishingH1
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.GeometricFibreRiemannRochGenus
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.SumOfSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PicardZeroZariskiSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PicardZeroProperConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PicardZeroSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PicardZeroFiniteType
section
namespace FermatProofs.HomFunctorFinitePresentation

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    (R : Type u) [CommRing R] {X : Scheme.{u}} (ξ : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation ξ] : AffineLimit.HomIsLocallyOfFinitePresentation ξ := by
  refine ⟨fun A _ _ φ hφ ↦ ?_, fun A _ _ A₀ hA₀ φ₀ φ₀' h₀ h₀' hφ ↦ ?_⟩
  · obtain ⟨⟨A₀, hA₀⟩, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (FGSubalgebra.specDiagram R A) (FGSubalgebra.specOver R A) ξ (FGSubalgebra.specCone R A)
      (FGSubalgebra.nonempty_isLimit_specCone R A).some φ
      (by rw [FGSubalgebra.specCone_π_comp_specOver]; exact congrArg _ hφ.symm)
    exact ⟨A₀, hA₀, g, hg', hg⟩
  · obtain ⟨⟨A₁, hA₁⟩, ⟨⟨⟨h⟩⟩⟩, H⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
      (FGSubalgebra.specDiagram R A) (FGSubalgebra.specOver R A) ξ (FGSubalgebra.specCone R A)
      (FGSubalgebra.nonempty_isLimit_specCone R A).some (i := Opposite.op ⟨A₀, hA₀⟩) φ₀ φ₀'
      h₀.symm h₀'.symm hφ
    exact ⟨A₁, hA₁, h, H⟩
end HomFunctorFinitePresentation
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.AffineLimit

theorem AlgebraicGeometry.AffineLimit.homIsLocallyOfFinitePresentation_of_locallyOfFinitePresentation
    (R : Type u) [CommRing R] {X : Scheme.{u}} (ξ : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation ξ] : HomIsLocallyOfFinitePresentation ξ := by p2m_exact_reverting @_root_.FermatProofs.HomFunctorFinitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_AffineLimit_presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_AffineLimit_presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType.AlgebraicGeometry TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Spec.map_preimage IsOpenImmersion.lift Scheme.openCoverOfIsOpenCover_X Scheme.zariskiTopology morphismRestrict_ι Scheme.Opens.range_ι Scheme.Hom IsAffine LocallyOfFiniteType Spec Spec.map Scheme IsOpenImmersion Scheme.openCoverOfIsOpenCover_f Scheme.Hom.isoImage_inv_ι Spec.preimage HasRingHomProperty.Spec_iff Scheme.Cover.glueMorphisms Scheme.Opens.ι_apply Scheme.isBasis_affineOpens IsAffineOpen Scheme.Opens Scheme.homOfLE_ι Scheme.Hom.coe_image Scheme.Cover.ι_glueMorphisms Scheme.Cover.hom_ext Scheme.Opens.iSupOpenCover HasRingHomProperty IsOpenImmersion.lift_fac Scheme.Hom.comp_apply Scheme.Cover"
namespace AffineLimit
p2m_export "AlgebraicGeometry.AffineLimit" "specOver IsLocallyFinitePresentationSurj IsLocallyFinitePresentationInj HomIsLocallyOfFinitePresentation"
p2m_open "AlgebraicGeometry.AffineLimit AlgebraicGeometry"

namespace FinitePresentationChartExtension

variable {R : Type u} [CommRing R] {G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1)}
  {ι : Type u} {X : ι → Scheme.{u}} (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)

structure Hyps : Prop where
  sheaf : Presieve.IsSheaf Scheme.zariskiTopology G.overTotal
  surj : IsLocallyFinitePresentationSurj G
  inj : IsLocallyFinitePresentationInj G
  hom_isLFP : ∀ i, HomIsLocallyOfFinitePresentation (uliftYonedaEquiv (f i)).1
  charts : ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv x).1 →
      ∃ (U : ι → T.Opens) (φ : ∀ i, (↑(U i) : Scheme.{u}) ⟶ X i),
        (⨆ i, U i) = ⊤ ∧
        ∀ i, uliftYoneda.{u + 1}.map (φ i) ≫ f i = uliftYoneda.{u + 1}.map (U i).ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X i),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑(U i), χ ≫ (U i).ι = ψ ∧ χ ≫ φ i = φ'

section general

variable {F : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)}

lemma uliftYonedaEquiv_map_comp {W W' : Scheme.{u}} (g : W' ⟶ W) (a : uliftYoneda.{u + 1}.obj W ⟶ F) :
    uliftYonedaEquiv (uliftYoneda.{u + 1}.map g ≫ a) = F.map g.op (uliftYonedaEquiv a) :=
  (uliftYonedaEquiv_naturality (X := op W) a g.op).symm

lemma app_up {W W' : Scheme.{u}} (g : W' ⟶ W) (a : uliftYoneda.{u + 1}.obj W ⟶ F) :
    a.app (op W') ⟨g⟩ = uliftYonedaEquiv (uliftYoneda.{u + 1}.map g ≫ a) := by
  rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]

lemma hom_ext_of_openCover (hF : Presieve.IsSheaf Scheme.zariskiTopology F) {W : Scheme.{u}}
    (𝒰 : W.OpenCover) {a b : uliftYoneda.{u + 1}.obj W ⟶ F}
    (h : ∀ j, uliftYoneda.{u + 1}.map (𝒰.f j) ≫ a = uliftYoneda.{u + 1}.map (𝒰.f j) ≫ b) : a = b := by
  apply uliftYonedaEquiv.injective
  refine (hF.isSheafFor _ 𝒰.mem_grothendieckTopology).isSeparatedFor.ext ?_
  rintro Y g ⟨j⟩
  rw [← uliftYonedaEquiv_map_comp, ← uliftYonedaEquiv_map_comp, h j]

lemma exists_isAffineOpen_mem_le {W : Scheme.{u}} {U : W.Opens} {p : W} (hp : p ∈ U) :
    ∃ W₀ : W.Opens, IsAffineOpen W₀ ∧ p ∈ W₀ ∧ W₀ ≤ U := by
  obtain ⟨W₀, hW₀, hpW₀, hle⟩ := (Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)) hp
  exact ⟨W₀, hW₀, hpW₀, hle⟩

lemma locallyOfFiniteType_Spec_algebraMap (A₀ : Type u) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
  exact RingHom.finiteType_algebraMap.mpr ‹_›

lemma Spec_map_algHom_comp {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]

lemma Spec_map_val_comp_inclusion {A : Type u} [CommRing A] [Algebra R A] {S S' : Subalgebra R A} (hle : S ≤ S') :
    Spec.map (CommRingCat.ofHom S'.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) =
      Spec.map (CommRingCat.ofHom S.val.toRingHom) := by
  rw [← Spec.map_comp]; rfl

lemma Spec_map_val_comp_algebraMap {A : Type u} [CommRing A] [Algebra R A] (S : Subalgebra R A) :
    Spec.map (CommRingCat.ofHom S.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R ↥S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  rw [← Spec.map_comp]; rfl

end general

lemma fst_uliftYonedaEquiv_map_comp {W W' : Scheme.{u}} (g : W' ⟶ W)
    (a : uliftYoneda.{u + 1}.obj W ⟶ G.overTotal) :
    (uliftYonedaEquiv (uliftYoneda.{u + 1}.map g ≫ a)).1 = g ≫ (uliftYonedaEquiv a).1 := by
  rw [uliftYonedaEquiv_map_comp]; rfl

variable {f} in
lemma fst_eq_of_comp_eq {W W' : Scheme.{u}} {i : ι} {a : W ⟶ X i} {y : uliftYoneda.{u + 1}.obj W' ⟶ G.overTotal}
    {g : W ⟶ W'} (h : uliftYoneda.{u + 1}.map a ≫ f i = uliftYoneda.{u + 1}.map g ≫ y) :
    a ≫ (uliftYonedaEquiv (f i)).1 = g ≫ (uliftYonedaEquiv y).1 := by
  rw [← fst_uliftYonedaEquiv_map_comp, ← fst_uliftYonedaEquiv_map_comp, h]

lemma hom_ext_overTotal {W : Scheme.{u}} {a b : uliftYoneda.{u + 1}.obj W ⟶ G.overTotal}
    (t : W ⟶ Spec (CommRingCat.of R)) (ha : (uliftYonedaEquiv a).1 = t) (hb : (uliftYonedaEquiv b).1 = t)
    (h : Functor.OverTotal.toFibre (Over.mk t) (uliftYonedaEquiv a) ha =
      Functor.OverTotal.toFibre (Over.mk t) (uliftYonedaEquiv b) hb) : a = b := by
  apply uliftYonedaEquiv.injective
  rw [← Functor.OverTotal.ofFibre_toFibre (Over.mk t) (uliftYonedaEquiv a) ha, h,
    Functor.OverTotal.ofFibre_toFibre]

lemma toFibre_map_comp {W W' : Scheme.{u}} {t : W ⟶ Spec (CommRingCat.of R)} {t' : W' ⟶ Spec (CommRingCat.of R)}
    (g : W' ⟶ W) (hg : g ≫ t = t') (a : uliftYoneda.{u + 1}.obj W ⟶ G.overTotal)
    (ha : (uliftYonedaEquiv a).1 = t) (ha' : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map g ≫ a)).1 = t') :
    Functor.OverTotal.toFibre (Over.mk t') (uliftYonedaEquiv (uliftYoneda.{u + 1}.map g ≫ a)) ha' =
      G.map (Over.homMk g hg : Over.mk t' ⟶ Over.mk t).op
        (Functor.OverTotal.toFibre (Over.mk t) (uliftYonedaEquiv a) ha) := by
  have hb' : (G.overTotal.map (Over.homMk g hg : Over.mk t' ⟶ Over.mk t).left.op (uliftYonedaEquiv a)).1 =
      (Over.mk t').hom := (congrArg (g ≫ ·) ha).trans hg
  exact (Functor.OverTotal.toFibre_congr _ (uliftYonedaEquiv_map_comp g a) ha' hb').trans
    (Functor.OverTotal.toFibre_naturality (Over.homMk g hg : Over.mk t' ⟶ Over.mk t) _ ha hb')

lemma eq_of_comp_eq_of_locallyOfFiniteType (h : Hyps f) {i : ι} {T : Scheme.{u}} (a b : T ⟶ X i)
    [LocallyOfFiniteType (a ≫ (uliftYonedaEquiv (f i)).1)]
    (hab : uliftYoneda.{u + 1}.map a ≫ f i = uliftYoneda.{u + 1}.map b ≫ f i) : a = b := by
  have hy1 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map a ≫ f i)).1 = a ≫ (uliftYonedaEquiv (f i)).1 :=
    fst_uliftYonedaEquiv_map_comp a (f i)
  obtain ⟨U, φ, -, hU⟩ := h.charts (uliftYoneda.{u + 1}.map a ≫ f i) (by rw [hy1]; infer_instance)
  obtain ⟨-, cart⟩ := hU i
  have hl : LocallyOfFiniteType (𝟙 T ≫ (uliftYonedaEquiv (uliftYoneda.{u + 1}.map a ≫ f i)).1) := by
    rw [Category.id_comp, hy1]; infer_instance
  obtain ⟨χa, ha1, ha2⟩ := cart (𝟙 T) a hl (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  obtain ⟨χb, hb1, hb2⟩ := cart (𝟙 T) b hl (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hab.symm)
  have : χa = χb := by rw [← cancel_mono (U i).ι, ha1, hb1]
  rw [← ha2, ← hb2, this]

lemma eq_of_comp_eq_Spec (h : Hyps f) {i : ι} (B : Type u) [CommRing B] [Algebra R B]
    (a b : Spec (CommRingCat.of B) ⟶ X i)
    (ha : a ≫ (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hab : uliftYoneda.{u + 1}.map a ≫ f i = uliftYoneda.{u + 1}.map b ≫ f i) : a = b := by
  have hb : b ≫ (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← ha, ← fst_uliftYonedaEquiv_map_comp, ← fst_uliftYonedaEquiv_map_comp, hab]
  obtain ⟨A₀, hA₀, a₀, ha₀, haa₀⟩ := (h.hom_isLFP i).1 B a ha
  obtain ⟨A₀', hA₀', b₀, hb₀, hbb₀⟩ := (h.hom_isLFP i).1 B b hb

  obtain ⟨A₁, hA₁, a₁, b₁, ha₁, haa₁, hb₁, hbb₁⟩ : ∃ (A₁ : Subalgebra R B) (_ : A₁.FG)
      (a₁ b₁ : Spec (CommRingCat.of ↥A₁) ⟶ X i),
      a₁ ≫ (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₁)) ∧
      Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫ a₁ = a ∧
      b₁ ≫ (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₁)) ∧
      Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ≫ b₁ = b :=
    ⟨A₀ ⊔ A₀', hA₀.sup hA₀',
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : A₀ ≤ A₀ ⊔ A₀')).toRingHom) ≫ a₀,
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : A₀' ≤ A₀ ⊔ A₀')).toRingHom) ≫ b₀,
      by rw [Category.assoc, ha₀, Spec_map_algHom_comp],
      by rw [← Category.assoc, Spec_map_val_comp_inclusion]; exact haa₀,
      by rw [Category.assoc, hb₀, Spec_map_algHom_comp],
      by rw [← Category.assoc, Spec_map_val_comp_inclusion]; exact hbb₀⟩
  have e1 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map a₁ ≫ f i)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥A₁)) := by
    rw [fst_uliftYonedaEquiv_map_comp]; exact ha₁
  have e2 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map b₁ ≫ f i)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥A₁)) := by
    rw [fst_uliftYonedaEquiv_map_comp]; exact hb₁
  have E1 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) ≫
      uliftYoneda.{u + 1}.map a₁ ≫ f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Functor.map_comp_assoc, haa₁, fst_uliftYonedaEquiv_map_comp]; exact ha
  have E2 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) ≫
      uliftYoneda.{u + 1}.map b₁ ≫ f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Functor.map_comp_assoc, hbb₁, fst_uliftYonedaEquiv_map_comp]; exact hb

  obtain ⟨A₂, hA₂, hle, hA₂eq⟩ := h.inj B A₁ hA₁
    (Functor.OverTotal.toFibre (specOver R ↥A₁) (uliftYonedaEquiv (uliftYoneda.{u + 1}.map a₁ ≫ f i)) e1)
    (Functor.OverTotal.toFibre (specOver R ↥A₁) (uliftYonedaEquiv (uliftYoneda.{u + 1}.map b₁ ≫ f i)) e2)
    ((toFibre_map_comp (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) (Spec_map_val_comp_algebraMap A₁)
        _ e1 E1).symm.trans
      ((Functor.OverTotal.toFibre_congr _
        (by rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, haa₁, hbb₁, hab]) E1 E2).trans
      (toFibre_map_comp (Spec.map (CommRingCat.ofHom A₁.val.toRingHom)) (Spec_map_val_comp_algebraMap A₁)
        _ e2 E2)))
  have ha₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ a₁) ≫
      (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₂)) := by
    rw [Category.assoc, ha₁, Spec_map_algHom_comp]
  have hb₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ b₁) ≫
      (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₂)) := by
    rw [Category.assoc, hb₁, Spec_map_algHom_comp]
  have E1' : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)) ≫ uliftYoneda.{u + 1}.map a₁ ≫ f i)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥A₂)) := by
    rw [← Functor.map_comp_assoc, fst_uliftYonedaEquiv_map_comp]; exact ha₂
  have E2' : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)) ≫ uliftYoneda.{u + 1}.map b₁ ≫ f i)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥A₂)) := by
    rw [← Functor.map_comp_assoc, fst_uliftYonedaEquiv_map_comp]; exact hb₂
  have hab₂ : uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ a₁) ≫
      f i = uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ b₁) ≫
      f i := by
    rw [Functor.map_comp_assoc, Functor.map_comp_assoc]
    refine hom_ext_overTotal (Spec.map (CommRingCat.ofHom (algebraMap R ↥A₂))) E1' E2' ?_
    exact (toFibre_map_comp _ (Spec_map_algHom_comp _) _ e1 E1').trans
      (hA₂eq.trans (toFibre_map_comp _ (Spec_map_algHom_comp _) _ e2 E2').symm)
  haveI : Algebra.FiniteType R ↥A₂ := (Subalgebra.fg_iff_finiteType A₂).mp hA₂
  haveI : LocallyOfFiniteType ((Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ a₁) ≫
      (uliftYonedaEquiv (f i)).1) := by
    rw [ha₂]; exact locallyOfFiniteType_Spec_algebraMap ↥A₂
  have h₂ := eq_of_comp_eq_of_locallyOfFiniteType f h _ _ hab₂
  rw [← haa₁, ← hbb₁, ← Spec_map_val_comp_inclusion hle, Category.assoc, Category.assoc, h₂]

lemma eq_of_comp_eq (h : Hyps f) {i : ι} {W : Scheme.{u}} (a b : W ⟶ X i)
    (hab : uliftYoneda.{u + 1}.map a ≫ f i = uliftYoneda.{u + 1}.map b ≫ f i) : a = b := by
  refine Scheme.Cover.hom_ext W.affineCover _ _ fun j => ?_

  set e := (W.affineCover.X j).isoSpec
  suffices e.inv ≫ W.affineCover.f j ≫ a = e.inv ≫ W.affineCover.f j ≫ b by
    simpa using congrArg (e.hom ≫ ·) this
  set t := (e.inv ≫ W.affineCover.f j ≫ a) ≫ (uliftYonedaEquiv (f i)).1 with ht
  letI : Algebra R Γ(W.affineCover.X j, ⊤) := (Spec.preimage t).hom.toAlgebra
  refine eq_of_comp_eq_Spec f h Γ(W.affineCover.X j, ⊤) _ _ ?_ (by simp only [Functor.map_comp, Category.assoc, hab])
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]

structure LocalLift {T : Scheme.{u}} (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal) (i : ι) where

  V : T.Opens

  φ : (↑V : Scheme.{u}) ⟶ X i
  w : uliftYoneda.{u + 1}.map φ ≫ f i = uliftYoneda.{u + 1}.map V.ι ≫ x

variable {T : Scheme.{u}} (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal)

abbrev chartOpen (i : ι) : T.Opens := ⨆ s : LocalLift f x i, s.V

lemma le_chartOpen {i : ι} (s : LocalLift f x i) : s.V ≤ chartOpen f x i :=
  le_iSup (fun s : LocalLift f x i => s.V) s

noncomputable abbrev chartCover (i : ι) : (↑(chartOpen f x i) : Scheme.{u}).OpenCover :=
  Scheme.Opens.iSupOpenCover (fun s : LocalLift f x i => s.V)

lemma chartCover_f_ι {i : ι} (s : LocalLift f x i) : (chartCover f x i).f s ≫ (chartOpen f x i).ι = s.V.ι :=
  T.homOfLE_ι (le_chartOpen f x s)

noncomputable def chartMap (h : Hyps f) (i : ι) : (↑(chartOpen f x i) : Scheme.{u}) ⟶ X i :=
  Scheme.Cover.glueMorphisms (chartCover f x i)
    (fun s => s.φ) (fun s t => eq_of_comp_eq f h _ _ (by

      have hw : ∀ r : LocalLift f x i,
          uliftYoneda.{u + 1}.map (show (chartCover f x i).X r ⟶ X i from r.φ) ≫ f i =
            uliftYoneda.{u + 1}.map ((chartCover f x i).f r) ≫ uliftYoneda.{u + 1}.map (chartOpen f x i).ι ≫ x := by
        intro r
        rw [← uliftYoneda.{u + 1}.map_comp_assoc, chartCover_f_ι]
        exact r.w
      rw [uliftYoneda.{u + 1}.map_comp_assoc, uliftYoneda.{u + 1}.map_comp_assoc, hw s, hw t,
        ← uliftYoneda.{u + 1}.map_comp_assoc, pullback.condition, uliftYoneda.{u + 1}.map_comp_assoc]))

lemma chartCover_f_chartMap (h : Hyps f) {i : ι} (s : LocalLift f x i) :
    (chartCover f x i).f s ≫ chartMap f x h i = s.φ :=
  Scheme.Cover.ι_glueMorphisms (chartCover f x i) _ _ s

lemma chartMap_w (h : Hyps f) (i : ι) :
    uliftYoneda.{u + 1}.map (chartMap f x h i) ≫ f i = uliftYoneda.{u + 1}.map (chartOpen f x i).ι ≫ x := by
  refine hom_ext_of_openCover h.sheaf (chartCover f x i) fun s => ?_
  rw [← uliftYoneda.{u + 1}.map_comp_assoc, ← uliftYoneda.{u + 1}.map_comp_assoc, chartCover_f_chartMap,
    chartCover_f_ι]
  exact s.w

lemma image_preimage_le_chartOpen (V : T.Opens) {T₀ : Scheme.{u}}
    (x₀ : uliftYoneda.{u + 1}.obj T₀ ⟶ G.overTotal) (π : (↑V : Scheme.{u}) ⟶ T₀)
    (hπ : uliftYoneda.{u + 1}.map π ≫ x₀ = uliftYoneda.{u + 1}.map V.ι ≫ x)
    {i : ι} (U₀ : T₀.Opens) (φ₀ : (↑U₀ : Scheme.{u}) ⟶ X i)
    (h₀ : uliftYoneda.{u + 1}.map φ₀ ≫ f i = uliftYoneda.{u + 1}.map U₀.ι ≫ x₀) :
    V.ι ''ᵁ (π ⁻¹ᵁ U₀) ≤ chartOpen f x i :=
  le_chartOpen f x
    { V := V.ι ''ᵁ (π ⁻¹ᵁ U₀)
      φ := (V.ι.isoImage (π ⁻¹ᵁ U₀)).inv ≫ (π ∣_ U₀) ≫ φ₀
      w := by
        rw [uliftYoneda.{u + 1}.map_comp_assoc, uliftYoneda.{u + 1}.map_comp_assoc, h₀,
          ← uliftYoneda.{u + 1}.map_comp_assoc (π ∣_ U₀), morphismRestrict_ι, uliftYoneda.{u + 1}.map_comp_assoc,
          hπ, ← uliftYoneda.{u + 1}.map_comp_assoc, ← uliftYoneda.{u + 1}.map_comp_assoc, Category.assoc,
          Scheme.Hom.isoImage_inv_ι] }

lemma exists_descent (h : Hyps f) (V : T.Opens) (hV : IsAffineOpen V) :
    ∃ (A₀ : Type u) (_ : CommRing A₀) (_ : Algebra R A₀) (_ : Algebra.FiniteType R A₀)
      (x₀ : uliftYoneda.{u + 1}.obj (Spec (CommRingCat.of A₀)) ⟶ G.overTotal)
      (π : (↑V : Scheme.{u}) ⟶ Spec (CommRingCat.of A₀)),
      (uliftYonedaEquiv x₀).1 = Spec.map (CommRingCat.ofHom (algebraMap R A₀)) ∧
      uliftYoneda.{u + 1}.map π ≫ x₀ = uliftYoneda.{u + 1}.map V.ι ≫ x := by
  haveI : IsAffine (↑V : Scheme.{u}) := hV
  set e := (↑V : Scheme.{u}).isoSpec with he
  set xA := uliftYoneda.{u + 1}.map (e.inv ≫ V.ι) ≫ x with hxA
  letI : Algebra R Γ(↑V, ⊤) := (Spec.preimage (uliftYonedaEquiv xA).1).hom.toAlgebra
  have hr : (uliftYonedaEquiv xA).1 = Spec.map (CommRingCat.ofHom (algebraMap R Γ(↑V, ⊤))) := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨A₀, hA₀, g₀, hg₀⟩ := h.surj Γ(↑V, ⊤) (Functor.OverTotal.toFibre (specOver R Γ(↑V, ⊤)) (uliftYonedaEquiv xA) hr)
  haveI : Algebra.FiniteType R ↥A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hA₀
  set x₀ : uliftYoneda.{u + 1}.obj (Spec (CommRingCat.of ↥A₀)) ⟶ G.overTotal :=
    uliftYonedaEquiv.symm (Functor.OverTotal.ofFibre (specOver R ↥A₀) g₀) with hx₀def
  have hx₀ : uliftYonedaEquiv x₀ = Functor.OverTotal.ofFibre (specOver R ↥A₀) g₀ := Equiv.apply_symm_apply _ _
  have hx₀1 : (uliftYonedaEquiv x₀).1 = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₀)) := by rw [hx₀]; rfl
  have E : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) ≫ x₀)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R Γ(↑V, ⊤))) := by
    rw [fst_uliftYonedaEquiv_map_comp, hx₀1, Spec_map_val_comp_algebraMap]
  refine ⟨↥A₀, inferInstance, inferInstance, inferInstance, x₀, e.hom ≫ Spec.map (CommRingCat.ofHom A₀.val.toRingHom),
    hx₀1, ?_⟩
  suffices uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) ≫ x₀ = xA from
    (uliftYoneda.{u + 1}.map_comp_assoc _ _ _).trans (((congrArg (uliftYoneda.{u + 1}.map e.hom ≫ ·) this)).trans
      (by rw [hxA, ← uliftYoneda.{u + 1}.map_comp_assoc, e.hom_inv_id_assoc]))
  refine hom_ext_overTotal _ E hr ?_
  rw [toFibre_map_comp _ (Spec_map_val_comp_algebraMap A₀) x₀ hx₀1 E, ← hg₀]
  congr 1
  exact (Functor.OverTotal.toFibre_congr _ hx₀ hx₀1 rfl).trans (Functor.OverTotal.toFibre_ofFibre _ g₀)

variable {x} in

lemma mem_of_comp_eq (h : Hyps f) {i : ι} (A₀ : Type u) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
    (x₀ : uliftYoneda.{u + 1}.obj (Spec (CommRingCat.of A₀)) ⟶ G.overTotal)
    (hx₀ : (uliftYonedaEquiv x₀).1 = Spec.map (CommRingCat.ofHom (algebraMap R A₀)))
    (U₀ : (Spec (CommRingCat.of A₀)).Opens) (φ₀ : (↑U₀ : Scheme.{u}) ⟶ X i)
    (cart₀ : ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ Spec (CommRingCat.of A₀)) (φ' : T' ⟶ X i),
      LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x₀).1) →
      uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x₀ →
      ∃ χ : T' ⟶ ↑U₀, χ ≫ U₀.ι = ψ ∧ χ ≫ φ₀ = φ')
    (B : Type u) [CommRing B] (k : A₀ →+* B) (b : Spec (CommRingCat.of B) ⟶ X i)
    (hb : uliftYoneda.{u + 1}.map b ≫ f i = uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom k)) ≫ x₀)
    (q : Spec (CommRingCat.of B)) : Spec.map (CommRingCat.ofHom k) q ∈ U₀ := by
  letI : Algebra R B := (k.comp (algebraMap R A₀)).toAlgebra
  let kₐ : A₀ →ₐ[R] B := { k with commutes' := fun _ => rfl }
  have hkR : Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := Spec_map_algHom_comp kₐ
  have hbR : b ≫ (uliftYonedaEquiv (f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [fst_eq_of_comp_eq hb, hx₀, hkR]
  obtain ⟨B₀, hB₀, b₀, hb₀R, hbb₀⟩ := (h.hom_isLFP i).1 B b hbR

  obtain ⟨B₁, hB₁, h01, κ, hκ⟩ : ∃ (B₁ : Subalgebra R B) (_ : B₁.FG) (_ : B₀ ≤ B₁) (κ : A₀ →ₐ[R] ↥B₁),
      B₁.val.comp κ = kₐ :=
    ⟨B₀ ⊔ kₐ.range, hB₀.sup (by rw [← Algebra.map_top]; exact Algebra.FiniteType.out.map kₐ), le_sup_left,
      kₐ.codRestrict (B₀ ⊔ kₐ.range) fun a => (le_sup_right : kₐ.range ≤ B₀ ⊔ kₐ.range) (kₐ.mem_range_self a),
      by ext; rfl⟩
  have hκk : Spec.map (CommRingCat.ofHom B₁.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom κ.toRingHom) =
      Spec.map (CommRingCat.ofHom k) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : A₀ →ₐ[R] B => Spec.map (CommRingCat.ofHom g.toRingHom)) hκ

  set b₁ := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h01).toRingHom) ≫ b₀ with hb₁def
  set σ₁ := Spec.map (CommRingCat.ofHom κ.toRingHom) with hσ₁def
  have hbb₁ : Spec.map (CommRingCat.ofHom B₁.val.toRingHom) ≫ b₁ = b := by
    rw [hb₁def, ← Category.assoc, Spec_map_val_comp_inclusion]; exact hbb₀
  have e1 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map b₁ ≫ f i)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥B₁)) := by
    rw [fst_uliftYonedaEquiv_map_comp, hb₁def, Category.assoc, hb₀R, Spec_map_algHom_comp]
  have e2 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map σ₁ ≫ x₀)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥B₁)) := by
    rw [fst_uliftYonedaEquiv_map_comp, hx₀, hσ₁def, Spec_map_algHom_comp]
  have E1 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom B₁.val.toRingHom)) ≫
      uliftYoneda.{u + 1}.map b₁ ≫ f i)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Functor.map_comp_assoc, hbb₁, fst_uliftYonedaEquiv_map_comp, hbR]
  have E2 : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom B₁.val.toRingHom)) ≫
      uliftYoneda.{u + 1}.map σ₁ ≫ x₀)).1 = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Functor.map_comp_assoc, hσ₁def, hκk, fst_uliftYonedaEquiv_map_comp, hx₀, hkR]
  obtain ⟨B₂, hB₂, hle, hB₂eq⟩ := h.inj B B₁ hB₁
    (Functor.OverTotal.toFibre (specOver R ↥B₁) (uliftYonedaEquiv (uliftYoneda.{u + 1}.map b₁ ≫ f i)) e1)
    (Functor.OverTotal.toFibre (specOver R ↥B₁) (uliftYonedaEquiv (uliftYoneda.{u + 1}.map σ₁ ≫ x₀)) e2)
    ((toFibre_map_comp (Spec.map (CommRingCat.ofHom B₁.val.toRingHom)) (Spec_map_val_comp_algebraMap B₁)
        _ e1 E1).symm.trans
      ((Functor.OverTotal.toFibre_congr _
        (by rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hbb₁, hσ₁def, hκk, hb]) E1 E2).trans
      (toFibre_map_comp (Spec.map (CommRingCat.ofHom B₁.val.toRingHom)) (Spec_map_val_comp_algebraMap B₁)
        _ e2 E2)))

  set j₂ := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) with hj₂
  have E1' : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map j₂ ≫ uliftYoneda.{u + 1}.map b₁ ≫ f i)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥B₂)) := by
    rw [fst_uliftYonedaEquiv_map_comp, e1, hj₂, Spec_map_algHom_comp]
  have E2' : (uliftYonedaEquiv (uliftYoneda.{u + 1}.map j₂ ≫ uliftYoneda.{u + 1}.map σ₁ ≫ x₀)).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R ↥B₂)) := by
    rw [fst_uliftYonedaEquiv_map_comp, e2, hj₂, Spec_map_algHom_comp]
  have heq : uliftYoneda.{u + 1}.map (j₂ ≫ b₁) ≫ f i = uliftYoneda.{u + 1}.map (j₂ ≫ σ₁) ≫ x₀ := by
    rw [Functor.map_comp_assoc, Functor.map_comp_assoc]
    refine hom_ext_overTotal (Spec.map (CommRingCat.ofHom (algebraMap R ↥B₂))) E1' E2' ?_
    exact (toFibre_map_comp _ (Spec_map_algHom_comp _) _ e1 E1').trans
      (hB₂eq.trans (toFibre_map_comp _ (Spec_map_algHom_comp _) _ e2 E2').symm)
  haveI : Algebra.FiniteType R ↥B₂ := (Subalgebra.fg_iff_finiteType B₂).mp hB₂
  have hlft : LocallyOfFiniteType ((j₂ ≫ σ₁) ≫ (uliftYonedaEquiv x₀).1) := by
    rw [hx₀, Category.assoc, hσ₁def, Spec_map_algHom_comp, hj₂, Spec_map_algHom_comp]
    exact locallyOfFiniteType_Spec_algebraMap ↥B₂
  obtain ⟨χ, hχ, -⟩ := cart₀ (j₂ ≫ σ₁) (j₂ ≫ b₁) hlft heq

  have hk' : Spec.map (CommRingCat.ofHom k) = Spec.map (CommRingCat.ofHom B₂.val.toRingHom) ≫ χ ≫ U₀.ι := by
    rw [hχ, ← Category.assoc, hj₂, Spec_map_val_comp_inclusion hle, hσ₁def, hκk]
  rw [hk', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  simp

lemma mem_chartOpen (h : Hyps f) {i : ι} {W : Scheme.{u}} (ψ : W ⟶ T) (φ' : W ⟶ X i)
    (hφ' : uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x) (p : W) :
    ψ p ∈ chartOpen f x i := by

  obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_le (show ψ p ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨A₀, _, _, _, x₀, π, hx₀, hπ⟩ := exists_descent f x h V hV
  haveI hl : LocallyOfFiniteType (uliftYonedaEquiv x₀).1 := by rw [hx₀]; exact locallyOfFiniteType_Spec_algebraMap A₀
  obtain ⟨U₀, φ₀, -, hU₀⟩ := h.charts x₀ hl
  obtain ⟨h₀, cart₀⟩ := hU₀ i

  obtain ⟨W₀, hW₀, hpW₀, hle⟩ := exists_isAffineOpen_mem_le (show p ∈ ψ ⁻¹ᵁ V from hpV)
  haveI : IsAffine (↑W₀ : Scheme.{u}) := hW₀
  set e := (↑W₀ : Scheme.{u}).isoSpec with he
  set ψV : (↑W₀ : Scheme.{u}) ⟶ ↑V := W.homOfLE hle ≫ ψ ∣_ V with hψV
  have hψV_ι : ψV ≫ V.ι = W₀.ι ≫ ψ := by
    rw [hψV, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  set τ := e.inv ≫ ψV ≫ π with hτ
  set k := (Spec.preimage τ).hom with hk
  have hkτ : Spec.map (CommRingCat.ofHom k) = τ := by rw [hk, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hb : uliftYoneda.{u + 1}.map (e.inv ≫ W₀.ι ≫ φ') ≫ f i =
      uliftYoneda.{u + 1}.map (Spec.map (CommRingCat.ofHom k)) ≫ x₀ := by
    rw [hkτ, hτ, uliftYoneda.{u + 1}.map_comp_assoc, uliftYoneda.{u + 1}.map_comp_assoc, hφ',
      uliftYoneda.{u + 1}.map_comp_assoc, uliftYoneda.{u + 1}.map_comp_assoc, hπ,
      ← uliftYoneda.{u + 1}.map_comp_assoc ψV, hψV_ι, uliftYoneda.{u + 1}.map_comp_assoc]
  have hq := mem_of_comp_eq f h A₀ x₀ hx₀ (U₀ i) (φ₀ i) cart₀ _ k (e.inv ≫ W₀.ι ≫ φ') hb (e.hom ⟨p, hpW₀⟩)
  apply image_preimage_le_chartOpen f x V x₀ π hπ (U₀ i) (φ₀ i) h₀
  show ψ p ∈ ((V.ι ''ᵁ (π ⁻¹ᵁ U₀ i) : T.Opens) : Set T)
  rw [Scheme.Hom.coe_image]
  refine ⟨ψV ⟨p, hpW₀⟩, ?_, ?_⟩
  · show π (ψV ⟨p, hpW₀⟩) ∈ U₀ i
    rw [hkτ, hτ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hq
    simpa using hq
  · rw [← Scheme.Hom.comp_apply, hψV_ι, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]

lemma exists_mem_chartOpen (h : Hyps f) (p : T) : ∃ i, p ∈ chartOpen f x i := by
  obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_le (show p ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨A₀, _, _, _, x₀, π, hx₀, hπ⟩ := exists_descent f x h V hV
  haveI hl : LocallyOfFiniteType (uliftYonedaEquiv x₀).1 := by rw [hx₀]; exact locallyOfFiniteType_Spec_algebraMap A₀
  obtain ⟨U₀, φ₀, hcov, hU₀⟩ := h.charts x₀ hl
  have : π ⟨p, hpV⟩ ∈ (⊤ : (Spec (CommRingCat.of A₀)).Opens) := trivial
  rw [← hcov, Opens.mem_iSup] at this
  obtain ⟨i, hi⟩ := this
  refine ⟨i, image_preimage_le_chartOpen f x V x₀ π hπ (U₀ i) (φ₀ i) (hU₀ i).1 ?_⟩
  show p ∈ ((V.ι ''ᵁ (π ⁻¹ᵁ U₀ i) : T.Opens) : Set T)
  rw [Scheme.Hom.coe_image]
  exact ⟨⟨p, hpV⟩, hi, by simp⟩

lemma iSup_chartOpen (h : Hyps f) : ⨆ i, chartOpen f x i = ⊤ :=
  top_le_iff.mp fun p _ => Opens.mem_iSup.mpr (exists_mem_chartOpen f x h p)

lemma exists_fac (h : Hyps f) (i : ι) {W : Scheme.{u}} (ψ : W ⟶ T) (φ' : W ⟶ X i)
    (hφ' : uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x) :
    ∃ χ : W ⟶ ↑(chartOpen f x i), χ ≫ (chartOpen f x i).ι = ψ ∧ χ ≫ chartMap f x h i = φ' := by
  have hrange : Set.range ⇑ψ ⊆ Set.range ⇑(chartOpen f x i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact mem_chartOpen f x h ψ φ' hφ' p
  refine ⟨IsOpenImmersion.lift _ ψ hrange, IsOpenImmersion.lift_fac _ _ _, eq_of_comp_eq f h _ _ ?_⟩
  rw [Functor.map_comp_assoc, chartMap_w, ← Functor.map_comp_assoc, IsOpenImmersion.lift_fac, hφ']

lemma isPullback_chart (h : Hyps f) (i : ι) :
    IsPullback (uliftYoneda.{u + 1}.map (chartMap f x h i)) (uliftYoneda.{u + 1}.map (chartOpen f x i).ι)
      (f i) x := by
  apply IsPullback.of_forall_isPullback_app
  intro W
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, chartMap_w]
  · rintro ⟨a⟩ ⟨b⟩ ⟨-, h2⟩
    have h2' : a ≫ (chartOpen f x i).ι = b ≫ (chartOpen f x i).ι := congrArg ULift.down h2
    rw [cancel_mono] at h2'
    rw [h2']
  · rintro ⟨φ'⟩ ⟨ψ⟩ hc
    obtain ⟨χ, h1, h2⟩ := exists_fac f x h i ψ φ' (by
      apply uliftYonedaEquiv.injective
      rw [← app_up, ← app_up]
      exact hc)
    exact ⟨⟨χ⟩, congrArg ULift.up h2, congrArg ULift.up h1⟩

variable {x}

lemma presheafULift_isOpenImmersion (h : Hyps f) (i : ι) :
    MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i) :=
  MorphismProperty.relative.of_exists fun _ x =>
    ⟨_, uliftYoneda.{u + 1}.map (chartMap f x h i), (chartOpen f x i).ι, isPullback_chart f x h i, inferInstance⟩

lemma isLocallySurjective (h : Hyps f) : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) where
  imageSieve_mem {T} s := by
    obtain ⟨x, rfl⟩ := uliftYonedaEquiv.{u + 1}.surjective s
    refine GrothendieckTopology.superset_covering _ ?_
      ((T.openCoverOfIsOpenCover (chartOpen f x) (iSup_chartOpen f x h)).mem_grothendieckTopology)
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    refine ⟨(Sigma.ι (fun i => uliftYoneda.{u + 1}.obj (X i)) i).app _ ⟨chartMap f x h i⟩, ?_⟩
    rw [← types_comp_apply ((Sigma.ι (fun i => uliftYoneda.{u + 1}.obj (X i)) i).app _) ((Sigma.desc f).app _),
      ← NatTrans.comp_app, Sigma.ι_desc, app_up]
    erw [chartMap_w.{u} f x h i]
    erw [uliftYonedaEquiv_map_comp]
    rfl

end FinitePresentationChartExtension

end AlgebraicGeometry.AffineLimit

p2m_open "AlgebraicGeometry.AffineLimit FermatProofs.S_AlgebraicGeometry_AffineLimit_presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType.AlgebraicGeometry.AffineLimit"

theorem solution (R : Type u) [CommRing R] (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (hG : Presieve.IsSheaf Scheme.zariskiTopology G.overTotal)
    (hsurj : IsLocallyFinitePresentationSurj G) (hinj : IsLocallyFinitePresentationInj G)
    {ι : Type u} (X : ι → Scheme.{u}) (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)
    (hX : ∀ i, HomIsLocallyOfFinitePresentation (uliftYonedaEquiv (f i)).1)
    (H : ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv x).1 →
      ∃ (U : ι → T.Opens) (φ : ∀ i, (↑(U i) : Scheme.{u}) ⟶ X i),
        (⨆ i, U i) = ⊤ ∧
        ∀ i, uliftYoneda.{u + 1}.map (φ i) ≫ f i = uliftYoneda.{u + 1}.map (U i).ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X i),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑(U i), χ ≫ (U i).ι = ψ ∧ χ ≫ φ i = φ') :
    (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) :=
  have h : AlgebraicGeometry.AffineLimit.FinitePresentationChartExtension.Hyps f := ⟨hG, hsurj, hinj, hX, H⟩
  ⟨AlgebraicGeometry.AffineLimit.FinitePresentationChartExtension.presheafULift_isOpenImmersion f h,
    AlgebraicGeometry.AffineLimit.FinitePresentationChartExtension.isLocallySurjective f h⟩
end S_AlgebraicGeometry_AffineLimit_presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.AffineLimit

theorem AlgebraicGeometry.AffineLimit.presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType
    (R : Type u) [CommRing R] (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (hG : Presieve.IsSheaf Scheme.zariskiTopology G.overTotal)
    (hsurj : IsLocallyFinitePresentationSurj G) (hinj : IsLocallyFinitePresentationInj G)
    {ι : Type u} (X : ι → Scheme.{u}) (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)
    (hX : ∀ i, HomIsLocallyOfFinitePresentation (uliftYonedaEquiv (f i)).1)
    (H : ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv x).1 →
      ∃ (U : ι → T.Opens) (φ : ∀ i, (↑(U i) : Scheme.{u}) ⟶ X i),
        (⨆ i, U i) = ⊤ ∧
        ∀ i, uliftYoneda.{u + 1}.map (φ i) ≫ f i = uliftYoneda.{u + 1}.map (U i).ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X i),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑(U i), χ ≫ (U i).ι = ψ ∧ χ ≫ φ i = φ') :
    (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_AffineLimit_presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType.solution
end
section
namespace FermatProofs.S_Module_IsDirectLimit_exists_linearEquiv_of_finitePresentation

set_option autoImplicit false

open TensorProduct

namespace DirectLimitFinitePresentation

section Helpers

variable {R : Type*} [CommRing R] {S T : Type*} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

theorem rTensor_algHom_smul (σ : S →ₐ[R] T) (Q : Type*) [AddCommGroup Q] [Module R Q]
    (b : S) (z : S ⊗[R] Q) :
    σ.toLinearMap.rTensor Q (b • z) = σ b • σ.toLinearMap.rTensor Q z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s q => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp [smul_add, hx, hy]

theorem ext_one_tmul {P N : Type*} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N]
    {f₁ f₂ : S ⊗[R] P →ₗ[S] N} (h : ∀ p, f₁ (1 ⊗ₜ p) = f₂ (1 ⊗ₜ p)) : f₁ = f₂ := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s p
  have : s ⊗ₜ[R] p = s • ((1 : S) ⊗ₜ[R] p) := by simp [TensorProduct.smul_tmul']
  rw [this, map_smul, map_smul, h]

theorem rTensor_comp_apply_tmul (σ : S →ₐ[R] T) {P Q : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (ξ : S ⊗[R] P →ₗ[S] S ⊗[R] Q) (b : S) (p : P) :
    (σ.toLinearMap.rTensor Q ∘ₗ ξ.restrictScalars R) (b ⊗ₜ p) =
      σ b • σ.toLinearMap.rTensor Q (ξ (1 ⊗ₜ p)) := by
  have hb : b ⊗ₜ[R] p = b • ((1 : S) ⊗ₜ[R] p) := by simp [TensorProduct.smul_tmul']
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hb, ξ.map_smul, rTensor_algHom_smul]

theorem comp_rTensor_apply_tmul (σ : S →ₐ[R] T) {P N : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    (ξ : T ⊗[R] P →ₗ[T] N) (b : S) (p : P) :
    (ξ.restrictScalars R ∘ₗ σ.toLinearMap.rTensor P) (b ⊗ₜ p) = σ b • ξ (1 ⊗ₜ p) := by
  have hb : σ b ⊗ₜ[R] p = σ b • ((1 : T) ⊗ₜ[R] p) := by simp [TensorProduct.smul_tmul']
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, hb, ξ.map_smul]

theorem rTensor_liftBaseChange_tmul (σ : S →ₐ[R] T) {P Q : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (u : P →ₗ[R] S ⊗[R] Q) (b : S) (p : P) :
    σ.toLinearMap.rTensor Q (u.liftBaseChange S (b ⊗ₜ p)) = σ b • σ.toLinearMap.rTensor Q (u p) := by
  rw [LinearMap.liftBaseChange_tmul, rTensor_algHom_smul]

theorem finitePresentation_tensorProduct (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.FinitePresentation R M] [Module.FinitePresentation R N] :
    Module.FinitePresentation R (M ⊗[R] N) := by
  classical
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R N
  haveI : Module.FinitePresentation R (M ⊗[R] (Fin n → R)) :=
    Module.FinitePresentation.of_equiv (TensorProduct.piScalarRight R R M (Fin n)).symm
  haveI : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  refine Module.finitePresentation_of_surjective
    ((e.symm.toLinearMap ∘ₗ K.mkQ).lTensor M)
    (LinearMap.lTensor_surjective M (e.symm.surjective.comp (Submodule.mkQ_surjective K))) ?_
  rw [LinearMap.lTensor_comp, LinearMap.ker_comp, ← LinearEquiv.coe_lTensor, LinearEquiv.ker,
    Submodule.comap_bot, lTensor_mkQ]
  exact Module.Finite.iff_fg.mp inferInstance

end Helpers

section Cocone

variable {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  (t : ∀ i j, i ≤ j → G i →ₗ[R] G j)
  {A : Type*} [AddCommGroup A] [Module R A] (ψ : ∀ i, G i →ₗ[R] A)

omit [Nonempty ι] in
theorem exists_ge_ge (i j : ι) : ∃ k, i ≤ k ∧ j ≤ k := directed_of (· ≤ ·) i j

theorem cocone_rTensor_surj (hψ : ∀ i j (h : i ≤ j) x, ψ j (t i j h x) = ψ i x)
    (hsurj : ∀ a, ∃ i x, ψ i x = a) (Q : Type*) [AddCommGroup Q] [Module R Q]
    (z : A ⊗[R] Q) : ∃ (i : ι) (x : G i ⊗[R] Q), (ψ i).rTensor Q x = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨Classical.arbitrary ι, 0, map_zero _⟩
  | tmul a q =>
    obtain ⟨i, x, rfl⟩ := hsurj a
    exact ⟨i, x ⊗ₜ q, by simp⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨i₁, x₁, rfl⟩ := h₁
    obtain ⟨i₂, x₂, rfl⟩ := h₂
    obtain ⟨k, h₁k, h₂k⟩ := exists_ge_ge i₁ i₂
    refine ⟨k, (t i₁ k h₁k).rTensor Q x₁ + (t i₂ k h₂k).rTensor Q x₂, ?_⟩
    have e₁ : ψ k ∘ₗ t i₁ k h₁k = ψ i₁ := LinearMap.ext (hψ _ _ _)
    have e₂ : ψ k ∘ₗ t i₂ k h₂k = ψ i₂ := LinearMap.ext (hψ _ _ _)
    simp only [map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e₁, e₂]

theorem lift_bijective [DecidableEq ι] (hψ : ∀ i j (h : i ≤ j) x, ψ j (t i j h x) = ψ i x)
    (hsurj : ∀ a, ∃ i x, ψ i x = a)
    (hzero : ∀ i x, ψ i x = 0 → ∃ (j : ι) (h : i ≤ j), t i j h x = 0) :
    Function.Bijective (Module.DirectLimit.lift R ι G t ψ hψ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    rw [Module.DirectLimit.lift_of] at hz
    obtain ⟨j, hij, hj⟩ := hzero i x hz
    rw [← Module.DirectLimit.of_f (hij := hij), hj, map_zero]
  · intro a
    obtain ⟨i, x, rfl⟩ := hsurj a
    exact ⟨Module.DirectLimit.of R ι G t i x, Module.DirectLimit.lift_of ..⟩

theorem cocone_rTensor_zero [DirectedSystem G (t · · ·)]
    (hψ : ∀ i j (h : i ≤ j) x, ψ j (t i j h x) = ψ i x)
    (hsurj : ∀ a, ∃ i x, ψ i x = a)
    (hzero : ∀ i x, ψ i x = 0 → ∃ (j : ι) (h : i ≤ j), t i j h x = 0)
    (Q : Type*) [AddCommGroup Q] [Module R Q] (i : ι) (x : G i ⊗[R] Q)
    (hx : (ψ i).rTensor Q x = 0) : ∃ (j : ι) (h : i ≤ j), (t i j h).rTensor Q x = 0 := by
  classical
  let Φ := LinearEquiv.ofBijective _ (lift_bijective t ψ hψ hsurj hzero)
  have hΦ : Φ.toLinearMap ∘ₗ Module.DirectLimit.of R ι G t i = ψ i :=
    LinearMap.ext fun y => Module.DirectLimit.lift_of (f := t) ψ hψ y
  have h1 : (Φ.rTensor Q) ((Module.DirectLimit.of R ι G t i).rTensor Q x) = 0 := by
    rw [← LinearEquiv.coe_coe, LinearEquiv.coe_rTensor, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, hΦ, hx]
  have h2 : (Module.DirectLimit.of R ι G t i).rTensor Q x = 0 :=
    (Φ.rTensor Q).injective (by rw [h1, map_zero])
  have h3 := congrArg (TensorProduct.directLimitLeft t Q) h2
  rw [TensorProduct.directLimitLeft_rTensor_of, map_zero] at h3
  exact Module.DirectLimit.of.zero_exact h3

theorem exists_comp_eq_of_finite [DirectedSystem G (t · · ·)]
    (hzero : ∀ i x, ψ i x = 0 → ∃ (j : ι) (h : i ≤ j), t i j h x = 0)
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {i : ι} (u v : M →ₗ[R] G i) (huv : ψ i ∘ₗ u = ψ i ∘ₗ v) :
    ∃ (j : ι) (hij : i ≤ j), t i j hij ∘ₗ u = t i j hij ∘ₗ v := by
  classical
  suffices key : ∀ w : M →ₗ[R] G i, ψ i ∘ₗ w = 0 →
      ∃ (j : ι) (hij : i ≤ j), t i j hij ∘ₗ w = 0 by
    obtain ⟨j, hij, h⟩ := key (u - v) (by rw [LinearMap.comp_sub, huv, sub_self])
    exact ⟨j, hij, sub_eq_zero.mp (by rw [← LinearMap.comp_sub, h])⟩
  intro w hw
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose jf hjf hz using fun m : M => hzero i (w m) (by simpa using LinearMap.congr_fun hw m)
  obtain ⟨j, hj⟩ := Finset.exists_le (insert i (s.image jf))
  have hij : i ≤ j := hj i (Finset.mem_insert_self ..)
  refine ⟨j, hij, ?_⟩
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  intro m hm
  have hjm : jf m ≤ j := hj _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem jf hm))
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
  rw [show t i j hij (w m) = t (jf m) j hjm (t i (jf m) (hjf m) (w m)) from
    (DirectedSystem.map_map (f := (t · · ·)) (hjf m) hjm (w m)).symm, hz, map_zero]

theorem exists_factor_of_finitePresentation [DirectedSystem G (t · · ·)]
    (hψ : ∀ i j (h : i ≤ j) x, ψ j (t i j h x) = ψ i x)
    (hsurj : ∀ a, ∃ i x, ψ i x = a)
    (hzero : ∀ i x, ψ i x = 0 → ∃ (j : ι) (h : i ≤ j), t i j h x = 0)
    {M : Type*} [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (φ : M →ₗ[R] A) : ∃ (i : ι) (u : M →ₗ[R] G i), ψ i ∘ₗ u = φ := by
  classical
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R M
  choose i₀ x₀ hx₀ using fun k : Fin n => hsurj (φ (e.symm (K.mkQ (Pi.single k 1))))
  obtain ⟨i, hi⟩ := Finset.exists_le (Finset.univ.image i₀)
  have hik : ∀ k, i₀ k ≤ i := fun k => hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let y : Fin n → G i := fun k => t (i₀ k) i (hik k) (x₀ k)
  let u₀ : (Fin n → R) →ₗ[R] G i := Fintype.linearCombination R y
  have hu₀ : ψ i ∘ₗ u₀ = φ ∘ₗ e.symm.toLinearMap ∘ₗ K.mkQ := by
    apply LinearMap.pi_ext'
    intro k
    apply LinearMap.ext_ring
    simp [u₀, y, Fintype.linearCombination_apply_single, hψ, hx₀]
  have : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  obtain ⟨j, hij, hj⟩ := exists_comp_eq_of_finite t ψ hzero (u₀ ∘ₗ K.subtype) 0 (by
    rw [LinearMap.comp_zero, ← LinearMap.comp_assoc, hu₀]
    ext ⟨k, hk⟩
    simp [(Submodule.Quotient.mk_eq_zero K).mpr hk])
  have hker : K ≤ LinearMap.ker (t i j hij ∘ₗ u₀) := by
    intro k hk
    simpa using LinearMap.congr_fun hj ⟨k, hk⟩
  refine ⟨j, K.liftQ _ hker ∘ₗ e.toLinearMap, ?_⟩
  have hq : ψ j ∘ₗ K.liftQ _ hker = φ ∘ₗ e.symm.toLinearMap := by
    apply Submodule.linearMap_qext
    rw [LinearMap.comp_assoc, Submodule.liftQ_mkQ, ← LinearMap.comp_assoc,
      show ψ j ∘ₗ t i j hij = ψ i from LinearMap.ext (hψ _ _ _), hu₀]
    rfl
  rw [← LinearMap.comp_assoc, hq]
  ext m
  simp

end Cocone

section Descent

universe u v w

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {B₀ : Type u} [CommRing B₀]
  (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra B₀ (B i)]
  (τ : ∀ i j, i ≤ j → B i →ₐ[B₀] B j) [DirectedSystem B (fun i j h => τ i j h)]
  (Bω : Type u) [CommRing Bω] [Algebra B₀ Bω] (g : ∀ i, B i →ₐ[B₀] Bω)
  (hg : ∀ i j (h : i ≤ j), (g j).comp (τ i j h) = g i)
  (hsurj : ∀ b : Bω, ∃ i x, g i x = b)
  (hzero : ∀ i (x : B i), g i x = 0 → ∃ (j : ι) (h : i ≤ j), τ i j h x = 0)
  (P Q : Type*) [AddCommGroup P] [Module B₀ P] [AddCommGroup Q] [Module B₀ Q]

omit [IsDirectedOrder ι] [Nonempty ι] in
theorem directedSystem_linear : DirectedSystem B (fun i j h => (τ i j h).toLinearMap) :=
  ⟨fun _ x => DirectedSystem.map_self (f := fun i j h => ⇑(τ i j h)) x,
    fun _ _ _ h₁ h₂ x => DirectedSystem.map_map (f := fun i j h => ⇑(τ i j h)) h₁ h₂ x⟩

omit [IsDirectedOrder ι] [Nonempty ι] in
theorem rTensor_self (i : ι) {M : Type*} [AddCommGroup M] [Module B₀ M] (z : B i ⊗[B₀] M) :
    (τ i i le_rfl).toLinearMap.rTensor M z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c q =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    congr 1
    exact DirectedSystem.map_self (f := fun i j h => ⇑(τ i j h)) c

omit [DirectedSystem B (fun i j h => τ i j h)] [IsDirectedOrder ι] [Nonempty ι] in
include hg in
theorem coconeLinearMap_comp_transition (k l : ι) (h : k ≤ l) :
    (g l).toLinearMap ∘ₗ (τ k l h).toLinearMap = (g k).toLinearMap :=
  LinearMap.ext fun x => by simpa using DFunLike.congr_fun (hg k l h) x

omit [DirectedSystem B (fun i j h => τ i j h)] [IsDirectedOrder ι] [Nonempty ι] in
include hg in
theorem coconeLinearMap_transition_apply : ∀ k l (h : k ≤ l) (x : B k),
    (g l).toLinearMap ((τ k l h).toLinearMap x) = (g k).toLinearMap x :=
  fun k l h x => by simpa using DFunLike.congr_fun (hg k l h) x

omit [DirectedSystem B (fun i j h => τ i j h)] [IsDirectedOrder ι] [Nonempty ι] in
include hg in
theorem cocone_rTensor_transition (Q : Type*) [AddCommGroup Q] [Module B₀ Q] : ∀ k l (h : k ≤ l) (x : B k ⊗[B₀] Q),
    (g l).toLinearMap.rTensor Q ((τ k l h).toLinearMap.rTensor Q x) = (g k).toLinearMap.rTensor Q x := by
  intro k l h x
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, coconeLinearMap_comp_transition B τ Bω g hg]

include hg hsurj in
omit [DirectedSystem B (fun i j h => τ i j h)] in
theorem cocone_rTensor_jointly_surjective (Q : Type*) [AddCommGroup Q] [Module B₀ Q] :
    ∀ z : Bω ⊗[B₀] Q, ∃ (i : ι) (x : B i ⊗[B₀] Q), (g i).toLinearMap.rTensor Q x = z :=
  cocone_rTensor_surj (fun k l h => (τ k l h).toLinearMap) (fun k => (g k).toLinearMap)
    (coconeLinearMap_transition_apply B τ Bω g hg) hsurj Q

include hg hsurj hzero in
theorem exists_transition_rTensor_eq_zero (Q : Type*) [AddCommGroup Q] [Module B₀ Q] :
    ∀ (i : ι) (x : B i ⊗[B₀] Q), (g i).toLinearMap.rTensor Q x = 0 →
      ∃ (j : ι) (h : i ≤ j), (τ i j h).toLinearMap.rTensor Q x = 0 :=
  have := directedSystem_linear B τ
  cocone_rTensor_zero (fun k l h => (τ k l h).toLinearMap) (fun k => (g k).toLinearMap)
    (coconeLinearMap_transition_apply B τ Bω g hg) hsurj hzero Q

include hg hsurj hzero in

theorem hom_inj [Module.Finite B₀ P] (i : ι) (φ φ' : B i ⊗[B₀] P →ₗ[B i] B i ⊗[B₀] Q)
    (h : (g i).toLinearMap.rTensor Q ∘ₗ φ.restrictScalars B₀ =
      (g i).toLinearMap.rTensor Q ∘ₗ φ'.restrictScalars B₀) :
    ∃ (j : ι) (h : i ≤ j),
      (τ i j h).toLinearMap.rTensor Q ∘ₗ φ.restrictScalars B₀ =
        (τ i j h).toLinearMap.rTensor Q ∘ₗ φ'.restrictScalars B₀ := by
  have := directedSystem_linear B τ
  let u : P →ₗ[B₀] B i ⊗[B₀] Q := φ.restrictScalars B₀ ∘ₗ TensorProduct.mk B₀ (B i) P 1
  let u' : P →ₗ[B₀] B i ⊗[B₀] Q := φ'.restrictScalars B₀ ∘ₗ TensorProduct.mk B₀ (B i) P 1
  obtain ⟨j, hij, hj⟩ := exists_comp_eq_of_finite (G := fun k => B k ⊗[B₀] Q)
    (fun k l h => (τ k l h).toLinearMap.rTensor Q) (fun k => (g k).toLinearMap.rTensor Q)
    (exists_transition_rTensor_eq_zero B τ Bω g hg hsurj hzero Q) u u' (by simp only [u, u', ← LinearMap.comp_assoc, h])
  refine ⟨j, hij, ?_⟩
  apply TensorProduct.ext'
  intro b p
  rw [rTensor_comp_apply_tmul, rTensor_comp_apply_tmul]
  congr 1
  exact LinearMap.congr_fun hj p

include hg hsurj hzero in

theorem hom_surj [Module.FinitePresentation B₀ P] (φ : Bω ⊗[B₀] P →ₗ[Bω] Bω ⊗[B₀] Q) :
    ∃ (i : ι) (φᵢ : B i ⊗[B₀] P →ₗ[B i] B i ⊗[B₀] Q),
      φ.restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor P =
        (g i).toLinearMap.rTensor Q ∘ₗ φᵢ.restrictScalars B₀ := by
  have := directedSystem_linear B τ
  let w : P →ₗ[B₀] Bω ⊗[B₀] Q := φ.restrictScalars B₀ ∘ₗ TensorProduct.mk B₀ Bω P 1
  obtain ⟨i, u, hu⟩ := exists_factor_of_finitePresentation (G := fun k => B k ⊗[B₀] Q)
    (fun k l h => (τ k l h).toLinearMap.rTensor Q) (fun k => (g k).toLinearMap.rTensor Q)
    (cocone_rTensor_transition B τ Bω g hg Q) (cocone_rTensor_jointly_surjective B τ Bω g hg hsurj Q) (exists_transition_rTensor_eq_zero B τ Bω g hg hsurj hzero Q) w
  refine ⟨i, u.liftBaseChange (B i), ?_⟩
  apply TensorProduct.ext'
  intro b p
  rw [comp_rTensor_apply_tmul, rTensor_comp_apply_tmul, LinearMap.liftBaseChange_tmul, one_smul]
  congr 1
  exact (LinearMap.congr_fun hu p).symm

include hg hsurj hzero in

theorem iso_desc [Module.FinitePresentation B₀ P] [Module.FinitePresentation B₀ Q]
    (e : Bω ⊗[B₀] P ≃ₗ[Bω] Bω ⊗[B₀] Q) :
    ∃ (i : ι) (eᵢ : B i ⊗[B₀] P ≃ₗ[B i] B i ⊗[B₀] Q),
      (e : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor P =
        (g i).toLinearMap.rTensor Q ∘ₗ (eᵢ : _ →ₗ[B i] _).restrictScalars B₀ := by
  have := directedSystem_linear B τ
  have τcomp : ∀ (a b c : ι) (hab : a ≤ b) (hbc : b ≤ c),
      (τ b c hbc).toLinearMap ∘ₗ (τ a b hab).toLinearMap = (τ a c (hab.trans hbc)).toLinearMap :=
    fun a b c hab hbc => LinearMap.ext fun x =>
      DirectedSystem.map_map (f := fun i j h => ⇑(τ i j h)) hab hbc x

  obtain ⟨i₁, u₁, hu₁⟩ := exists_factor_of_finitePresentation (G := fun k => B k ⊗[B₀] Q)
    (fun k l h => (τ k l h).toLinearMap.rTensor Q) (fun k => (g k).toLinearMap.rTensor Q)
    (cocone_rTensor_transition B τ Bω g hg Q) (cocone_rTensor_jointly_surjective B τ Bω g hg hsurj Q) (exists_transition_rTensor_eq_zero B τ Bω g hg hsurj hzero Q)
    ((e : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ TensorProduct.mk B₀ Bω P 1)
  obtain ⟨i₂, u₂, hu₂⟩ := exists_factor_of_finitePresentation (G := fun k => B k ⊗[B₀] P)
    (fun k l h => (τ k l h).toLinearMap.rTensor P) (fun k => (g k).toLinearMap.rTensor P)
    (cocone_rTensor_transition B τ Bω g hg P) (cocone_rTensor_jointly_surjective B τ Bω g hg hsurj P) (exists_transition_rTensor_eq_zero B τ Bω g hg hsurj hzero P)
    ((e.symm : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ TensorProduct.mk B₀ Bω Q 1)
  obtain ⟨i, h₁, h₂⟩ := exists_ge_ge i₁ i₂
  let u : P →ₗ[B₀] B i ⊗[B₀] Q := (τ i₁ i h₁).toLinearMap.rTensor Q ∘ₗ u₁
  let u' : Q →ₗ[B₀] B i ⊗[B₀] P := (τ i₂ i h₂).toLinearMap.rTensor P ∘ₗ u₂
  have hu : ∀ p, (g i).toLinearMap.rTensor Q (u p) = e (1 ⊗ₜ p) := fun p => by
    simp only [u, LinearMap.comp_apply, cocone_rTensor_transition B τ Bω g hg Q]
    exact LinearMap.congr_fun hu₁ p
  have hu' : ∀ q, (g i).toLinearMap.rTensor P (u' q) = e.symm (1 ⊗ₜ q) := fun q => by
    simp only [u', LinearMap.comp_apply, cocone_rTensor_transition B τ Bω g hg P]
    exact LinearMap.congr_fun hu₂ q

  let ψ : ∀ k, i ≤ k → (B k ⊗[B₀] P →ₗ[B k] B k ⊗[B₀] Q) := fun k hk =>
    ((τ i k hk).toLinearMap.rTensor Q ∘ₗ u).liftBaseChange (B k)
  let ψ' : ∀ k, i ≤ k → (B k ⊗[B₀] Q →ₗ[B k] B k ⊗[B₀] P) := fun k hk =>
    ((τ i k hk).toLinearMap.rTensor P ∘ₗ u').liftBaseChange (B k)

  have K1 : ∀ k (hk : i ≤ k) (z : B i ⊗[B₀] Q),
      ψ' k hk ((τ i k hk).toLinearMap.rTensor Q z) =
        (τ i k hk).toLinearMap.rTensor P (ψ' i le_rfl z) := by
    intro k hk z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c q =>
      simp only [ψ', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        LinearMap.liftBaseChange_tmul, rTensor_algHom_smul, LinearMap.comp_apply, rTensor_self B τ i]
  have K1' : ∀ k (hk : i ≤ k) (z : B i ⊗[B₀] P),
      ψ k hk ((τ i k hk).toLinearMap.rTensor P z) =
        (τ i k hk).toLinearMap.rTensor Q (ψ i le_rfl z) := by
    intro k hk z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c q =>
      simp only [ψ, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        LinearMap.liftBaseChange_tmul, rTensor_algHom_smul, LinearMap.comp_apply, rTensor_self B τ i]

  have sq : (g i).toLinearMap.rTensor Q ∘ₗ (ψ i le_rfl).restrictScalars B₀ =
      (e : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor P := by
    apply TensorProduct.ext'
    intro b p
    rw [rTensor_comp_apply_tmul, comp_rTensor_apply_tmul]
    congr 1
    simp only [ψ, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, rTensor_self B τ i]
    exact hu p
  have sq' : (g i).toLinearMap.rTensor P ∘ₗ (ψ' i le_rfl).restrictScalars B₀ =
      (e.symm : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor Q := by
    apply TensorProduct.ext'
    intro b q
    rw [rTensor_comp_apply_tmul, comp_rTensor_apply_tmul]
    congr 1
    simp only [ψ', LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, rTensor_self B τ i]
    exact hu' q

  obtain ⟨j₁, hij₁, E₁⟩ := hom_inj B τ Bω g hg hsurj hzero P P i (ψ' i le_rfl ∘ₗ ψ i le_rfl)
    LinearMap.id (by
      rw [LinearMap.restrictScalars_comp, ← LinearMap.comp_assoc, sq', LinearMap.comp_assoc, sq,
        ← LinearMap.comp_assoc]
      ext x
      simp)
  obtain ⟨j₂, hij₂, E₂⟩ := hom_inj B τ Bω g hg hsurj hzero Q Q i (ψ i le_rfl ∘ₗ ψ' i le_rfl)
    LinearMap.id (by
      rw [LinearMap.restrictScalars_comp, ← LinearMap.comp_assoc, sq, LinearMap.comp_assoc, sq',
        ← LinearMap.comp_assoc]
      ext x
      simp)
  obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge j₁ j₂
  have hik : i ≤ k := hij₁.trans hk₁

  have inv₁ : ψ' k hik ∘ₗ ψ k hik = LinearMap.id := by
    apply ext_one_tmul
    intro p
    have step : ψ k hik (1 ⊗ₜ p) = (τ i k hik).toLinearMap.rTensor Q (ψ i le_rfl (1 ⊗ₜ p)) := by
      rw [← K1', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    rw [LinearMap.comp_apply, step, K1, ← τcomp i j₁ k hij₁ hk₁, LinearMap.rTensor_comp,
      LinearMap.comp_apply]
    have := LinearMap.congr_fun E₁ (1 ⊗ₜ p)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.id_apply] at this
    rw [this]
    simp [LinearMap.rTensor_tmul]
  have inv₂ : ψ k hik ∘ₗ ψ' k hik = LinearMap.id := by
    apply ext_one_tmul
    intro q
    have step : ψ' k hik (1 ⊗ₜ q) = (τ i k hik).toLinearMap.rTensor P (ψ' i le_rfl (1 ⊗ₜ q)) := by
      rw [← K1, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    rw [LinearMap.comp_apply, step, K1', ← τcomp i j₂ k hij₂ hk₂, LinearMap.rTensor_comp,
      LinearMap.comp_apply]
    have := LinearMap.congr_fun E₂ (1 ⊗ₜ q)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.id_apply] at this
    rw [this]
    simp [LinearMap.rTensor_tmul]
  refine ⟨k, LinearEquiv.ofLinear (ψ k hik) (ψ' k hik) inv₂ inv₁, ?_⟩

  apply TensorProduct.ext'
  intro b p
  rw [comp_rTensor_apply_tmul, rTensor_comp_apply_tmul]
  congr 1
  change e (1 ⊗ₜ p) = (g k).toLinearMap.rTensor Q (ψ k hik (1 ⊗ₜ p))
  simp only [ψ, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, cocone_rTensor_transition B τ Bω g hg Q]
  exact (hu p).symm

omit [DirectedSystem B (fun i j h => τ i j h)] in
include hg hsurj in

theorem obj (Y : Type w) [AddCommGroup Y] [Module Bω Y] [Module.FinitePresentation Bω Y] :
    ∃ (i : ι) (Pᵢ : Type u) (_ : AddCommGroup Pᵢ) (_ : Module (B i) Pᵢ),
      Module.FinitePresentation (B i) Pᵢ ∧
      Nonempty (letI := (g i).toRingHom.toAlgebra; Bω ⊗[B i] Pᵢ ≃ₗ[Bω] Y) := by
  classical
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin Bω Y
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  choose i₀ x₀ hx₀ using fun a : Fin m × Fin n => hsurj (v a.1 a.2)
  obtain ⟨i, hi⟩ := Finset.exists_le (Finset.univ.image i₀)
  have hle : ∀ a, i₀ a ≤ i := fun a => hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  let y : Fin m → (Fin n → B i) := fun a k => τ (i₀ (a, k)) i (hle _) (x₀ (a, k))
  have hy : ∀ a k, g i (y a k) = v a k := fun a k => by
    simp only [y]
    rw [← AlgHom.comp_apply, hg]
    exact hx₀ (a, k)
  let Kᵢ : Submodule (B i) (Fin n → B i) := Submodule.span (B i) (Set.range y)
  letI : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  have halg : ∀ b : B i, algebraMap (B i) Bω b = g i b := fun b => rfl
  refine ⟨i, (Fin n → B i) ⧸ Kᵢ, inferInstance, inferInstance, ?_, ⟨?_⟩⟩
  · exact Module.finitePresentation_of_surjective Kᵢ.mkQ (Submodule.mkQ_surjective Kᵢ)
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span (Set.finite_range y))
  · let π := TensorProduct.piScalarRight (B i) Bω Bω (Fin n)
    refine TensorProduct.AlgebraTensorModule.tensorQuotientEquiv Bω (B i) Bω Kᵢ ≪≫ₗ
      Submodule.Quotient.equiv _ K π ?_ ≪≫ₗ e.symm
    apply le_antisymm
    · rintro _ ⟨x, ⟨w, rfl⟩, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂
      | tmul b k =>
        obtain ⟨k, hk⟩ := k
        simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
          Submodule.subtype_apply, LinearEquiv.coe_coe, π, TensorProduct.piScalarRight_apply,
          TensorProduct.piScalarRightHom_tmul]
        induction hk using Submodule.span_induction generalizing b with
        | mem z hz =>
          obtain ⟨a, rfl⟩ := hz
          have : (fun j => y a j • b) = b • v a := by
            funext j
            simp [Algebra.smul_def, halg, hy, mul_comm]
          rw [this, ← hv]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        | zero =>
          simp only [Pi.zero_apply, zero_smul]
          exact zero_mem K
        | add z₁ z₂ _ _ h₁ h₂ =>
          have : (fun j => (z₁ + z₂) j • b) = (fun j => z₁ j • b) + (fun j => z₂ j • b) := by
            funext j
            simp [add_smul]
          rw [this]
          exact add_mem (h₁ b) (h₂ b)
        | smul c z _ hz =>
          have : (fun j => (c • z) j • b) = fun j => z j • (c • b) := by
            funext j
            simp [mul_comm c, mul_smul]
          rw [this]
          exact hz _
    · rw [← hv, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨(1 : Bω) ⊗ₜ y a, ⟨(1 : Bω) ⊗ₜ ⟨y a, Submodule.subset_span ⟨a, rfl⟩⟩, rfl⟩, ?_⟩
      simp only [LinearEquiv.coe_coe, π, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul]
      funext j
      simp [Algebra.smul_def, halg, hy]

omit [Nonempty ι] in
include hg hsurj hzero in

theorem iso_desc_stage {i : ι} (M N : Type*) [AddCommGroup M] [Module (B i) M]
    [Module.FinitePresentation (B i) M] [AddCommGroup N] [Module (B i) N]
    [Module.FinitePresentation (B i) N]
    (e : letI := (g i).toRingHom.toAlgebra; Bω ⊗[B i] M ≃ₗ[Bω] Bω ⊗[B i] N) :
    ∃ (j : ι) (hij : i ≤ j),
      Nonempty (letI := (τ i j hij).toRingHom.toAlgebra; B j ⊗[B i] M ≃ₗ[B j] B j ⊗[B i] N) := by
  letI algω : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  let ι' := {j : ι // i ≤ j}
  letI : Nonempty ι' := ⟨⟨i, le_rfl⟩⟩
  haveI : IsDirectedOrder ι' := ⟨fun a b => by
    obtain ⟨k, h1, h2⟩ := exists_ge_ge a.1 b.1
    exact ⟨⟨k, a.2.trans h1⟩, h1, h2⟩⟩
  let B' : ι' → Type u := fun j => B j.1
  letI algj : ∀ j : ι', Algebra (B i) (B' j) := fun j => (τ i j.1 j.2).toRingHom.toAlgebra
  let τ' : ∀ j k : ι', j ≤ k → B' j →ₐ[B i] B' k := fun j k h =>
    { (τ j.1 k.1 h).toRingHom with
      commutes' := fun b => by
        change τ j.1 k.1 h (τ i j.1 j.2 b) = τ i k.1 k.2 b
        exact DirectedSystem.map_map (f := fun i j h => ⇑(τ i j h)) j.2 h b }
  haveI : DirectedSystem B' (fun j k h => τ' j k h) :=
    ⟨fun j x => DirectedSystem.map_self (f := fun i j h => ⇑(τ i j h)) x,
     fun a b c h1 h2 x => DirectedSystem.map_map (f := fun i j h => ⇑(τ i j h)) h1 h2 x⟩
  let g' : ∀ j : ι', B' j →ₐ[B i] Bω := fun j =>
    { (g j.1).toRingHom with
      commutes' := fun b => by
        change g j.1 (τ i j.1 j.2 b) = g i b
        rw [← AlgHom.comp_apply, hg] }
  have hg' : ∀ j k (h : j ≤ k), (g' k).comp (τ' j k h) = g' j := fun j k h =>
    AlgHom.ext fun x => by
      change g k.1 (τ j.1 k.1 h x) = g j.1 x
      rw [← AlgHom.comp_apply, hg]
  have hsurj' : ∀ b : Bω, ∃ j x, g' j x = b := fun b => by
    obtain ⟨i₁, x, rfl⟩ := hsurj b
    obtain ⟨k, h1, h2⟩ := exists_ge_ge i i₁
    refine ⟨⟨k, h1⟩, τ i₁ k h2 x, ?_⟩
    change g k (τ i₁ k h2 x) = g i₁ x
    rw [← AlgHom.comp_apply, hg]
  have hzero' : ∀ j (x : B' j), g' j x = 0 → ∃ (k : ι') (h : j ≤ k), τ' j k h x = 0 :=
    fun j x hx => by
      obtain ⟨k, hjk, hk⟩ := hzero j.1 x hx
      exact ⟨⟨k, j.2.trans hjk⟩, hjk, hk⟩
  obtain ⟨j, eⱼ, -⟩ := iso_desc B' τ' Bω g' hg' hsurj' hzero' M N e
  exact ⟨j.1, j.2, ⟨eⱼ⟩⟩

include hg hsurj hzero in

theorem inv_desc [Module.FinitePresentation B₀ P] [Module.Invertible Bω (Bω ⊗[B₀] P)] :
    ∃ i : ι, Module.Invertible (B i) (B i ⊗[B₀] P) := by
  haveI : Module.FinitePresentation Bω (Module.Dual Bω (Bω ⊗[B₀] P)) :=
    Module.finitePresentation_of_projective _ _
  obtain ⟨i, D, _, _, hD, ⟨eD⟩⟩ := obj B τ Bω g hg hsurj (Module.Dual Bω (Bω ⊗[B₀] P))
  letI algω : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  haveI : IsScalarTower B₀ (B i) Bω := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap B₀ Bω x = g i (algebraMap B₀ (B i) x)
    simp
  haveI := hD
  haveI := finitePresentation_tensorProduct (R := B i) (B i ⊗[B₀] P) D
  let e1 := TensorProduct.AlgebraTensorModule.distribBaseChange (B i) Bω (B i ⊗[B₀] P) D
  let e2 : Bω ⊗[B i] (B i ⊗[B₀] P) ≃ₗ[Bω] Bω ⊗[B₀] P :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange B₀ (B i) Bω Bω P
  let e3 : (Bω ⊗[B₀] P) ⊗[Bω] Module.Dual Bω (Bω ⊗[B₀] P) ≃ₗ[Bω] Bω :=
    TensorProduct.comm _ _ _ ≪≫ₗ Module.Invertible.linearEquiv Bω _
  let e4 : Bω ≃ₗ[Bω] Bω ⊗[B i] B i := (TensorProduct.AlgebraTensorModule.rid (B i) Bω Bω).symm
  let e : Bω ⊗[B i] ((B i ⊗[B₀] P) ⊗[B i] D) ≃ₗ[Bω] Bω ⊗[B i] B i :=
    e1 ≪≫ₗ TensorProduct.congr e2 eD ≪≫ₗ e3 ≪≫ₗ e4
  obtain ⟨j, hij, ⟨eⱼ⟩⟩ := iso_desc_stage B τ Bω g hg hsurj hzero ((B i ⊗[B₀] P) ⊗[B i] D) (B i) e
  letI algj : Algebra (B i) (B j) := (τ i j hij).toRingHom.toAlgebra
  haveI : IsScalarTower B₀ (B i) (B j) := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap B₀ (B j) x = τ i j hij (algebraMap B₀ (B i) x)
    simp
  let f : (B j ⊗[B₀] P) ⊗[B j] (B j ⊗[B i] D) ≃ₗ[B j] B j :=
    (TensorProduct.congr
        (TensorProduct.AlgebraTensorModule.cancelBaseChange B₀ (B i) (B j) (B j) P)
        (LinearEquiv.refl (B j) _)).symm ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange (B i) (B j) (B i ⊗[B₀] P) D).symm ≪≫ₗ
      eⱼ ≪≫ₗ TensorProduct.AlgebraTensorModule.rid (B i) (B j) (B j)
  exact ⟨j, Module.Invertible.left f⟩

end Descent

end DirectLimitFinitePresentation

universe u v w

theorem solution
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {B₀ : Type u} [CommRing B₀]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra B₀ (B i)]
    (τ : ∀ i j, i ≤ j → B i →ₐ[B₀] B j) [DirectedSystem B (fun i j h => τ i j h)]
    (Bω : Type u) [CommRing Bω] [Algebra B₀ Bω] (g : ∀ i, B i →ₐ[B₀] Bω)
    (hg : ∀ i j (h : i ≤ j), (g j).comp (τ i j h) = g i)
    (hsurj : ∀ b : Bω, ∃ i x, g i x = b)
    (hzero : ∀ i (x : B i), g i x = 0 → ∃ (j : ι) (h : i ≤ j), τ i j h x = 0)
    (P Q : Type w) [AddCommGroup P] [Module B₀ P] [AddCommGroup Q] [Module B₀ Q]
    [Module.FinitePresentation B₀ P] [Module.FinitePresentation B₀ Q]
    (e : TensorProduct B₀ Bω P ≃ₗ[Bω] TensorProduct B₀ Bω Q) :
    ∃ (i : ι) (eᵢ : TensorProduct B₀ (B i) P ≃ₗ[B i] TensorProduct B₀ (B i) Q),
      (e : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor P =
        (g i).toLinearMap.rTensor Q ∘ₗ (eᵢ : _ →ₗ[B i] _).restrictScalars B₀ :=
  DirectLimitFinitePresentation.iso_desc B τ Bω g hg hsurj hzero P Q e
end S_Module_IsDirectLimit_exists_linearEquiv_of_finitePresentation
end FermatProofs
end
section

universe u v w
theorem Module.IsDirectLimit.exists_linearEquiv_of_finitePresentation
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {B₀ : Type u} [CommRing B₀]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra B₀ (B i)]
    (τ : ∀ i j, i ≤ j → B i →ₐ[B₀] B j) [DirectedSystem B (fun i j h => τ i j h)]
    (Bω : Type u) [CommRing Bω] [Algebra B₀ Bω] (g : ∀ i, B i →ₐ[B₀] Bω)
    (hg : ∀ i j (h : i ≤ j), (g j).comp (τ i j h) = g i)
    (hsurj : ∀ b : Bω, ∃ i x, g i x = b)
    (hzero : ∀ i (x : B i), g i x = 0 → ∃ (j : ι) (h : i ≤ j), τ i j h x = 0)
    (P Q : Type w) [AddCommGroup P] [Module B₀ P] [AddCommGroup Q] [Module B₀ Q]
    [Module.FinitePresentation B₀ P] [Module.FinitePresentation B₀ Q]
    (e : TensorProduct B₀ Bω P ≃ₗ[Bω] TensorProduct B₀ Bω Q) :
    ∃ (i : ι) (eᵢ : TensorProduct B₀ (B i) P ≃ₗ[B i] TensorProduct B₀ (B i) Q),
      (e : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor P =
        (g i).toLinearMap.rTensor Q ∘ₗ (eᵢ : _ →ₗ[B i] _).restrictScalars B₀ := by p2m_exact_reverting @_root_.FermatProofs.S_Module_IsDirectLimit_exists_linearEquiv_of_finitePresentation.solution
end
section
namespace FermatProofs.RelPicardLimitInjective
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq GoodReductionJacobian.schemeHomOverComp_coe NeronModelInfra.schemeHomOverEquivOverHom_apply GoodReductionJacobian.RelativeGroupLaw.mk.sizeOf_spec NeronModelInfra.schemeHomOverEquivOverHom_symm_apply NeronModelInfra.overHomToSchemeHomOver_coe GoodReductionJacobian.RelativeGroupLaw.mk.injEq NeronModelInfra.overHomToSchemeHomOver_schemeHomOverToOverHom NeronModelInfra.schemeHomOverToOverHom_left NeronModelInfra.schemeHomOverToOverHom_overHomToSchemeHomOver AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u v w

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FermatProofs.RelPicardLimitInjective.AlgebraicGeometry AlgebraicGeometry.RelPicard FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Scheme.Modules.Hom.mapPresheaf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app Scheme.Modules RelPicard.baseChangeSnd Scheme.TwoAffineOpenCover AffineLimit.IsLocallyFinitePresentationInj FGSubalgebra.tensorStage FGSubalgebra.tensorStageMap FGSubalgebra.tensorStageToColimit FGSubalgebra.tensorStageToColimit_comp FGSubalgebra.tensorStageToColimit_surj FGSubalgebra.tensorStageToColimit_zero FGSubalgebra RelPicard.LocallyOfFinitePresentation₂.stageHom Scheme.TwoAffineOpenCover.exists_stage_baseChangeIsos_structureSheaf Scheme.TwoAffineOpenCover.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "baseChangeSnd RigidifiedLineBundle RigidifiedLineBundle.setoid relPicardPresheaf LocallyOfFinitePresentation₂.stageHom"
namespace LocallyOfFinitePresentation₂
p2m_export "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂" "stageHom stageHom_val"
p2m_open "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂ AlgebraicGeometry.RelPicard AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem exists_sectionsOf_linearEquiv_of_iso
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    {L L' : X.Modules} (ψ : L ≅ L') :
    ∃ (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.sectionsOf c L').M0)
      (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.sectionsOf c L').M1)
      (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.sectionsOf c L').M01),
      (∀ m, e01 ((𝒱.sectionsOf c L).r0 m) = (𝒱.sectionsOf c L').r0 (e0 m)) ∧
      (∀ m, e01 ((𝒱.sectionsOf c L).r1 m) = (𝒱.sectionsOf c L').r1 (e1 m)) ∧
      (∀ m, e0 m = (ψ.hom.app 𝒱.U0).hom m) ∧ (∀ m, e1 m = (ψ.hom.app 𝒱.U1).hom m) ∧
      (∀ m, e01 m = (ψ.hom.app (𝒱.U0 ⊓ 𝒱.U1)).hom m) := by

  let eU : ∀ U : X.Opens, Γ(L, U) ≃ₗ[Γ(X, U)] Γ(L', U) := fun U =>
    { toFun := fun m => (ψ.hom.app U).hom m
      invFun := fun m => (ψ.inv.app U).hom m
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r m => Scheme.Modules.Hom.app_smul ψ.hom r m
      left_inv := fun m => by
        change (ψ.hom.app U ≫ ψ.inv.app U).hom m = m
        rw [← Scheme.Modules.Hom.comp_app, ψ.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
      right_inv := fun m => by
        change (ψ.inv.app U ≫ ψ.hom.app U).hom m = m
        rw [← Scheme.Modules.Hom.comp_app, ψ.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl }

  have nat : ∀ {U V : X.Opens} (i : V ⟶ U) (m : Γ(L, U)),
      (ψ.hom.app V).hom (L.presheaf.map i.op m) = L'.presheaf.map i.op ((ψ.hom.app U).hom m) := by
    intro U V i m
    have := congr($((Scheme.Modules.Hom.mapPresheaf ψ.hom).naturality i.op) m)
    simp only [Scheme.Modules.mapPresheaf_app, CategoryTheory.ConcreteCategory.comp_apply] at this
    exact this
  refine ⟨eU 𝒱.U0, eU 𝒱.U1, eU (𝒱.U0 ⊓ 𝒱.U1), ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro m; exact nat (homOfLE inf_le_left) m
  · intro m; exact nat (homOfLE inf_le_right) m

end AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Scheme.Modules.Hom.mapPresheaf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app Scheme.Modules RelPicard.baseChangeSnd Scheme.TwoAffineOpenCover AffineLimit.IsLocallyFinitePresentationInj FGSubalgebra.tensorStage FGSubalgebra.tensorStageMap FGSubalgebra.tensorStageToColimit FGSubalgebra.tensorStageToColimit_comp FGSubalgebra.tensorStageToColimit_surj FGSubalgebra.tensorStageToColimit_zero FGSubalgebra RelPicard.LocallyOfFinitePresentation₂.stageHom Scheme.TwoAffineOpenCover.exists_stage_baseChangeIsos_structureSheaf Scheme.TwoAffineOpenCover.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "baseChangeSnd RigidifiedLineBundle RigidifiedLineBundle.setoid relPicardPresheaf LocallyOfFinitePresentation₂.stageHom"
namespace LocallyOfFinitePresentation₂
p2m_export "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂" "stageHom stageHom_val"
p2m_open "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂ AlgebraicGeometry.RelPicard AlgebraicGeometry"

section ActR

variable (k : Type*) [CommRing k] {Γ : Type*} [CommRing Γ] [Algebra k Γ]
  (A' : Type*) [CommRing A'] [Algebra k A']
  {P : Type*} [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]

noncomputable def actR (s : Γ) : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P :=
  (DistribSMul.toLinearMap k P s).baseChange A'

@[scoped simp] theorem actR_tmul (s : Γ) (a : A') (m : P) :
    actR k A' s (a ⊗ₜ[k] m) = a ⊗ₜ[k] (s • m) := by
  simp [actR, DistribSMul.toLinearMap_apply]

theorem actR_one : actR k A' (1 : Γ) = (LinearMap.id : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P) := by
  ext m; simp

theorem actR_mul (s t : Γ) : actR k A' (P := P) (s * t) = actR k A' s ∘ₗ actR k A' t := by
  ext m; simp [mul_smul]

theorem actR_add (s t : Γ) : actR k A' (P := P) (s + t) = actR k A' s + actR k A' t := by
  ext m; simp [add_smul, tmul_add]

theorem rTensor_actR {A'' : Type*} [CommRing A''] [Algebra k A''] (h : A' →ₐ[k] A'') (s : Γ)
    (x : A' ⊗[k] P) :
    h.toLinearMap.rTensor P (actR k A' s x) = actR k A'' s (h.toLinearMap.rTensor P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp [hx, hy]

theorem rTensor_smul' {A'' : Type*} [CommRing A''] [Algebra k A''] (h : A' →ₐ[k] A'')
    {Q : Type*} [AddCommGroup Q] [Module k Q] (a : A') (x : A' ⊗[k] Q) :
    h.toLinearMap.rTensor Q (a • x) = h a • h.toLinearMap.rTensor Q x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

theorem tmul_eq_smul_one_tmul {Q : Type*} [AddCommGroup Q] [Module k Q] (a : A') (m : Q) :
    a ⊗ₜ[k] m = a • ((1 : A') ⊗ₜ[k] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end ActR

section Intertwines

variable {k : Type*} [CommRing k] {Γ Γ' Γ'' : Type*} [CommRing Γ] [Algebra k Γ] [CommRing Γ'] [Algebra k Γ']
  [CommRing Γ''] [Algebra k Γ'']
  {A' : Type*} [CommRing A'] [Algebra k A']
  {P : Type*} [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]
  {Q : Type*} [AddCommGroup Q] [Module Γ' Q] [Module k Q] [IsScalarTower k Γ' Q]
  {N : Type*} [AddCommGroup N] [Module Γ'' N] [Module k N] [IsScalarTower k Γ'' N]

def Intertwines (σ : Γ → Γ') (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) : Prop :=
  ∀ (s : Γ) (x : A' ⊗[k] P), f (actR k A' s x) = actR k A' (σ s) (f x)

theorem Intertwines.comp {σ : Γ → Γ'} {σ' : Γ' → Γ''} {f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q}
    {g : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] N} (hf : Intertwines σ f) (hg : Intertwines σ' g) :
    Intertwines (σ' ∘ σ) (g ∘ₗ f) := fun s x => by
  simp [LinearMap.comp_apply, hf s x, hg (σ s)]

theorem Intertwines.id : Intertwines (_root_.id : Γ → Γ) (LinearMap.id : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P) :=
  fun _ _ => rfl

theorem Intertwines.symm {e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q} {σ : Γ ≃ Γ'}
    (he : Intertwines σ (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q)) :
    Intertwines σ.symm (e.symm : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] P) := fun s y => by
  apply e.injective
  change e (e.symm (actR k A' s y)) = e (actR k A' (σ.symm s) (e.symm y))
  rw [LinearEquiv.apply_symm_apply]
  have := he (σ.symm s) (e.symm y)
  simp only [LinearEquiv.coe_coe, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  exact this.symm

theorem Intertwines.baseChange (σ : Γ → Γ') (r : P →ₗ[k] Q) (hr : ∀ (s : Γ) (m : P), r (s • m) = σ s • r m) :
    Intertwines σ (r.baseChange A') := fun s x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [hr]
  | add x y hx hy => simp only [map_add, hx, hy]

end Intertwines

section Ext

variable {k : Type*} [CommRing k] {Γ : Type*} [CommRing Γ] [Algebra k Γ]
  {A' : Type*} [CommRing A'] [Algebra k A']
  {P : Type*} [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]
  {N : Type*} [AddCommGroup N] [Module A' N]

theorem linearMap_ext_of_span (F G : A' ⊗[k] P →ₗ[A'] N) (T : Γ → N → N)
    (hF : ∀ (s : Γ) (x : A' ⊗[k] P), F (actR k A' s x) = T s (F x))
    (hG : ∀ (s : Γ) (x : A' ⊗[k] P), G (actR k A' s x) = T s (G x))
    (gens : Set P) (hgens : Submodule.span Γ gens = ⊤)
    (h : ∀ m ∈ gens, F ((1 : A') ⊗ₜ[k] m) = G ((1 : A') ⊗ₜ[k] m)) : F = G := by

  let S : Submodule Γ P :=
    { carrier := {m | F ((1 : A') ⊗ₜ[k] m) = G ((1 : A') ⊗ₜ[k] m)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, tmul_add, map_add] at ha hb ⊢; rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun s m hm => by
        simp only [Set.mem_setOf_eq] at hm ⊢
        rw [← actR_tmul k A', hF, hG, hm] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hgens, Submodule.span_le]; exact h
  have h1 : ∀ m : P, F ((1 : A') ⊗ₜ[k] m) = G ((1 : A') ⊗ₜ[k] m) := fun m => by
    have : m ∈ S := by rw [hS]; trivial
    exact this
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [tmul_eq_smul_one_tmul k A', map_smul, map_smul, h1]
  | add x y hx hy => simp only [map_add, hx, hy]

end Ext

section Push

variable {k : Type*} [CommRing k] {Γ Γ' : Type*} [CommRing Γ] [Algebra k Γ] [CommRing Γ'] [Algebra k Γ']
  {A' A'' : Type*} [CommRing A'] [Algebra k A'] [CommRing A''] [Algebra k A'']
  {P : Type*} [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]
  {Q : Type*} [AddCommGroup Q] [Module Γ' Q] [Module k Q] [IsScalarTower k Γ' Q]
  {N : Type*} [AddCommGroup N] [Module k N]

private noncomputable def _root_.AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.push (h : A' →ₐ[k] A'') (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) :
    A'' ⊗[k] P →ₗ[A''] A'' ⊗[k] Q :=
  LinearMap.liftBaseChange A''
    ((h.toLinearMap.rTensor Q) ∘ₗ (f.restrictScalars k) ∘ₗ (TensorProduct.mk k A' P 1))

p2m_export "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂" "push"
@[scoped simp] theorem push_tmul (h : A' →ₐ[k] A'') (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) (a : A'') (m : P) :
    push h f (a ⊗ₜ[k] m) = a • h.toLinearMap.rTensor Q (f ((1 : A') ⊗ₜ[k] m)) := by
  simp [push, LinearMap.liftBaseChange_tmul]

theorem push_rTensor (h : A' →ₐ[k] A'') (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) (x : A' ⊗[k] P) :
    push h f (h.toLinearMap.rTensor P x) = h.toLinearMap.rTensor Q (f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, push_tmul, ← rTensor_smul' k A' h,
      ← map_smul, ← tmul_eq_smul_one_tmul k A']
  | add x y hx hy => simp only [map_add, hx, hy]

theorem push_id (h : A' →ₐ[k] A'') :
    push h (LinearMap.id : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P) = LinearMap.id := by
  ext m; simp

theorem push_comp (h : A' →ₐ[k] A'') (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q)
    (g : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] N) :
    push h (g ∘ₗ f) = push h g ∘ₗ push h f := by
  ext m
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.coe_restrictScalars, push_tmul, one_smul]
  rw [push_rTensor]

theorem Intertwines.push {σ : Γ → Γ'} (h : A' →ₐ[k] A'') {f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q}
    (hf : Intertwines σ f) : Intertwines σ (push h f) := fun s x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [actR_tmul, push_tmul, push_tmul, ← actR_tmul k A', hf, rTensor_actR, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rTensor_baseChange (h : A' →ₐ[k] A'') {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] (r : M →ₗ[k] M') (x : A' ⊗[k] M) :
    h.toLinearMap.rTensor M' (r.baseChange A' x) = r.baseChange A'' (h.toLinearMap.rTensor M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem push_square (h : A' →ₐ[k] A'') {P' : Type*} [AddCommGroup P'] [Module k P'] {Q' : Type*} [AddCommGroup Q']
    [Module k Q'] (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P') (g : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] Q')
    (r : P →ₗ[k] Q) (r' : P' →ₗ[k] Q') (hsq : ∀ x, g (r.baseChange A' x) = r'.baseChange A' (f x))
    (y : A'' ⊗[k] P) : push h g (r.baseChange A'' y) = r'.baseChange A'' (push h f y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [LinearMap.baseChange_tmul, push_tmul, push_tmul, map_smul, ← rTensor_baseChange, ← hsq,
      LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mem_span_range_of_algEquiv {Γ'' : Type*} [CommRing Γ''] [Algebra A' Γ'']
    (e : A' ⊗[k] Γ ≃ₐ[A'] Γ'') (φ : Γ → Γ'') (he : ∀ s, e ((1 : A') ⊗ₜ[k] s) = φ s) (y : Γ'') :
    y ∈ Submodule.span A' (Set.range φ) := by
  obtain ⟨x, rfl⟩ := e.surjective y
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul a s =>
    rw [tmul_eq_smul_one_tmul k A' a s, map_smul, he]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

noncomputable def pushEquiv (h : A' →ₐ[k] A'') (e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q) :
    A'' ⊗[k] P ≃ₗ[A''] A'' ⊗[k] Q :=
  LinearEquiv.ofLinear (push h (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q))
    (push h (e.symm : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] P))
    (by rw [← push_comp]; simp [push_id])
    (by rw [← push_comp]; simp [push_id])

@[scoped simp] theorem pushEquiv_apply (h : A' →ₐ[k] A'') (e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q) (x : A'' ⊗[k] P) :
    pushEquiv h e x = push h (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) x := rfl

@[scoped simp] theorem pushEquiv_symm_apply (h : A' →ₐ[k] A'') (e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q)
    (x : A'' ⊗[k] Q) :
    (pushEquiv h e).symm x = push h (e.symm : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] P) x := rfl

theorem coe_pushEquiv (h : A' →ₐ[k] A'') (e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q) :
    (pushEquiv h e : A'' ⊗[k] P →ₗ[A''] A'' ⊗[k] Q) = push h (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) := rfl

end Push

section Orient

variable (k : Type*) [CommRing k] (Γ : Type*) [CommRing Γ] [Algebra k Γ]
  (A' : Type*) [CommRing A'] [Algebra k A']
  (P : Type*) [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]

noncomputable def orient : (Γ ⊗[k] A') ⊗[Γ] P ≃ₗ[k] A' ⊗[k] P :=
  ((TensorProduct.comm Γ (Γ ⊗[k] A') P).restrictScalars k) ≪≫ₗ
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange k Γ Γ P A').restrictScalars k) ≪≫ₗ
  (TensorProduct.comm k P A')

@[scoped simp] theorem orient_tmul (γ : Γ) (a : A') (m : P) :
    orient k Γ A' P ((γ ⊗ₜ[k] a) ⊗ₜ[Γ] m) = a ⊗ₜ[k] (γ • m) := by
  simp [orient]

@[scoped simp] theorem orient_symm_tmul (a : A') (m : P) :
    (orient k Γ A' P).symm (a ⊗ₜ[k] m) = ((1 : Γ) ⊗ₜ[k] a) ⊗ₜ[Γ] m := by
  rw [LinearEquiv.symm_apply_eq, orient_tmul, one_smul]

theorem orient_smul (γ : Γ) (a : A') (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    orient k Γ A' P ((γ ⊗ₜ[k] a) • x) = a • actR k A' γ (orient k Γ A' P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul γ' a' =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, orient_tmul,
        orient_tmul, actR_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_smul]
    | add x y hx hy => simp only [smul_add, add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem orient_smul_left (a : A') (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    orient k Γ A' P (((1 : Γ) ⊗ₜ[k] a) • x) = a • orient k Γ A' P x := by
  rw [orient_smul, actR_one, LinearMap.id_apply]

theorem orient_smul_right (γ : Γ) (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    orient k Γ A' P ((γ ⊗ₜ[k] (1 : A')) • x) = actR k A' γ (orient k Γ A' P x) := by
  rw [orient_smul, one_smul]

theorem orient_symm_smul (a : A') (y : A' ⊗[k] P) :
    (orient k Γ A' P).symm (a • y) = ((1 : Γ) ⊗ₜ[k] a) • (orient k Γ A' P).symm y := by
  rw [LinearEquiv.symm_apply_eq, orient_smul_left, LinearEquiv.apply_symm_apply]

theorem orient_symm_actR (γ : Γ) (y : A' ⊗[k] P) :
    (orient k Γ A' P).symm (actR k A' γ y) = (γ ⊗ₜ[k] (1 : A')) • (orient k Γ A' P).symm y := by
  rw [LinearEquiv.symm_apply_eq, orient_smul_right, LinearEquiv.apply_symm_apply]

theorem orient_rTensor_map {A'' : Type*} [CommRing A''] [Algebra k A''] (h : A' →ₐ[k] A'')
    (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    orient k Γ A'' P ((Algebra.TensorProduct.map (AlgHom.id Γ Γ) h).toLinearMap.rTensor P x) =
      h.toLinearMap.rTensor P (orient k Γ A' P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul γ a => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {k Γ A' P}
variable {Q : Type*} [AddCommGroup Q] [Module Γ Q] [Module k Q] [IsScalarTower k Γ Q]

noncomputable def fromOrient (f : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) :
    A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q where
  toFun y := orient k Γ A' Q (f ((orient k Γ A' P).symm y))
  map_add' y y' := by simp
  map_smul' a y := by
    rw [orient_symm_smul, map_smul, orient_smul_left, RingHom.id_apply]

theorem fromOrient_apply (f : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) (y : A' ⊗[k] P) :
    fromOrient f y = orient k Γ A' Q (f ((orient k Γ A' P).symm y)) := rfl

theorem fromOrient_orient (f : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q)
    (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    fromOrient f (orient k Γ A' P x) = orient k Γ A' Q (f x) := by
  rw [fromOrient_apply, LinearEquiv.symm_apply_apply]

theorem intertwines_fromOrient (f : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) :
    Intertwines (_root_.id : Γ → Γ) (fromOrient f) := fun s y => by
  rw [fromOrient_apply, fromOrient_apply, orient_symm_actR, map_smul, orient_smul_right]; rfl

noncomputable def toOrient (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) (hf : Intertwines (_root_.id : Γ → Γ) f) :
    (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q where
  toFun x := (orient k Γ A' Q).symm (f (orient k Γ A' P x))
  map_add' x x' := by simp
  map_smul' b x := by
    rw [RingHom.id_apply]
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul γ a =>
      rw [orient_smul, map_smul, hf, LinearEquiv.symm_apply_eq, orient_smul, LinearEquiv.apply_symm_apply]
      rfl
    | add b b' hb hb' => simp only [add_smul, map_add, hb, hb']

theorem toOrient_apply (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) (hf : Intertwines (_root_.id : Γ → Γ) f)
    (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    toOrient f hf x = (orient k Γ A' Q).symm (f (orient k Γ A' P x)) := rfl

theorem fromOrient_toOrient (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) (hf : Intertwines (_root_.id : Γ → Γ) f) :
    fromOrient (toOrient f hf) = f := by
  refine LinearMap.ext fun y => ?_
  rw [fromOrient_apply, toOrient_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem toOrient_fromOrient (f : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) :
    toOrient (fromOrient f) (intertwines_fromOrient f) = f := by
  refine LinearMap.ext fun x => ?_
  rw [toOrient_apply, fromOrient_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

noncomputable def fromOrientEquiv (e : (Γ ⊗[k] A') ⊗[Γ] P ≃ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) :
    A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q :=
  LinearEquiv.ofLinear (fromOrient (e : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q))
    (fromOrient (e.symm : (Γ ⊗[k] A') ⊗[Γ] Q →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] P))
    (by refine LinearMap.ext fun y => ?_; simp [fromOrient_apply])
    (by refine LinearMap.ext fun y => ?_; simp [fromOrient_apply])

@[scoped simp] theorem coe_fromOrientEquiv (e : (Γ ⊗[k] A') ⊗[Γ] P ≃ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) :
    (fromOrientEquiv e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) =
      fromOrient (e : (Γ ⊗[k] A') ⊗[Γ] P →ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) := rfl

theorem fromOrientEquiv_apply (e : (Γ ⊗[k] A') ⊗[Γ] P ≃ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q) (y : A' ⊗[k] P) :
    fromOrientEquiv e y = orient k Γ A' Q (e ((orient k Γ A' P).symm y)) := rfl

noncomputable def toOrientEquiv (e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q)
    (he : Intertwines (_root_.id : Γ → Γ) (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q)) :
    (Γ ⊗[k] A') ⊗[Γ] P ≃ₗ[Γ ⊗[k] A'] (Γ ⊗[k] A') ⊗[Γ] Q :=
  LinearEquiv.ofLinear (toOrient (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) he)
    (toOrient (e.symm : A' ⊗[k] Q →ₗ[A'] A' ⊗[k] P)
      (by simpa using (Intertwines.symm (σ := Equiv.refl Γ) he)))
    (by refine LinearMap.ext fun y => ?_; simp [toOrient_apply])
    (by refine LinearMap.ext fun y => ?_; simp [toOrient_apply])

theorem toOrientEquiv_apply (e : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] Q)
    (he : Intertwines (_root_.id : Γ → Γ) (e : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q)) (x : (Γ ⊗[k] A') ⊗[Γ] P) :
    toOrientEquiv e he x = (orient k Γ A' Q).symm (e (orient k Γ A' P x)) := rfl

end Orient

section FG

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {N : Type*} [AddCommGroup N] [Module k N]

theorem exists_fg_le_forall_rTensor_inclusion_eq (D : Subalgebra k A) (hD : D.FG)
    {X : Type*} (S : Finset X) (t t' : X → ↥D ⊗[k] N)
    (h : ∀ x ∈ S, D.val.toLinearMap.rTensor N (t x) = D.val.toLinearMap.rTensor N (t' x)) :
    ∃ (D' : Subalgebra k A) (hDD' : D ≤ D'), D'.FG ∧
      ∀ x ∈ S, (Subalgebra.inclusion hDD').toLinearMap.rTensor N (t x) =
        (Subalgebra.inclusion hDD').toLinearMap.rTensor N (t' x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨D, le_rfl, hD, fun x hx => (Finset.notMem_empty x hx).elim⟩
  | insert x₀ S hx₀ ih =>
    obtain ⟨D', hDD', hD', hS⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

    have hval : D'.val.comp (Subalgebra.inclusion hDD') = D.val := by ext; rfl
    have h₀ : D'.val.toLinearMap.rTensor N ((Subalgebra.inclusion hDD').toLinearMap.rTensor N (t x₀)) =
        D'.val.toLinearMap.rTensor N ((Subalgebra.inclusion hDD').toLinearMap.rTensor N (t' x₀)) := by
      simp only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap, hval]
      exact h x₀ (Finset.mem_insert_self x₀ S)
    obtain ⟨D'', hD'D'', hD'', h₀'⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hD' h₀
    refine ⟨D'', hDD'.trans hD'D'', hD'', fun x hx => ?_⟩
    have hincl : (Subalgebra.inclusion hD'D'').comp (Subalgebra.inclusion hDD') =
        Subalgebra.inclusion (hDD'.trans hD'D'') := by ext; rfl
    rw [← hincl, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₀'
    · rw [hS x hx]

end FG

section System

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  (Γ : Type u) [CommRing Γ] [Algebra k Γ]

variable {k A Γ}
variable {P : Type w} [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]
  {Q : Type w} [AddCommGroup Q] [Module Γ Q] [Module k Q] [IsScalarTower k Γ Q]

theorem exists_fg_linearEquiv_of_intertwines [Module.FinitePresentation Γ P] [Module.FinitePresentation Γ Q]
    (e : A ⊗[k] P ≃ₗ[A] A ⊗[k] Q) (he : Intertwines (_root_.id : Γ → Γ) (e : A ⊗[k] P →ₗ[A] A ⊗[k] Q)) :
    ∃ (D : Subalgebra k A) (_ : D.FG) (eD : ↥D ⊗[k] P ≃ₗ[↥D] ↥D ⊗[k] Q),
      Intertwines (_root_.id : Γ → Γ) (eD : ↥D ⊗[k] P →ₗ[↥D] ↥D ⊗[k] Q) ∧
      ∀ x, D.val.toLinearMap.rTensor Q (eD x) = e (D.val.toLinearMap.rTensor P x) := by
  obtain ⟨D, eD', hsq⟩ := Module.IsDirectLimit.exists_linearEquiv_of_finitePresentation
    (FGSubalgebra.tensorStage k A Γ) (FGSubalgebra.tensorStageMap k A Γ) (Γ ⊗[k] A)
    (FGSubalgebra.tensorStageToColimit k A Γ) (FGSubalgebra.tensorStageToColimit_comp k A Γ)
    (FGSubalgebra.tensorStageToColimit_surj k A Γ) (FGSubalgebra.tensorStageToColimit_zero k A Γ) P Q
    (toOrientEquiv e he)
  refine ⟨D.1, D.2, fromOrientEquiv eD', intertwines_fromOrient _, fun y => ?_⟩

  have := LinearMap.congr_fun hsq ((orient k Γ (↥D.1) P).symm y)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    toOrientEquiv_apply] at this

  rw [fromOrientEquiv_apply, ← orient_rTensor_map k Γ (↥D.1) Q D.1.val, ← this, LinearEquiv.apply_symm_apply,
    orient_rTensor_map, LinearEquiv.apply_symm_apply]

end System

section OneChart

variable {k : Type*} [CommRing k] {A' : Type*} [CommRing A'] [Algebra k A']
  {Γ : Type*} [CommRing Γ] [Algebra k Γ] {Γ' : Type*} [CommRing Γ'] [Algebra A' Γ']
  {P : Type*} [AddCommGroup P] [Module Γ P] [Module k P] [IsScalarTower k Γ P]
  {P' : Type*} [AddCommGroup P'] [Module Γ P'] [Module k P'] [IsScalarTower k Γ P']
  {Q : Type*} [AddCommGroup Q] [Module Γ' Q] [Module A' Q] [IsScalarTower A' Γ' Q]
  {Q' : Type*} [AddCommGroup Q'] [Module Γ' Q'] [Module A' Q'] [IsScalarTower A' Γ' Q']

omit [Algebra k A'] in
theorem smul_comm_of_tower (a : A') (t : Γ') (q : Q) : a • t • q = t • a • q := by
  rw [← algebraMap_smul Γ' a (t • q), smul_smul, mul_comm, ← smul_smul, algebraMap_smul]

theorem apply_actR_of_semilinear (φ : Γ → Γ') (β : A' ⊗[k] P ≃ₗ[A'] Q)
    (hs : ∀ (s : Γ) (m : P), β ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β ((1 : A') ⊗ₜ[k] m))
    (s : Γ) (x : A' ⊗[k] P) : β (actR k A' s x) = φ s • β x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [actR_tmul, tmul_eq_smul_one_tmul k A' a (s • m), map_smul, hs, tmul_eq_smul_one_tmul k A' a m,
      map_smul, smul_comm_of_tower]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

theorem symm_apply_smul_of_semilinear (φ : Γ → Γ') (β : A' ⊗[k] P ≃ₗ[A'] Q)
    (hs : ∀ (s : Γ) (m : P), β ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β ((1 : A') ⊗ₜ[k] m))
    (s : Γ) (q : Q) : β.symm (φ s • q) = actR k A' s (β.symm q) := by
  rw [LinearEquiv.symm_apply_eq, apply_actR_of_semilinear φ β hs, LinearEquiv.apply_symm_apply]

noncomputable def conjIn (β : A' ⊗[k] P ≃ₗ[A'] Q) (β' : A' ⊗[k] P' ≃ₗ[A'] Q') (ψ : Q ≃ₗ[Γ'] Q') :
    A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] P' :=
  β ≪≫ₗ ψ.restrictScalars A' ≪≫ₗ β'.symm

theorem conjIn_apply (β : A' ⊗[k] P ≃ₗ[A'] Q) (β' : A' ⊗[k] P' ≃ₗ[A'] Q') (ψ : Q ≃ₗ[Γ'] Q')
    (x : A' ⊗[k] P) : conjIn β β' ψ x = β'.symm (ψ (β x)) := rfl

theorem intertwines_conjIn (φ : Γ → Γ') (β : A' ⊗[k] P ≃ₗ[A'] Q) (β' : A' ⊗[k] P' ≃ₗ[A'] Q')
    (hs : ∀ (s : Γ) (m : P), β ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β ((1 : A') ⊗ₜ[k] m))
    (hs' : ∀ (s : Γ) (m : P'), β' ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β' ((1 : A') ⊗ₜ[k] m))
    (ψ : Q ≃ₗ[Γ'] Q') :
    Intertwines (_root_.id : Γ → Γ) (conjIn β β' ψ : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P') := fun s x => by
  simp only [LinearEquiv.coe_coe, conjIn_apply]
  rw [apply_actR_of_semilinear φ β hs, map_smul, symm_apply_smul_of_semilinear φ β' hs']; rfl

noncomputable def conjOut (φ : Γ → Γ') (hgen : ∀ y : Γ', y ∈ Submodule.span A' (Set.range φ))
    (β : A' ⊗[k] P ≃ₗ[A'] Q) (β' : A' ⊗[k] P' ≃ₗ[A'] Q')
    (hs : ∀ (s : Γ) (m : P), β ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β ((1 : A') ⊗ₜ[k] m))
    (hs' : ∀ (s : Γ) (m : P'), β' ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β' ((1 : A') ⊗ₜ[k] m))
    (f : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] P') (hf : Intertwines (_root_.id : Γ → Γ) (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P')) :
    Q ≃ₗ[Γ'] Q' :=
  let E : Q ≃ₗ[A'] Q' := β.symm ≪≫ₗ f ≪≫ₗ β'
  have hE : ∀ (y : Γ') (q : Q), E (y • q) = y • E q := fun y q => by

    suffices h : Submodule.span A' (Set.range φ) ≤
        { carrier := {y : Γ' | ∀ q : Q, E (y • q) = y • E q}
          add_mem' := fun {a b} ha hb q => by
            simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [add_smul, map_add, ha, hb, add_smul]
          zero_mem' := fun q => by simp
          smul_mem' := fun a y hy q => by
            simp only [Set.mem_setOf_eq] at hy ⊢
            rw [smul_assoc, map_smul, hy, smul_assoc] } from h (hgen y) q
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩ q
    simp only [E, LinearEquiv.trans_apply]
    rw [symm_apply_smul_of_semilinear φ β hs, ← LinearEquiv.coe_coe f, hf, LinearEquiv.coe_coe,
      apply_actR_of_semilinear φ β' hs']
    rfl
  { toFun := E
    invFun := E.symm
    map_add' := fun x y => E.map_add x y
    map_smul' := hE
    left_inv := E.left_inv
    right_inv := E.right_inv }

theorem conjOut_apply (φ : Γ → Γ') (hgen : ∀ y : Γ', y ∈ Submodule.span A' (Set.range φ))
    (β : A' ⊗[k] P ≃ₗ[A'] Q) (β' : A' ⊗[k] P' ≃ₗ[A'] Q')
    (hs : ∀ (s : Γ) (m : P), β ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β ((1 : A') ⊗ₜ[k] m))
    (hs' : ∀ (s : Γ) (m : P'), β' ((1 : A') ⊗ₜ[k] (s • m)) = φ s • β' ((1 : A') ⊗ₜ[k] m))
    (f : A' ⊗[k] P ≃ₗ[A'] A' ⊗[k] P') (hf : Intertwines (_root_.id : Γ → Γ) (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] P'))
    (q : Q) : conjOut φ hgen β β' hs hs' f hf q = β' (f (β.symm q)) := rfl

end OneChart

section TwoChart

open TwoChartCech

variable {k : Type u} [CommRing k] {A' : Type u} [CommRing A'] [Algebra k A']
  {𝒰 : Cover.{u, u} k} {𝒰' : Cover.{u, u} A'}

structure ChartBC (φ0 : 𝒰.A0 → 𝒰'.A0) (φ1 : 𝒰.A1 → 𝒰'.A1) (φ01 : 𝒰.A01 → 𝒰'.A01)
    (S : Sections.{u, u, w} 𝒰) (T : Sections.{u, u, w} 𝒰') where
  β0 : A' ⊗[k] S.M0 ≃ₗ[A'] T.M0
  β1 : A' ⊗[k] S.M1 ≃ₗ[A'] T.M1
  β01 : A' ⊗[k] S.M01 ≃ₗ[A'] T.M01
  hr0 : ∀ x, β01 (S.r0.baseChange A' x) = T.r0 (β0 x)
  hr1 : ∀ x, β01 (S.r1.baseChange A' x) = T.r1 (β1 x)
  hs0 : ∀ (s : 𝒰.A0) (m : S.M0), β0 ((1 : A') ⊗ₜ[k] (s • m)) = φ0 s • β0 ((1 : A') ⊗ₜ[k] m)
  hs1 : ∀ (s : 𝒰.A1) (m : S.M1), β1 ((1 : A') ⊗ₜ[k] (s • m)) = φ1 s • β1 ((1 : A') ⊗ₜ[k] m)
  overlap_one_tmul_smul : ∀ (s : 𝒰.A01) (m : S.M01), β01 ((1 : A') ⊗ₜ[k] (s • m)) = φ01 s • β01 ((1 : A') ⊗ₜ[k] m)

variable {φ0 : 𝒰.A0 → 𝒰'.A0} {φ1 : 𝒰.A1 → 𝒰'.A1} {φ01 : 𝒰.A01 → 𝒰'.A01}
  {S S' : Sections.{u, u, w} 𝒰} {T T' : Sections.{u, u, w} 𝒰'}

theorem ChartBC.exists_intertwines_of_chartIso (β : ChartBC φ0 φ1 φ01 S T) (β' : ChartBC φ0 φ1 φ01 S' T')
    (ψ0 : T.M0 ≃ₗ[𝒰'.A0] T'.M0) (ψ1 : T.M1 ≃ₗ[𝒰'.A1] T'.M1) (ψ01 : T.M01 ≃ₗ[𝒰'.A01] T'.M01)
    (hψ0 : ∀ m, ψ01 (T.r0 m) = T'.r0 (ψ0 m)) (hψ1 : ∀ m, ψ01 (T.r1 m) = T'.r1 (ψ1 m)) :
    ∃ (e0 : A' ⊗[k] S.M0 ≃ₗ[A'] A' ⊗[k] S'.M0) (e1 : A' ⊗[k] S.M1 ≃ₗ[A'] A' ⊗[k] S'.M1)
      (e01 : A' ⊗[k] S.M01 ≃ₗ[A'] A' ⊗[k] S'.M01),
      Intertwines (_root_.id : 𝒰.A0 → 𝒰.A0) (e0 : A' ⊗[k] S.M0 →ₗ[A'] A' ⊗[k] S'.M0) ∧
      Intertwines (_root_.id : 𝒰.A1 → 𝒰.A1) (e1 : A' ⊗[k] S.M1 →ₗ[A'] A' ⊗[k] S'.M1) ∧
      Intertwines (_root_.id : 𝒰.A01 → 𝒰.A01) (e01 : A' ⊗[k] S.M01 →ₗ[A'] A' ⊗[k] S'.M01) ∧
      (∀ x, e01 (S.r0.baseChange A' x) = S'.r0.baseChange A' (e0 x)) ∧
      (∀ x, e01 (S.r1.baseChange A' x) = S'.r1.baseChange A' (e1 x)) := by
  refine ⟨conjIn β.β0 β'.β0 ψ0, conjIn β.β1 β'.β1 ψ1, conjIn β.β01 β'.β01 ψ01,
    intertwines_conjIn φ0 _ _ β.hs0 β'.hs0 ψ0, intertwines_conjIn φ1 _ _ β.hs1 β'.hs1 ψ1,
    intertwines_conjIn φ01 _ _ β.overlap_one_tmul_smul β'.overlap_one_tmul_smul ψ01, fun x => ?_, fun x => ?_⟩
  · rw [conjIn_apply, conjIn_apply, LinearEquiv.symm_apply_eq]
    change ψ01 (β.β01 _) = β'.β01 (S'.r0.baseChange A' (β'.β0.symm (ψ0 (β.β0 x))))
    rw [β.hr0, β'.hr0, LinearEquiv.apply_symm_apply, hψ0]
  · rw [conjIn_apply, conjIn_apply, LinearEquiv.symm_apply_eq]
    change ψ01 (β.β01 _) = β'.β01 (S'.r1.baseChange A' (β'.β1.symm (ψ1 (β.β1 x))))
    rw [β.hr1, β'.hr1, LinearEquiv.apply_symm_apply, hψ1]

theorem ChartBC.exists_chartIso_of_intertwines (β : ChartBC φ0 φ1 φ01 S T) (β' : ChartBC φ0 φ1 φ01 S' T')
    (hgen0 : ∀ y : 𝒰'.A0, y ∈ Submodule.span A' (Set.range φ0))
    (hgen1 : ∀ y : 𝒰'.A1, y ∈ Submodule.span A' (Set.range φ1))
    (hgen01 : ∀ y : 𝒰'.A01, y ∈ Submodule.span A' (Set.range φ01))
    (f0 : A' ⊗[k] S.M0 ≃ₗ[A'] A' ⊗[k] S'.M0) (f1 : A' ⊗[k] S.M1 ≃ₗ[A'] A' ⊗[k] S'.M1)
    (f01 : A' ⊗[k] S.M01 ≃ₗ[A'] A' ⊗[k] S'.M01)
    (hf0 : Intertwines (_root_.id : 𝒰.A0 → 𝒰.A0) (f0 : A' ⊗[k] S.M0 →ₗ[A'] A' ⊗[k] S'.M0))
    (hf1 : Intertwines (_root_.id : 𝒰.A1 → 𝒰.A1) (f1 : A' ⊗[k] S.M1 →ₗ[A'] A' ⊗[k] S'.M1))
    (hf01 : Intertwines (_root_.id : 𝒰.A01 → 𝒰.A01) (f01 : A' ⊗[k] S.M01 →ₗ[A'] A' ⊗[k] S'.M01))
    (hsq0 : ∀ x, f01 (S.r0.baseChange A' x) = S'.r0.baseChange A' (f0 x))
    (hsq1 : ∀ x, f01 (S.r1.baseChange A' x) = S'.r1.baseChange A' (f1 x)) :
    ∃ (E0 : T.M0 ≃ₗ[𝒰'.A0] T'.M0) (E1 : T.M1 ≃ₗ[𝒰'.A1] T'.M1) (E01 : T.M01 ≃ₗ[𝒰'.A01] T'.M01),
      (∀ m, E01 (T.r0 m) = T'.r0 (E0 m)) ∧ (∀ m, E01 (T.r1 m) = T'.r1 (E1 m)) := by
  refine ⟨conjOut φ0 hgen0 β.β0 β'.β0 β.hs0 β'.hs0 f0 hf0, conjOut φ1 hgen1 β.β1 β'.β1 β.hs1 β'.hs1 f1 hf1,
    conjOut φ01 hgen01 β.β01 β'.β01 β.overlap_one_tmul_smul β'.overlap_one_tmul_smul f01 hf01, fun m => ?_, fun m => ?_⟩
  · rw [conjOut_apply, conjOut_apply]
    obtain ⟨x, rfl⟩ := β.β0.surjective m
    rw [← β.hr0, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hsq0, β'.hr0]
  · rw [conjOut_apply, conjOut_apply]
    obtain ⟨x, rfl⟩ := β.β1.surjective m
    rw [← β.hr1, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hsq1, β'.hr1]

end TwoChart

section Descent

open TwoChartCech

variable {k : Type u} [CommRing k]

theorem push_rel {A A' A'' : Type*} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing A'']
    [Algebra k A''] (h : A' →ₐ[k] A'') (v' : A' →ₐ[k] A) (v'' : A'' →ₐ[k] A) (hv : v''.comp h = v')
    {P Q : Type*} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    (f : A' ⊗[k] P →ₗ[A'] A' ⊗[k] Q) (E : A ⊗[k] P →ₗ[A] A ⊗[k] Q)
    (hf : ∀ x, v'.toLinearMap.rTensor Q (f x) = E (v'.toLinearMap.rTensor P x)) (y : A'' ⊗[k] P) :
    v''.toLinearMap.rTensor Q (push h f y) = E (v''.toLinearMap.rTensor P y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [push_tmul, rTensor_smul', ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap, hv,
      hf, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      map_one, tmul_eq_smul_one_tmul k A (v'' a) m, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {A : Type u} [CommRing A] [Algebra k A] {𝒰 : Cover.{u, u} k} {S S' : Sections.{u, u, w} 𝒰}

set_option maxHeartbeats 6400000 in

theorem exists_fg_descent
    [Module.FinitePresentation 𝒰.A0 S.M0] [Module.FinitePresentation 𝒰.A1 S.M1]
    [Module.FinitePresentation 𝒰.A01 S.M01] [Module.FinitePresentation 𝒰.A0 S'.M0]
    [Module.FinitePresentation 𝒰.A1 S'.M1] [Module.FinitePresentation 𝒰.A01 S'.M01]
    (e0 : A ⊗[k] S.M0 ≃ₗ[A] A ⊗[k] S'.M0) (e1 : A ⊗[k] S.M1 ≃ₗ[A] A ⊗[k] S'.M1)
    (e01 : A ⊗[k] S.M01 ≃ₗ[A] A ⊗[k] S'.M01)
    (he0 : Intertwines (_root_.id : 𝒰.A0 → 𝒰.A0) (e0 : A ⊗[k] S.M0 →ₗ[A] A ⊗[k] S'.M0))
    (he1 : Intertwines (_root_.id : 𝒰.A1 → 𝒰.A1) (e1 : A ⊗[k] S.M1 →ₗ[A] A ⊗[k] S'.M1))
    (overlapIso_one_tmul : Intertwines (_root_.id : 𝒰.A01 → 𝒰.A01) (e01 : A ⊗[k] S.M01 →ₗ[A] A ⊗[k] S'.M01))
    (hsq0 : ∀ x, e01 (S.r0.baseChange A x) = S'.r0.baseChange A (e0 x))
    (hsq1 : ∀ x, e01 (S.r1.baseChange A x) = S'.r1.baseChange A (e1 x)) :
    ∃ (D : Subalgebra k A) (_ : D.FG) (f0 : ↥D ⊗[k] S.M0 ≃ₗ[↥D] ↥D ⊗[k] S'.M0)
      (f1 : ↥D ⊗[k] S.M1 ≃ₗ[↥D] ↥D ⊗[k] S'.M1) (f01 : ↥D ⊗[k] S.M01 ≃ₗ[↥D] ↥D ⊗[k] S'.M01),
      Intertwines (_root_.id : 𝒰.A0 → 𝒰.A0) (f0 : ↥D ⊗[k] S.M0 →ₗ[↥D] ↥D ⊗[k] S'.M0) ∧
      Intertwines (_root_.id : 𝒰.A1 → 𝒰.A1) (f1 : ↥D ⊗[k] S.M1 →ₗ[↥D] ↥D ⊗[k] S'.M1) ∧
      Intertwines (_root_.id : 𝒰.A01 → 𝒰.A01) (f01 : ↥D ⊗[k] S.M01 →ₗ[↥D] ↥D ⊗[k] S'.M01) ∧
      (∀ x, f01 (S.r0.baseChange ↥D x) = S'.r0.baseChange ↥D (f0 x)) ∧
      (∀ x, f01 (S.r1.baseChange ↥D x) = S'.r1.baseChange ↥D (f1 x)) := by
  classical

  obtain ⟨D0, hD0, g0, hg0, hg0e⟩ := exists_fg_linearEquiv_of_intertwines e0 he0
  obtain ⟨D1, hD1, g1, hg1, hg1e⟩ := exists_fg_linearEquiv_of_intertwines e1 he1
  obtain ⟨D01, hD01, g01, hg01, hg01e⟩ := exists_fg_linearEquiv_of_intertwines e01 overlapIso_one_tmul

  let D' : Subalgebra k A := D0 ⊔ D1 ⊔ D01
  have hD' : D'.FG := (hD0.sup hD1).sup hD01
  have h0 : D0 ≤ D' := le_sup_left.trans le_sup_left
  have h1 : D1 ≤ D' := le_sup_right.trans le_sup_left
  have h01 : D01 ≤ D' := le_sup_right
  clear_value D'
  let p0 := pushEquiv (P := S.M0) (Q := S'.M0) (Subalgebra.inclusion h0) g0
  let p1 := pushEquiv (P := S.M1) (Q := S'.M1) (Subalgebra.inclusion h1) g1
  let p01 := pushEquiv (P := S.M01) (Q := S'.M01) (Subalgebra.inclusion h01) g01
  have hp0 : Intertwines (_root_.id : 𝒰.A0 → 𝒰.A0) (p0 : ↥D' ⊗[k] S.M0 →ₗ[↥D'] ↥D' ⊗[k] S'.M0) := hg0.push _
  have hp1 : Intertwines (_root_.id : 𝒰.A1 → 𝒰.A1) (p1 : ↥D' ⊗[k] S.M1 →ₗ[↥D'] ↥D' ⊗[k] S'.M1) := hg1.push _
  have hp01 : Intertwines (_root_.id : 𝒰.A01 → 𝒰.A01) (p01 : ↥D' ⊗[k] S.M01 →ₗ[↥D'] ↥D' ⊗[k] S'.M01) :=
    hg01.push _
  have hp0e : ∀ y, D'.val.toLinearMap.rTensor S'.M0 (p0 y) = e0 (D'.val.toLinearMap.rTensor S.M0 y) :=
    push_rel (Subalgebra.inclusion h0) D0.val D'.val (by ext; rfl) _ _ hg0e
  have hp1e : ∀ y, D'.val.toLinearMap.rTensor S'.M1 (p1 y) = e1 (D'.val.toLinearMap.rTensor S.M1 y) :=
    push_rel (Subalgebra.inclusion h1) D1.val D'.val (by ext; rfl) _ _ hg1e
  have hp01e : ∀ y, D'.val.toLinearMap.rTensor S'.M01 (p01 y) = e01 (D'.val.toLinearMap.rTensor S.M01 y) :=
    push_rel (Subalgebra.inclusion h01) D01.val D'.val (by ext; rfl) _ _ hg01e
  clear_value p0 p1 p01
  clear hg0e hg1e hg01e hg0 hg1 hg01

  obtain ⟨G0, hG0⟩ := Module.Finite.fg_top (R := 𝒰.A0) (M := S.M0)
  obtain ⟨G1, hG1⟩ := Module.Finite.fg_top (R := 𝒰.A1) (M := S.M1)

  let t : S.M0 ⊕ S.M1 → ↥D' ⊗[k] S'.M01 :=
    Sum.elim (fun m => p01 (S.r0.baseChange ↥D' ((1 : ↥D') ⊗ₜ[k] m)))
      (fun m => p01 (S.r1.baseChange ↥D' ((1 : ↥D') ⊗ₜ[k] m)))
  let t' : S.M0 ⊕ S.M1 → ↥D' ⊗[k] S'.M01 :=
    Sum.elim (fun m => S'.r0.baseChange ↥D' (p0 ((1 : ↥D') ⊗ₜ[k] m)))
      (fun m => S'.r1.baseChange ↥D' (p1 ((1 : ↥D') ⊗ₜ[k] m)))
  have ht : ∀ x ∈ G0.disjSum G1, D'.val.toLinearMap.rTensor S'.M01 (t x) = D'.val.toLinearMap.rTensor S'.M01 (t' x) := by
    rintro (m | m) -
    · simp only [t, t', Sum.elim_inl]
      rw [hp01e, rTensor_baseChange, hsq0, rTensor_baseChange, hp0e]
    · simp only [t, t', Sum.elim_inr]
      rw [hp01e, rTensor_baseChange, hsq1, rTensor_baseChange, hp1e]
  obtain ⟨D, hD'D, hD, hsep⟩ := exists_fg_le_forall_rTensor_inclusion_eq D' hD' (G0.disjSum G1) t t' ht

  clear ht hp0e hp1e hp01e
  let ι := Subalgebra.inclusion hD'D
  refine ⟨D, hD, pushEquiv ι p0, pushEquiv ι p1, pushEquiv ι p01, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_pushEquiv]; exact hp0.push ι
  · rw [coe_pushEquiv]; exact hp1.push ι
  · rw [coe_pushEquiv]; exact hp01.push ι
  ·
    have key : (pushEquiv ι p01 : ↥D ⊗[k] S.M01 →ₗ[↥D] ↥D ⊗[k] S'.M01) ∘ₗ S.r0.baseChange ↥D =
        S'.r0.baseChange ↥D ∘ₗ (pushEquiv ι p0 : ↥D ⊗[k] S.M0 →ₗ[↥D] ↥D ⊗[k] S'.M0) := by
      refine linearMap_ext_of_span _ _ (fun s => actR k ↥D (𝒰.ρ0 s)) (fun s x => ?_) (fun s x => ?_) ↑G0 hG0
        (fun m hm => ?_)
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, Intertwines.baseChange 𝒰.ρ0 S.r0 S.r0_smul, coe_pushEquiv,
          (hp01.push ι)]
        rfl
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_pushEquiv, (hp0.push ι),
          Intertwines.baseChange 𝒰.ρ0 S'.r0 S'.r0_smul]
        rfl
      · have := hsep (Sum.inl m) (Finset.inl_mem_disjSum.mpr hm)
        simp only [t, t', Sum.elim_inl, LinearMap.baseChange_tmul] at this
        rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_pushEquiv, coe_pushEquiv, LinearMap.baseChange_tmul,
          push_tmul, one_smul, push_tmul, one_smul, ← rTensor_baseChange]
        exact this
    exact fun x => LinearMap.congr_fun key x
  · have key : (pushEquiv ι p01 : ↥D ⊗[k] S.M01 →ₗ[↥D] ↥D ⊗[k] S'.M01) ∘ₗ S.r1.baseChange ↥D =
        S'.r1.baseChange ↥D ∘ₗ (pushEquiv ι p1 : ↥D ⊗[k] S.M1 →ₗ[↥D] ↥D ⊗[k] S'.M1) := by
      refine linearMap_ext_of_span _ _ (fun s => actR k ↥D (𝒰.ρ1 s)) (fun s x => ?_) (fun s x => ?_) ↑G1 hG1
        (fun m hm => ?_)
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, Intertwines.baseChange 𝒰.ρ1 S.r1 S.r1_smul, coe_pushEquiv,
          (hp01.push ι)]
        rfl
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_pushEquiv, (hp1.push ι),
          Intertwines.baseChange 𝒰.ρ1 S'.r1 S'.r1_smul]
        rfl
      · have := hsep (Sum.inr m) (Finset.inr_mem_disjSum.mpr hm)
        simp only [t, t', Sum.elim_inr, LinearMap.baseChange_tmul] at this
        rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_pushEquiv, coe_pushEquiv, LinearMap.baseChange_tmul,
          push_tmul, one_smul, push_tmul, one_smul, ← rTensor_baseChange]
        exact this
    exact fun x => LinearMap.congr_fun key x

end Descent
end AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂
p2m_reactivate "FermatProofs.RelPicardLimitInjective.AlgebraicGeometry FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂"
p2m_reactivate "FermatProofs.RelPicardLimitInjective.AlgebraicGeometry FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard"
p2m_reactivate "FermatProofs.RelPicardLimitInjective.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Scheme.Modules.Hom.mapPresheaf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app Scheme.Modules RelPicard.baseChangeSnd Scheme.TwoAffineOpenCover AffineLimit.IsLocallyFinitePresentationInj FGSubalgebra.tensorStage FGSubalgebra.tensorStageMap FGSubalgebra.tensorStageToColimit FGSubalgebra.tensorStageToColimit_comp FGSubalgebra.tensorStageToColimit_surj FGSubalgebra.tensorStageToColimit_zero FGSubalgebra RelPicard.LocallyOfFinitePresentation₂.stageHom Scheme.TwoAffineOpenCover.exists_stage_baseChangeIsos_structureSheaf Scheme.TwoAffineOpenCover.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "baseChangeSnd RigidifiedLineBundle RigidifiedLineBundle.setoid relPicardPresheaf LocallyOfFinitePresentation₂.stageHom"
namespace LocallyOfFinitePresentation₂
p2m_export "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂" "stageHom stageHom_val"
p2m_open "AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂ AlgebraicGeometry.RelPicard AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover TwoChartCech"

theorem fg_restrictScalars_of_fg {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG) (D : Subalgebra ↥A₀ A) (hD : D.FG) : (D.restrictScalars R).FG := by
  classical
  obtain ⟨t, rfl⟩ := hA₀
  obtain ⟨s, rfl⟩ := hD
  exact ⟨t ∪ s, by rw [Finset.coe_union, Algebra.adjoin_union_eq_adjoin_adjoin]⟩

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 1600000 in

theorem exists_fg_le_nonempty_iso_pullbackAlong
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (A : Type u) [CommRing A] [Algebra R A] (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (M M' : RigidifiedLineBundle c ε (specMap R A₀))
    (h : Nonempty ((M.pullbackAlong (stageHom R A₀.val)).L ≅ (M'.pullbackAlong (stageHom R A₀.val)).L)) :
    ∃ (A₁ : Subalgebra R A) (_ : A₁.FG) (hle : A₀ ≤ A₁),
      Nonempty ((M.pullbackAlong (stageHom R (Subalgebra.inclusion hle))).L ≅
        (M'.pullbackAlong (stageHom R (Subalgebra.inclusion hle))).L) := by
  classical

  obtain ⟨hP0, hF0, -, hP1, hF1, -, hP01, hF01, -⟩ :=
    sectionsOf_isInvertible_projective_finite_finrank (𝒱.pullback c ↥A₀) (Limits.pullback.snd c (specMap R ↥A₀)) M.L M.isInvertible
  obtain ⟨hP0', hF0', -, hP1', hF1', -, hP01', hF01', -⟩ :=
    sectionsOf_isInvertible_projective_finite_finrank (𝒱.pullback c ↥A₀) (Limits.pullback.snd c (specMap R ↥A₀)) M'.L M'.isInvertible
  haveI : Module.FinitePresentation ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A0 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M0 :=
    @Module.finitePresentation_of_projective _ _ _ _ _ hP0 hF0
  haveI : Module.FinitePresentation ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A1 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M1 :=
    @Module.finitePresentation_of_projective _ _ _ _ _ hP1 hF1
  haveI : Module.FinitePresentation ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A01 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M01 :=
    @Module.finitePresentation_of_projective _ _ _ _ _ hP01 hF01
  haveI : Module.FinitePresentation ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A0 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M0 :=
    @Module.finitePresentation_of_projective _ _ _ _ _ hP0' hF0'
  haveI : Module.FinitePresentation ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A1 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M1 :=
    @Module.finitePresentation_of_projective _ _ _ _ _ hP1' hF1'
  haveI : Module.FinitePresentation ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A01 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M01 :=
    @Module.finitePresentation_of_projective _ _ _ _ _ hP01' hF01'

  have hval : IsScalarTower.toAlgHom R ↥A₀ A = A₀.val := AlgHom.ext fun _ => rfl
  obtain ⟨β0, β1, β01, hr0, hr1, -, -, -, hs0, hs1, overlap_one_tmul_smul⟩ :=
    exists_stage_sectionsOf_baseChange_equiv_of_locallyTrivial 𝒱 c ↥A₀ A M.L M.isInvertible.1
  obtain ⟨β0', β1', β01', hr0', hr1', -, -, -, hs0', hs1', hs01'⟩ :=
    exists_stage_sectionsOf_baseChange_equiv_of_locallyTrivial 𝒱 c ↥A₀ A M'.L M'.isInvertible.1
  let φ0 : ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A0 → ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A0 := fun s => show ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A0 from
      ((RelPicard.baseChangeSnd c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).appLE (𝒱.pullback c ↥A₀).U0 (𝒱.pullback c A).U0 (baseChangeSnd_preimage_U0 𝒱 c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).ge).hom s
  let φ1 : ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A1 → ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A1 := fun s => show ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A1 from
      ((RelPicard.baseChangeSnd c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).appLE (𝒱.pullback c ↥A₀).U1 (𝒱.pullback c A).U1 (baseChangeSnd_preimage_U1 𝒱 c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).ge).hom s
  let φ01 : ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A01 → ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A01 := fun s => show ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A01 from
      ((RelPicard.baseChangeSnd c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).appLE ((𝒱.pullback c ↥A₀).U0 ⊓ (𝒱.pullback c ↥A₀).U1) ((𝒱.pullback c A).U0 ⊓ (𝒱.pullback c A).U1) (baseChangeSnd_preimage_inf 𝒱 c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).ge).hom s
  have h' : Nonempty ((M.pullbackAlong (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).L ≅
      (M'.pullbackAlong (stageHom R (IsScalarTower.toAlgHom R ↥A₀ A))).L) := by rw [hval]; exact h
  obtain ⟨ψA⟩ := h'
  obtain ⟨ψ0, ψ1, ψ01, hψ0, hψ1, -, -, -⟩ := exists_sectionsOf_linearEquiv_of_iso (𝒱.pullback c A) (Limits.pullback.snd c (specMap R A)) ψA
  obtain ⟨e0, e1, e01, he0, he1, overlapIso_one_tmul, hsq0, hsq1⟩ :=
    ChartBC.exists_intertwines_of_chartIso (k := ↥A₀) (A' := A) (φ0 := φ0) (φ1 := φ1) (φ01 := φ01)
      (S := ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L)) (S' := ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L))
      ⟨β0, β1, β01, hr0, hr1, hs0, hs1, overlap_one_tmul_smul⟩ ⟨β0', β1', β01', hr0', hr1', hs0', hs1', hs01'⟩ ψ0 ψ1 ψ01 hψ0 hψ1
  clear hψ0 hψ1 ψ0 ψ1 ψ01 ψA hr0 hr1 hs0 hs1 overlap_one_tmul_smul hr0' hr1' hs0' hs1' hs01' β0 β1 β01 β0' β1' β01'

  obtain ⟨D, hD, f0, f1, f01, hf0, hf1, hf01, hfsq0, hfsq1⟩ :=
    exists_fg_descent (k := ↥A₀) (A := A) (S := ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L)) (S' := ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L)) e0 e1 e01 he0 he1 overlapIso_one_tmul hsq0 hsq1
  clear hsq0 hsq1 he0 he1 overlapIso_one_tmul e0 e1 e01

  let A₁ : Subalgebra R A := D.restrictScalars R
  have hle : A₀ ≤ A₁ := fun x hx => D.algebraMap_mem (⟨x, hx⟩ : ↥A₀)
  have hA₁ : A₁.FG := fg_restrictScalars_of_fg A₀ hA₀ D hD
  letI instAlg : Algebra ↥A₀ ↥A₁ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI instIST : IsScalarTower R ↥A₀ ↥A₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htoAlg : IsScalarTower.toAlgHom R ↥A₀ ↥A₁ = Subalgebra.inclusion hle := AlgHom.ext fun _ => rfl

  let j : ↥D →ₐ[↥A₀] ↥A₁ :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hq0 := hf0.push j
  have hq1 := hf1.push j
  have hq01 := hf01.push j
  have hqsq0 := push_square j (f0 : ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M0 →ₗ[↥D] ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M0)
    (f01 : ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M01 →ₗ[↥D] ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M01) ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).r0 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).r0 hfsq0
  have hqsq1 := push_square j (f1 : ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M1 →ₗ[↥D] ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M1)
    (f01 : ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).M01 →ₗ[↥D] ↥D ⊗[↥A₀] ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).M01) ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L).r1 ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L).r1 hfsq1

  obtain ⟨γ0, γ1, γ01, gr0, gr1, -, -, -, gs0, gs1, gs01⟩ :=
    exists_stage_sectionsOf_baseChange_equiv_of_locallyTrivial 𝒱 c ↥A₀ ↥A₁ M.L M.isInvertible.1
  obtain ⟨γ0', γ1', γ01', gr0', gr1', -, -, -, gs0', gs1', gs01'⟩ :=
    exists_stage_sectionsOf_baseChange_equiv_of_locallyTrivial 𝒱 c ↥A₀ ↥A₁ M'.L M'.isInvertible.1
  obtain ⟨ρ0, ρ1, ρ01, hρ0, hρ1, hρ01⟩ := exists_stage_baseChangeIsos_structureSheaf 𝒱 c ↥A₀ ↥A₁
  let φ0₁ : ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A0 → ((𝒱.pullback c ↥A₁).cover (Limits.pullback.snd c (specMap R ↥A₁))).A0 := fun s => show ((𝒱.pullback c ↥A₁).cover (Limits.pullback.snd c (specMap R ↥A₁))).A0 from
      ((RelPicard.baseChangeSnd c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ ↥A₁))).appLE (𝒱.pullback c ↥A₀).U0 (𝒱.pullback c ↥A₁).U0 (baseChangeSnd_preimage_U0 𝒱 c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ ↥A₁))).ge).hom s
  let φ1₁ : ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A1 → ((𝒱.pullback c ↥A₁).cover (Limits.pullback.snd c (specMap R ↥A₁))).A1 := fun s => show ((𝒱.pullback c ↥A₁).cover (Limits.pullback.snd c (specMap R ↥A₁))).A1 from
      ((RelPicard.baseChangeSnd c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ ↥A₁))).appLE (𝒱.pullback c ↥A₀).U1 (𝒱.pullback c ↥A₁).U1 (baseChangeSnd_preimage_U1 𝒱 c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ ↥A₁))).ge).hom s
  let φ01₁ : ((𝒱.pullback c ↥A₀).cover (Limits.pullback.snd c (specMap R ↥A₀))).A01 → ((𝒱.pullback c ↥A₁).cover (Limits.pullback.snd c (specMap R ↥A₁))).A01 := fun s => show ((𝒱.pullback c ↥A₁).cover (Limits.pullback.snd c (specMap R ↥A₁))).A01 from
      ((RelPicard.baseChangeSnd c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ ↥A₁))).appLE ((𝒱.pullback c ↥A₀).U0 ⊓ (𝒱.pullback c ↥A₀).U1) ((𝒱.pullback c ↥A₁).U0 ⊓ (𝒱.pullback c ↥A₁).U1) (baseChangeSnd_preimage_inf 𝒱 c (stageHom R (IsScalarTower.toAlgHom R ↥A₀ ↥A₁))).ge).hom s
  obtain ⟨E0, E1, E01, hE0, hE1⟩ :=
    ChartBC.exists_chartIso_of_intertwines (k := ↥A₀) (A' := ↥A₁) (φ0 := φ0₁) (φ1 := φ1₁) (φ01 := φ01₁)
      (S := ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M.L)) (S' := ((𝒱.pullback c ↥A₀).sectionsOf (Limits.pullback.snd c (specMap R ↥A₀)) M'.L))
      ⟨γ0, γ1, γ01, gr0, gr1, gs0, gs1, gs01⟩ ⟨γ0', γ1', γ01', gr0', gr1', gs0', gs1', gs01'⟩
      (mem_span_range_of_algEquiv ρ0 φ0₁ hρ0) (mem_span_range_of_algEquiv ρ1 φ1₁ hρ1)
      (mem_span_range_of_algEquiv ρ01 φ01₁ hρ01)
      (pushEquiv j f0) (pushEquiv j f1) (pushEquiv j f01) hq0 hq1 hq01 hqsq0 hqsq1
  refine ⟨A₁, hA₁, hle, ?_⟩
  rw [← htoAlg]
  exact nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible (𝒱.pullback c ↥A₁) (Limits.pullback.snd c (specMap R ↥A₁)) _ _
    (M.isInvertible.pullback _) (M'.isInvertible.pullback _) E0 E1 E01 hE0 hE1

end AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂
p2m_reactivate "FermatProofs.RelPicardLimitInjective.AlgebraicGeometry FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂"
p2m_reactivate "FermatProofs.RelPicardLimitInjective.AlgebraicGeometry FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂"
p2m_reactivate "FermatProofs.RelPicardLimitInjective.AlgebraicGeometry FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard FermatProofs.RelPicardLimitInjective.AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂"

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    AffineLimit.IsLocallyFinitePresentationInj (relPicardPresheaf c ε) := by
  intro A _ _ A₀ hA₀ x₀ x₀' hx
  induction x₀ using Quotient.inductionOn with
  | h M =>
  induction x₀' using Quotient.inductionOn with
  | h M' =>

  have h : Nonempty ((M.pullbackAlong (RelPicard.LocallyOfFinitePresentation₂.stageHom R A₀.val)).L ≅
      (M'.pullbackAlong (RelPicard.LocallyOfFinitePresentation₂.stageHom R A₀.val)).L) :=
    Quotient.exact (s := RigidifiedLineBundle.setoid (c := c) (ε := ε) _) hx
  obtain ⟨A₁, hA₁, hle, hiso⟩ :=
    RelPicard.LocallyOfFinitePresentation₂.exists_fg_le_nonempty_iso_pullbackAlong R 𝒱 c ε A A₀ hA₀ M M' h
  refine ⟨A₁, hA₁, hle, ?_⟩

  exact Quotient.sound hiso
end RelPicardLimitInjective
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq GoodReductionJacobian.schemeHomOverComp_coe NeronModelInfra.schemeHomOverEquivOverHom_apply GoodReductionJacobian.RelativeGroupLaw.mk.sizeOf_spec NeronModelInfra.schemeHomOverEquivOverHom_symm_apply NeronModelInfra.overHomToSchemeHomOver_coe GoodReductionJacobian.RelativeGroupLaw.mk.injEq NeronModelInfra.overHomToSchemeHomOver_schemeHomOverToOverHom NeronModelInfra.schemeHomOverToOverHom_left NeronModelInfra.schemeHomOverToOverHom_overHomToSchemeHomOver AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.isLocallyFinitePresentationInj_relPicardPresheaf
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    AffineLimit.IsLocallyFinitePresentationInj (relPicardPresheaf c ε) := by p2m_exact_reverting @_root_.FermatProofs.RelPicardLimitInjective.solution
end
section
namespace FermatProofs.PicardZeroLimitInjective
attribute [-instance] AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FermatProofs.PicardZeroLimitInjective.AlgebraicGeometry AlgebraicGeometry.RelPicard FermatProofs.PicardZeroLimitInjective.AlgebraicGeometry.RelPicard NeronModelInfra AlgebraicGeometry.AffineLimit"

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "SmoothOfRelativeDimension IsProper GeometricallyIntegral Spec Scheme SmoothProperCurve.FiniteMapData AffineLimit.specOverOfSubalgebra AffineLimit.IsLocallyFinitePresentationInj" namespace RelPicard p2m_export "AlgebraicGeometry.RelPicard" "relPicardPresheaf SubPicCondition algEquivZeroCut relSubPicPresheaf relSubPicPresheaf_map_coe isLocallyFinitePresentationInj_relPicardPresheaf" end AlgebraicGeometry.RelPicard
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.RelPicard" in

theorem AlgebraicGeometry.RelPicard.isLocallyFinitePresentationInj_relSubPicPresheaf_of_relPicardPresheaf
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (P : SubPicCondition c ε)
    (h : AffineLimit.IsLocallyFinitePresentationInj (relPicardPresheaf c ε)) :
    AffineLimit.IsLocallyFinitePresentationInj (relSubPicPresheaf c ε P) := by
  intro A _ _ A₀ hA₀ x₀ x₀' hx
  have hx' : (relPicardPresheaf c ε).map (AffineLimit.specOverOfSubalgebra R A₀).op x₀.1 =
      (relPicardPresheaf c ε).map (AffineLimit.specOverOfSubalgebra R A₀).op x₀'.1 := by
    have := congrArg Subtype.val hx
    simp only [relSubPicPresheaf_map_coe] at this
    exact this
  obtain ⟨A₁, hA₁, hle, h1⟩ := h A A₀ hA₀ x₀.1 x₀'.1 hx'
  refine ⟨A₁, hA₁, hle, Subtype.ext ?_⟩
  simp only [relSubPicPresheaf_map_coe] at h1
  exact h1

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m) :
    IsLocallyFinitePresentationInj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  obtain ⟨𝔉, -⟩ := h𝔉 0
  exact isLocallyFinitePresentationInj_relSubPicPresheaf_of_relPicardPresheaf c ε _
    (isLocallyFinitePresentationInj_relPicardPresheaf R 𝔉.twoAffineOpenCover c ε)
end PicardZeroLimitInjective
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  AlgebraicGeometry.AffineLimit

theorem AlgebraicGeometry.RelPicard.isLocallyFinitePresentationInj_relSubPicPresheaf_algEquivZeroCut
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m) :
    IsLocallyFinitePresentationInj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by p2m_exact_reverting @_root_.FermatProofs.PicardZeroLimitInjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp
attribute [-instance] DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
attribute [-simp] AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
attribute [-simp] AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve AlgebraicCurve~genus AlgebraicGeometry.AffineLimit"

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ (X : ULift.{u} (Fin n) → Scheme.{u})
      (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
      (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
        Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) := by

  have hg := AlgebraicGeometry.RelPicard.HasChartSections.forall_geometricFibre_riemannRoch_imp_eq hγ

  have hD : ∀ i : Fin n, ∃ D : RelEffCartierDiv c (r - g) (𝟙 (Spec (CommRingCat.of R))),
      D.I = prodKerGraph c (fun j => (γ i j).1) (fun j => (γ i j).2) := fun i =>
    AlgebraicGeometry.RelEffCartierDiv.exists_I_eq_prodKerGraph (fun j => (γ i j).1) (fun j => (γ i j).2)
  choose Dγ hDγ using hD
  have hχ : ∀ (i : Fin n) (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ (Dγ i).idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ (Dγ i).idealModule))).H1 = 1 :=
    fun i k _ _ x 𝒲 =>
      AlgebraicGeometry.RelPicard.eulerChar_fibre_sectionTwist_tensor_idealModule_eq_one
        R c ε g (r - g) r (by omega) (Dγ i) hg k x 𝒲

  have hch := fun i : ULift.{u} (Fin n) =>
    AlgebraicGeometry.RelPicard.exists_openChart_relSubPicPresheaf_algEquivZeroCut_of_relEffCartierDiv
      R c ε h𝔉 g (r - g) r (by omega) (Dγ i.down) (hχ i.down)
  choose X f hlft comp_eq_chart using hch
  refine ⟨X, f, ?_⟩
  have hG : Presieve.IsSheaf Scheme.zariskiTopology (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal :=
    (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal_isSheaf _
      (AlgebraicGeometry.RelPicard.isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_finiteMapData R c ε h𝔉)
  refine AlgebraicGeometry.AffineLimit.presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType
    R _ hG
    (AlgebraicGeometry.RelPicard.isLocallyFinitePresentationSurj_relSubPicPresheaf_algEquivZeroCut R c ε h𝔉)
    (AlgebraicGeometry.RelPicard.isLocallyFinitePresentationInj_relSubPicPresheaf_algEquivZeroCut R c ε h𝔉)
    X f (fun i => by haveI := hlft i; exact AlgebraicGeometry.AffineLimit.homIsLocallyOfFinitePresentation_of_locallyOfFinitePresentation R _) ?_
  intro T x hx
  have hc := fun i => comp_eq_chart i x hx
  choose U φ hU using hc
  refine ⟨U, φ, ?_, fun i => ⟨(hU i).2.1, (hU i).2.2⟩⟩

  rw [eq_top_iff]
  rintro p -
  let t := (uliftYonedaEquiv x).1
  haveI : LocallyOfFiniteType t := hx
  let L : RigidifiedLineBundle c ε t := Quotient.out (uliftYonedaEquiv x).2.1
  have hLx : Quotient.mk _ L = (uliftYonedaEquiv x).2.1 := Quotient.out_eq _
  have hL : FibrewiseAlgEquivZero L := by
    have h2 := (uliftYonedaEquiv x).2.2
    rw [← hLx] at h2
    exact h2
  obtain ⟨i, hi⟩ := AlgebraicGeometry.RelPicard.exists_chart_subsingleton_H1_fibre R c ε n g r hgr hg γ hγ Dγ hDγ hχ t L hL
    (T.residueField p) (T.fromSpecResidueField p)
  have hmem : Set.range ⇑(T.fromSpecResidueField p) ⊆ (U ⟨i⟩ : Set T) :=
    ((hU ⟨i⟩).1 L hLx (T.residueField p) (T.fromSpecResidueField p)).mpr hi
  have hp : p ∈ U ⟨i⟩ := hmem ⟨IsLocalRing.closedPoint _, by simp⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i⟩, hp⟩
end S_AlgebraicGeometry_RelPicard_exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂
attribute [-instance] ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap
attribute [-simp] AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj
attribute [-simp] PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single
attribute [-simp] ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff
attribute [-simp] ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
attribute [-simp] ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

theorem AlgebraicGeometry.RelPicard.exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ (X : ULift.{u} (Fin n) → Scheme.{u})
      (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
      (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
        Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field
attribute [-instance] AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar
attribute [-instance] ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-instance] ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap
attribute [-simp] AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
attribute [-simp] AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec
attribute [-simp] FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one
attribute [-simp] AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
attribute [-simp] AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ D : RelativePic0Candidate R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  obtain ⟨X, f, hf, hsurj⟩ :=
    AlgebraicGeometry.RelPicard.exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced R c ε h𝔉 n g r hgr γ hγ
  haveI := hsurj
  have hG := AlgebraicGeometry.RelPicard.isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_finiteMapData R c ε h𝔉
  obtain ⟨h⟩ := RepresentsRelSubPic.nonempty_gluedPic0Candidate hG f hf
  haveI := AlgebraicGeometry.RelPicard.locallyOfFiniteType_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData R c ε h𝔉
    (gluedPic0Candidate hG f hf) h
  obtain ⟨hp, hgc⟩ :=
    AlgebraicGeometry.RelPicard.isProper_and_geometricallyConnected_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
      R c ε h𝔉 g (HasChartSections.forall_geometricFibre_riemannRoch_imp_eq hγ) (gluedPic0Candidate hG f hf) h
  exact ⟨gluedPic0Candidate hG f hf, ⟨h⟩,
    AlgebraicGeometry.RelPicard.smooth_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData R c ε h𝔉 _ h, hp, hgc⟩
end S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one
attribute [-instance] AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom
attribute [-instance] AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π
attribute [-instance] AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap
attribute [-simp] AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
attribute [-simp] AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd
attribute [-simp] ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti
attribute [-simp] PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

theorem AlgebraicGeometry.RelPicard.exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ D : RelativePic0Candidate R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced.solution
end
