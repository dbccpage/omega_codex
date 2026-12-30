import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AlgebraicallyTrivialSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.TwistModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.RepresentabilityAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.TwistAlgebraicallyEquivalentZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.TwistInvertibleRigidified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.TwistBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.PointDivisorPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.ModuleProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.ModuleInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.TrivialOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Dual
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.SectionKernelInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IntegralOverAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IntegralOfSmoothConnected

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Picard
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

theorem rigidify_iso {κ : Type} [Field κ] {X : Scheme.{0}} (σ : Spec (.of κ) ⟶ X) (q : X ⟶ Spec (.of κ)) {L : X.Modules}
    (hL : Scheme.Modules.IsInvertible L) : Nonempty (Scheme.Modules.rigidify σ q L ≅ L) := by
  obtain ⟨e⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field κ _ (hL.pullback σ).dual.1
  exact ⟨(Iso.refl L ⊗ᵢ ((Scheme.Modules.pullback q).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso q)) ≪≫ ρ_ L⟩

theorem prod_class {X : Scheme.{0}} {S G : Type} [Group G] (I : S → X.IdealSheafData) (hI : ∀ i, (I i).IsInvertible) (a : S → G)
    (f : G →* Skeleton X.Modules) (E : Skeleton X.Modules) (h : ∀ i, toSkeleton (I i).module * f (a i) = E) (P : List S) :
    (P.map I).prod.IsInvertible ∧
      toSkeleton (P.map I).prod.module * f (P.map a).prod = toSkeleton (1 : X.IdealSheafData).module * E ^ P.length := by
  induction P with
  | nil => exact ⟨Scheme.IdealSheafData.isInvertible_top, by simp⟩
  | cons p P ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨(hI p).mul ih.1, ?_⟩
    rw [toSkeleton_eq_toSkeleton_iff.2 ((hI p).nonempty_mul_module_iso_tensor ih.1), Skeleton.toSkeleton_tensorObj, map_mul,
      _root_.mul_mul_mul_comm, h, ih.2, pow_succ', mul_left_comm]

theorem picVariety : PicVariety := by
  intro κ _ _ C _ _ _ ε₀
  have ht : (specOver κ κ).hom = 𝟙 (Spec (.of κ)) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id κ)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  let c : C.left ⟶ Spec (.of κ) := C.hom
  let t : Spec (.of κ) ⟶ Spec (.of κ) := (specOver κ κ).hom
  let ε : SchemeHomOver (𝟙 (Spec (.of κ))) c := ⟨ε₀.left, (Over.w ε₀).trans ht⟩
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  obtain ⟨D, ⟨h⟩, _, _, _⟩ := exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed κ c ε
  let h' : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition D := h
  let _ := h'.grpObj
  have : GeometricallyIntegral (Over.mk D.toBase).hom := geometricallyIntegral_of_smooth_of_geometricallyConnected D.toBase
  have : IsProper (Over.mk D.toBase).hom := ‹IsProper D.toBase›
  let Δ : RelEffCartierDiv c 1 c := RelEffCartierDiv.ofPoint c (𝟙 _) (Category.id_comp c)
  have hΔ := RelEffCartierDiv.isInvertible_twistModule_and_nonempty_pullback_iso c ε Δ
  let M : RigidifiedLineBundle c ε c := ⟨Δ.twistModule c ε, hΔ.1, hΔ.2⟩
  have hM : (algEquivZeroCut c ε).P c M := fun k _ _ s => RelEffCartierDiv.isAlgEquivZero_twistModule_fibre c ε Δ k s
  let a₀ := h.classify c M hM
  let a : C ⟶ Over.mk D.toBase := Over.homMk a₀.1 a₀.2
  let f : (specOver κ κ ⟶ Over.mk D.toBase) →* Skeleton (pullback c t).Modules :=
    { toFun := fun g => toSkeleton (h.poincare.pullbackAlong (t' := t) ⟨g.left, Over.w g⟩).L
      map_one' := by
        have := congrArg Subtype.val (h'.homEquiv_one (specOver κ κ))
        exact toSkeleton_eq_toSkeleton_iff.2 (Quotient.exact this)
      map_mul' := fun g g' => by
        have := congrArg Subtype.val (h'.homEquiv_mul (specOver κ κ) g g')
        rw [← Skeleton.toSkeleton_tensorObj]
        exact toSkeleton_eq_toSkeleton_iff.2 (Quotient.exact this) }
  have hI : ∀ p : specOver κ κ ⟶ C, (graph p).ker.IsInvertible := fun p =>
    Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := pullback.snd c t) _ (graphOver_snd _ _ _)
  have hE : ((sectionIdeal c ε t) ^ 1).IsInvertible := by
    rw [pow_one]
    exact Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := pullback.snd c t) _ (pullback.lift_snd _ _ _)
  have key : ∀ p : specOver κ κ ⟶ C, toSkeleton (graph p).ker.module * f (p ≫ a) = toSkeleton ((sectionIdeal c ε t) ^ 1).module := by
    intro p
    let ψ : SchemeHomOver t c := ⟨p.left, Over.w p⟩
    obtain ⟨e₁⟩ := h.classify_spec c M hM
    obtain ⟨e₂⟩ := RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε ψ Δ
    have e₃ : Δ.pullbackAlong ψ.1 ψ.2 = RelEffCartierDiv.ofPoint c p.left (Over.w p) := by
      rw [RelEffCartierDiv.pullbackAlong_ofPoint]
      congr 1
    rw [e₃] at e₂
    have hd := (hI p).isInvertible_module.dual
    obtain ⟨e₄⟩ := rigidify_iso (rigSection c t ε) (pullback.snd c t) (hd.1.tensor hE.isInvertible_module)
    have e₅ : (h.poincare.pullbackAlong (t' := t) ⟨(p ≫ a).left, Over.w _⟩).L ≅ _ :=
      (h.poincare.pullbackAlongPullbackAlongIso a₀ ψ).symm ≪≫ (Scheme.Modules.pullback _).mapIso e₁ ≪≫ e₂.symm ≪≫ e₄
    change _ * toSkeleton _ = _
    rw [← Skeleton.toSkeleton_tensorObj]
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨(Iso.refl _ ⊗ᵢ e₅) ≪≫ (α_ _ _ _).symm ≪≫ (hd.2.some ⊗ᵢ Iso.refl _) ≪≫ λ_ _⟩
  refine ⟨⟨Over.mk D.toBase⟩, a, fun P Q hl hp => ?_⟩
  have h₁ := (prod_class _ hI (· ≫ a) f _ key P).2
  have h₂ := (prod_class _ hI (· ≫ a) f _ key Q).2
  rw [← hl, ← h₁] at h₂
  have hp' : (P.map (· ≫ a)).prod = (Q.map (· ≫ a)).prod := hp
  rw [hp'] at h₂
  exact toSkeleton_eq_toSkeleton_iff.1 (((Group.isUnit _).map f).mul_right_cancel h₂).symm

end SectionsAndComplements.Jac.Picard
