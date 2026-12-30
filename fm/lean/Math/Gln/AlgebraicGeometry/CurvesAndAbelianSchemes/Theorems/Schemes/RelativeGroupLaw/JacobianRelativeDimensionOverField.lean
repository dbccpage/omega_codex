import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.FlatDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.LocalRelativeDimension
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_hom_comp_eq_one_comp_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace RightTranslationAut

variable {k : Type u} [CommRing k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

abbrev idPt (f : G ⟶ Spec (CommRingCat.of k)) : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp f⟩

def const (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    SchemeHomOver t f :=
  schemeHomOverComp t (Category.comp_id t) a

@[scoped simp] theorem const_coe (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) : (const a t).1 = t ≫ a.1 := rfl

theorem comp_const (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    schemeHomOverComp ψ hψ (const a t) = const a t' := by
  apply Subtype.ext
  show ψ ≫ (t ≫ a.1) = t' ≫ a.1
  rw [← Category.assoc, hψ]

def rt (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ⟶ G :=
  (L.mul f (idPt f) (const a f)).1

theorem translationMap_over (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : rt L a ≫ f = f :=
  (L.mul f (idPt f) (const a f)).2

theorem comp_rightTranslation (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (P : SchemeHomOver t f) :
    P.1 ≫ rt L a = (L.mul t P (const a t)).1 := by
  have hP : schemeHomOverComp P.1 P.2 (idPt f) = P := Subtype.ext (Category.comp_id _)
  have := L.mul_natural f t P.1 P.2 (idPt f) (const a f)
  rw [hP, comp_const] at this
  rw [← this]
  rfl

theorem rt_mul (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    rt L a ≫ rt L b = rt L (L.mul (𝟙 _) a b) := by
  have h1 : rt L a ≫ rt L b = (L.mul f (L.mul f (idPt f) (const a f)) (const b f)).1 := by
    rw [← comp_rightTranslation L b f]; rfl
  rw [h1, L.mul_assoc]
  have h2 : L.mul f (const a f) (const b f) = const (L.mul (𝟙 _) a b) f := by
    simp only [const]
    rw [← L.mul_natural (𝟙 _) f f (Category.comp_id f)]
  rw [h2]; rfl

theorem rt_one : rt L (L.one (𝟙 _)) = 𝟙 G := by
  have : const (L.one (𝟙 (Spec (CommRingCat.of k)))) f = L.one f := L.one_natural (𝟙 _) f f (Category.comp_id f)
  show (L.mul f (idPt f) (const (L.one (𝟙 _)) f)).1 = 𝟙 G
  rw [this, L.mul_one]

def rtIso (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ≅ G where
  hom := rt L a
  inv := rt L (L.inv (𝟙 _) a)
  hom_inv_id := by rw [rt_mul, L.mul_inv_cancel, rt_one]
  inv_hom_id := by rw [rt_mul, L.inv_mul_cancel, rt_one]

scoped instance (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : IsIso (rt L a) := (rtIso L a).isIso_hom

end RightTranslationAut
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_hom_comp_eq_one_comp_eq.RightTranslationAut"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_hom_comp_eq_one_comp_eq.RightTranslationAut"

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R g)
    (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) g) :
    ∃ τ : X ≅ X, τ.hom ≫ g = g ∧ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ τ.hom = a.1 := by
  refine ⟨RightTranslationAut.rtIso L a, RightTranslationAut.translationMap_over L a, ?_⟩
  show (L.one (𝟙 _)).1 ≫ RightTranslationAut.rt L a = a.1
  rw [RightTranslationAut.comp_rightTranslation, L.one_mul]
  show 𝟙 _ ≫ a.1 = a.1
  rw [Category.id_comp]
end S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_hom_comp_eq_one_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_iso_hom_comp_eq_one_comp_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R g)
    (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) g) :
    ∃ τ : X ≅ X, τ.hom ≫ g = g ∧ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ τ.hom = a.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_hom_comp_eq_one_comp_eq.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GroupEquidimensional

theorem of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of K)} [Smooth g]
    (L : RelativeGroupLaw K g) : ∃ d : ℕ, SmoothOfRelativeDimension d g := by
  classical
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace g

  let e : Spec (CommRingCat.of K) ⟶ X := (L.one (𝟙 _)).1
  obtain ⟨V₀, d, he, hV₀⟩ := AlgebraicGeometry.Smooth.exists_mem_and_smoothOfRelativeDimension_opensInclusion_comp g (e.base (IsLocalRing.closedPoint K))
  refine ⟨d, ?_⟩

  let S : Set X.Opens := {V | SmoothOfRelativeDimension d (V.ι ≫ g)}
  have hcov : (⨆ V : S, (V : X.Opens)) = ⊤ := by
    rw [eq_top_iff]
    rintro z -

    by_contra hz
    have hzW : ∀ z' : X, z ⤳ z' → z' ∉ (⨆ V : S, (V : X.Opens)) := fun z' hzz' hz' =>
      hz (hzz'.mem_open (⨆ V : S, (V : X.Opens)).isOpen hz')
    obtain ⟨c, hccl, hcc⟩ := nonempty_inter_closedPoints (Z := closure {z}) ⟨z, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
    rw [mem_closedPoints_iff] at hcc
    apply hzW c (specializes_iff_mem_closure.mpr hccl)
    let a : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) g := ⟨pointOfClosedPoint g c hcc, pointOfClosedPoint_comp g c hcc⟩
    obtain ⟨τ, hτg, hτe⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_iso_hom_comp_eq_one_comp_eq L a

    let V₁ : X.Opens := τ.inv ⁻¹ᵁ V₀
    have hτg' : τ.inv ≫ g = g := by rw [← cancel_epi τ.hom, ← Category.assoc, τ.hom_inv_id, Category.id_comp, hτg]
    have hV₁ : SmoothOfRelativeDimension d (V₁.ι ≫ g) := by
      have h1 : V₁.ι ≫ g = (τ.inv ∣_ V₀) ≫ (V₀.ι ≫ g) := by
        show (τ.inv ⁻¹ᵁ V₀).ι ≫ g = _
        rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hτg']
      rw [h1]
      have := hV₀
      have h2 : SmoothOfRelativeDimension (0 + d) ((τ.inv ∣_ V₀) ≫ (V₀.ι ≫ g)) := inferInstance
      simpa using h2
    have hc : c ∈ V₁ := by
      show τ.inv.base c ∈ V₀
      have : τ.inv.base c = e.base (IsLocalRing.closedPoint K) := by
        rw [← pointOfClosedPoint_apply g c hcc (IsLocalRing.closedPoint K)]
        show (a.1 ≫ τ.inv).base _ = _
        rw [← hτe, Category.assoc, τ.hom_inv_id, Category.comp_id]
      rw [this]; exact he
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V₁, hV₁⟩, hc⟩
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension d) _ hcov fun V => V.2

end GroupEquidimensional

theorem solution
    {K : Type u} [Field K] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of K)} [Smooth g]
    (L : RelativeGroupLaw K g) :
    ∃ d : ℕ, SmoothOfRelativeDimension d g := by

  let Kb : Type u := AlgebraicClosure K
  let ι : Spec (CommRingCat.of Kb) ⟶ Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Kb))
  haveI : Smooth (pullback.snd g ι) := inferInstance
  obtain ⟨d, hd⟩ := GroupEquidimensional.of_isAlgClosed (L.baseChange ι)
  haveI := hd
  haveI : Flat ι := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  haveI : Surjective ι := ⟨fun p => ⟨IsLocalRing.closedPoint Kb, Subsingleton.elim _ _⟩⟩
  exact ⟨d, SmoothOfRelativeDimension.of_isPullback_of_flat_of_surjective d (IsPullback.of_hasPullback g ι).flip⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth
    {K : Type u} [Field K] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of K)} [Smooth g]
    (L : RelativeGroupLaw K g) :
    ∃ d : ℕ, SmoothOfRelativeDimension d g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth.solution
end
