import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.NilpotentLiftAffine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.Homeomorphism
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawLifting.JacobianLiftAlongSmallExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianResidueSmallExtensionUniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.Isomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ConnectedOfSectionArtinian
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_exists_section_comp_eq_of_isPullback_of_isNilpotent_ker

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

namespace SmoothSectionNilpotentLift

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem isLocalRing_of_surjective_of_isNilpotent_ker {T' T : Type u} [CommRing T'] [IsLocalRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π)) : IsLocalRing T := by
  have hnt : Nontrivial T := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    have h1 : (1 : T') ∈ RingHom.ker π := by
      rw [RingHom.mem_ker]; exact Subsingleton.elim _ _
    obtain ⟨n, hn⟩ := hker
    have hmem : (1 : T') ^ n ∈ (RingHom.ker π) ^ n := Ideal.pow_mem_pow h1 n
    rw [hn, one_pow] at hmem
    exact one_ne_zero ((Submodule.mem_bot T').mp hmem)
  exact IsLocalRing.of_surjective' π hπ

theorem exists_affineOpens_range_subset {T : Type u} [CommRing T] [IsLocalRing T] {A : Scheme.{u}}
    (h : Spec (CommRingCat.of T) ⟶ A) :
    ∃ U : A.Opens, U ∈ A.affineOpens ∧ Set.range h ⊆ (U : Set A) := by
  have ha : h (closedPoint T) ∈ (⊤ : A.Opens) := TopologicalSpace.Opens.mem_top _
  obtain ⟨U, hU, haU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp A.isBasis_affineOpens) ha
  refine ⟨U, hU, ?_⟩
  have htop : h ⁻¹ᵁ U = ⊤ := (IsLocalRing.closedPoint_mem_iff (h ⁻¹ᵁ U)).mp haU
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ h ⁻¹ᵁ U := by rw [htop]; exact TopologicalSpace.Opens.mem_top _
  exact hx

theorem exists_lift_of_local {T' T : Type u} [CommRing T'] [IsLocalRing T'] [CommRing T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) [Smooth f]
    (x₀' : Spec (CommRingCat.of T) ⟶ A)
    (hx₀' : x₀' ≫ f = Spec.map (CommRingCat.ofHom π)) :
    ∃ x : Spec (CommRingCat.of T') ⟶ A,
      x ≫ f = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom π) ≫ x = x₀' := by
  haveI : IsLocalRing T := isLocalRing_of_surjective_of_isNilpotent_ker π hπ hker
  obtain ⟨U, hU, hrange⟩ := exists_affineOpens_range_subset x₀'
  haveI : IsAffine U := hU

  have hrange' : Set.range x₀' ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  set y₀ : Spec (CommRingCat.of T) ⟶ U := IsOpenImmersion.lift U.ι x₀' hrange' with hy₀def
  have hy₀ : y₀ ≫ U.ι = x₀' := IsOpenImmersion.lift_fac _ _ _

  set J : Ideal T' := RingHom.ker π with hJ
  let ε : (T' ⧸ J) ≃+* T := RingHom.quotientKerEquivOfSurjective hπ
  let eIso : CommRingCat.of (T' ⧸ J) ≅ CommRingCat.of T := ε.toCommRingCatIso
  have hεmk : CommRingCat.ofHom π ≫ eIso.inv = CommRingCat.ofHom (Ideal.Quotient.mk J) := by
    change CommRingCat.ofHom π ≫ CommRingCat.ofHom ε.symm.toRingHom = _
    rw [← CommRingCat.ofHom_comp, RingHom.quotientKerEquivOfSurjective_symm_comp]
  set x₀ : Spec (CommRingCat.of (T' ⧸ J)) ⟶ U := Spec.map eIso.inv ≫ y₀ with hx₀def
  have hx₀ : x₀ ≫ (U.ι ≫ f) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ 𝟙 (Spec (CommRingCat.of T')) := by
    rw [Category.comp_id, hx₀def, Category.assoc, reassoc_of% hy₀, hx₀', ← Spec.map_comp, hεmk]
  have hlift := AlgebraicGeometry.Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine
    (U.ι ≫ f) J hker (𝟙 _) x₀ hx₀
  obtain ⟨y, hy1, hy2⟩ := hlift
  refine ⟨y ≫ U.ι, by rw [Category.assoc, hy1], ?_⟩
  have hπ' : CommRingCat.ofHom π = CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ eIso.hom := by
    rw [← hεmk, Category.assoc, eIso.inv_hom_id, Category.comp_id]
  rw [hπ', Spec.map_comp, Category.assoc, reassoc_of% hy2, hx₀def, Category.assoc, hy₀,
    ← Spec.map_comp_assoc, eIso.inv_hom_id, Spec.map_id, Category.id_comp]

end SmoothSectionNilpotentLift

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T))
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) f₀) :
    ∃ e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f,
      Spec.map (CommRingCat.ofHom π) ≫ e.1 = e₀.1 ≫ g := by
  haveI := hs
  have hx₀' : (e₀.1 ≫ g) ≫ f = Spec.map (CommRingCat.ofHom π) := by
    rw [Category.assoc, hg.w, ← Category.assoc, e₀.2, Category.id_comp]
  have h := SmoothSectionNilpotentLift.exists_lift_of_local π hπ hker f (e₀.1 ≫ g) hx₀'
  obtain ⟨x, hx1, hx2⟩ := h
  exact ⟨⟨x, hx1⟩, hx2⟩
end S_AlgebraicGeometry_Smooth_exists_section_comp_eq_of_isPullback_of_isNilpotent_ker
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

theorem AlgebraicGeometry.Smooth.exists_section_comp_eq_of_isPullback_of_isNilpotent_ker
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T))
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) f₀) :
    ∃ e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f,
      Spec.map (CommRingCat.ofHom π) ≫ e.1 = e₀.1 ≫ g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_exists_section_comp_eq_of_isPullback_of_isNilpotent_ker.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_isNilpotent_ker_of_relativeGroupLaw

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

namespace AbelianSchemeNilpotentThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem preimage_singleton_eq_image {T' T : Type u} [CommRing T'] [CommRing T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T))
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (s : Spec (CommRingCat.of T)) :
    f.base ⁻¹' {Spec.map (CommRingCat.ofHom π) s} = g.base '' (f₀.base ⁻¹' {s}) := by
  have hgH := AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hker f f₀ g hg
  obtain ⟨_, hgsurj, _⟩ := hgH
  have hbH := AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hker (𝟙 _) (𝟙 _) (Spec.map (CommRingCat.ofHom π)) IsPullback.of_id_snd
  obtain ⟨_, _, hbhomeo⟩ := hbH
  have hw : ∀ x₀ : A₀, f.base (g.base x₀) = (Spec.map (CommRingCat.ofHom π)).base (f₀.base x₀) := by
    intro x₀
    have := congrArg (fun k => k.base x₀) hg.w
    simpa using this
  ext x
  constructor
  · intro hx
    obtain ⟨x₀, rfl⟩ := g.surjective x
    refine ⟨x₀, ?_, rfl⟩
    have h1 : (Spec.map (CommRingCat.ofHom π)).base (f₀.base x₀) =
        (Spec.map (CommRingCat.ofHom π)).base s := by
      rw [← hw]; simpa using hx
    exact hbhomeo.injective h1
  · rintro ⟨x₀, hx₀, rfl⟩
    have hx₀' : f₀.base x₀ = s := by simpa using hx₀
    rw [Set.mem_preimage, Set.mem_singleton_iff, hw, hx₀']

theorem isConnected_fibre {T' T : Type u} [CommRing T'] [CommRing T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T))
    (hconn₀ : ∀ s : Spec (CommRingCat.of T), _root_.IsConnected (f₀.base ⁻¹' {s}))
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (s' : Spec (CommRingCat.of T')) : _root_.IsConnected (f.base ⁻¹' {s'}) := by
  have hbH := AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hker (𝟙 _) (𝟙 _) (Spec.map (CommRingCat.ofHom π)) IsPullback.of_id_snd
  obtain ⟨_, hbsurj, _⟩ := hbH
  obtain ⟨s, rfl⟩ := (Spec.map (CommRingCat.ofHom π)).surjective s'
  rw [preimage_singleton_eq_image π hπ hker f₀ f g hg s]
  exact (hconn₀ s).image _ g.base.hom.continuous.continuousOn

end AbelianSchemeNilpotentThickening

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (L : RelativeGroupLaw T' f) :
    AbelianSchemePropertyBundle T' f := by
  exact
    { smooth := hs
      proper := hp
      connectedFibres :=
        AbelianSchemeNilpotentThickening.isConnected_fibre π hπ hker f₀ h₀.connectedFibres f g hg
      hasGroupLaw := ⟨L⟩ }
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_isNilpotent_ker_of_relativeGroupLaw
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_isNilpotent_ker_of_relativeGroupLaw
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (L : RelativeGroupLaw T' f) :
    AbelianSchemePropertyBundle T' f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_isNilpotent_ker_of_relativeGroupLaw.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ThickeningTransferBody

variable {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X}

theorem isClosedImmersion_of_isPullback [IsClosedImmersion i] (hg : IsPullback g f₀ f i) :
    IsClosedImmersion g :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) hg.flip inferInstance

theorem surjective_of_isPullback [Surjective i] (hg : IsPullback g f₀ f i) : Surjective g :=
  MorphismProperty.of_isPullback (P := @Surjective) hg.flip inferInstance

variable [IsClosedImmersion i] [Surjective i]

theorem universallyClosed_of_isPullback (hg : IsPullback g f₀ f i) [UniversallyClosed f₀] :
    UniversallyClosed f := by
  haveI : Surjective g := surjective_of_isPullback i hg
  haveI : UniversallyClosed (g ≫ f) := by rw [hg.w]; infer_instance
  exact UniversallyClosed.of_comp_surjective g f

theorem isSeparated_of_isPullback (hg : IsPullback g f₀ f i) [IsSeparated f₀] : IsSeparated f := by
  haveI : Surjective g := surjective_of_isPullback i hg
  haveI : IsClosedImmersion g := isClosedImmersion_of_isPullback i hg

  have e₁ : f₀ ≫ i = g ≫ f := hg.w.symm
  let k : pullback (f₀ ≫ i) (f₀ ≫ i) ⟶ pullback f f :=
    pullback.map (f₀ ≫ i) (f₀ ≫ i) f f g g (𝟙 S) ((Category.comp_id _).trans e₁) ((Category.comp_id _).trans e₁)
  have hk : IsClosedImmersion k :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion) ‹IsClosedImmersion g› ‹IsClosedImmersion g› e₁ e₁
  have hΔ₀ : IsClosedImmersion (pullback.diagonal (f₀ ≫ i)) := inferInstance
  have hcomp : g ≫ pullback.diagonal f = pullback.diagonal (f₀ ≫ i) ≫ k := by
    apply pullback.hom_ext
    · simp only [k, Category.assoc, pullback.lift_fst, pullback.diagonal_fst_assoc, pullback.diagonal_fst]
      rfl
    · simp only [k, Category.assoc, pullback.lift_snd, pullback.diagonal_snd_assoc, pullback.diagonal_snd]
      rfl
  have hclosedcomp : IsClosedImmersion (pullback.diagonal (f₀ ≫ i) ≫ k) := inferInstance
  have hrange : Set.range (pullback.diagonal f).base = Set.range (pullback.diagonal (f₀ ≫ i) ≫ k).base := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y₀, rfl⟩ := g.surjective y
      refine ⟨y₀, ?_⟩
      change (pullback.diagonal (f₀ ≫ i) ≫ k) y₀ = (g ≫ pullback.diagonal f) y₀
      rw [hcomp]
    · rintro ⟨y₀, rfl⟩
      refine ⟨g.base y₀, ?_⟩
      change (g ≫ pullback.diagonal f) y₀ = (pullback.diagonal (f₀ ≫ i) ≫ k) y₀
      rw [hcomp]
  have hclosed : IsClosed (Set.range (pullback.diagonal f).base) := by
    rw [hrange]
    exact hclosedcomp.isClosedEmbedding.isClosed_range
  exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed⟩

theorem isProper_of_isPullback (hg : IsPullback g f₀ f i) [IsProper f₀] [LocallyOfFiniteType f] :
    IsProper f := by
  haveI := isSeparated_of_isPullback i hg
  haveI := universallyClosed_of_isPullback i hg
  exact (isProper_iff f).mpr ⟨‹_›, ‹_›, ‹_›⟩

end ThickeningTransferBody

theorem solution
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsClosedImmersion i] [Surjective i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i) :
    IsClosedImmersion g ∧ Surjective g ∧ (IsSeparated f₀ → IsSeparated f) ∧
      (UniversallyClosed f₀ → UniversallyClosed f) ∧
      (IsProper f₀ → LocallyOfFiniteType f → IsProper f) :=
  ⟨ThickeningTransferBody.isClosedImmersion_of_isPullback i hg,
    ThickeningTransferBody.surjective_of_isPullback i hg,
    fun _ => ThickeningTransferBody.isSeparated_of_isPullback i hg,
    fun _ => ThickeningTransferBody.universallyClosed_of_isPullback i hg,
    fun _ _ => ThickeningTransferBody.isProper_of_isPullback i hg⟩
end S_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsClosedImmersion i] [Surjective i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i) :
    IsClosedImmersion g ∧ Surjective g ∧ (IsSeparated f₀ → IsSeparated f) ∧
      (UniversallyClosed f₀ → UniversallyClosed f) ∧
      (IsProper f₀ → LocallyOfFiniteType f → IsProper f) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian IsLocalRing"

universe u
open CategoryTheory.Limits

namespace K4Aux

theorem isPullback_prod {B B₀ X X₀ A A₀ : Scheme.{u}} (sπ : B₀ ⟶ B)
    (p : X ⟶ B) (p₀ : X₀ ⟶ B₀) (gX : X₀ ⟶ X) (hX : IsPullback gX p₀ p sπ)
    (f : A ⟶ B) (f₀ : A₀ ⟶ B₀) (g : A₀ ⟶ A) (hA : IsPullback g f₀ f sπ) :
    IsPullback
      (pullback.lift (pullback.fst p₀ f₀ ≫ gX) (pullback.snd p₀ f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hX.w, hA.w, ← Category.assoc, ← Category.assoc, pullback.condition]))
      (pullback.fst p₀ f₀ ≫ p₀) (pullback.fst p f ≫ p) sπ := by
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s l hl1 hl2 => ?_))
  · rw [← Category.assoc, pullback.lift_fst, Category.assoc, hX.w, Category.assoc]
  ·
    refine pullback.lift (hX.lift (s.fst ≫ pullback.fst p f) s.snd (by rw [Category.assoc]; exact s.condition))
      (hA.lift (s.fst ≫ pullback.snd p f) s.snd (by rw [Category.assoc, ← pullback.condition, ← Category.assoc]; exact s.condition)) ?_
    rw [hX.lift_snd, hA.lift_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hX.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hA.lift_fst]
  · show _ ≫ pullback.fst p₀ f₀ ≫ p₀ = s.snd
    rw [← Category.assoc, pullback.lift_fst, hX.lift_snd]
  · apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hX.hom_ext
      · rw [hX.lift_fst, ← hl1, Category.assoc, Category.assoc, pullback.lift_fst]
      · rw [hX.lift_snd, ← hl2, Category.assoc]
    · rw [pullback.lift_snd]
      apply hA.hom_ext
      · rw [hA.lift_fst, ← hl1, Category.assoc, Category.assoc, pullback.lift_snd]
      · rw [hA.lift_snd, ← hl2, Category.assoc, ← pullback.condition]

end K4Aux

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    ∃ (L : RelativeGroupLaw T' f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle T' f),
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t f₀),
        (L₀.mul t P Q).1 ≫ g =
          (L.mul (t ≫ Spec.map (CommRingCat.ofHom π))
            ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := by
  classical
  haveI := hs
  haveI := hp

  obtain ⟨e, he⟩ := AlgebraicGeometry.Smooth.exists_section_comp_eq_of_isPullback_of_isNilpotent_ker T' T π hπ hker f₀ f hs g hg
    (L₀.one (𝟙 (Spec (CommRingCat.of T))))

  obtain ⟨m, hm1, hme, hm3⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_mul_lift_of_smallExtension T' T π hπ hker hsmall
      f₀ L₀ hc₀ h₀ f hs hp g hg e he

  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : pullback f₀ f₀ ⟶ A₀,
      μ₀ = (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 := ⟨_, rfl⟩
  rw [← hμ₀] at hm3
  have Obj19 : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (x y : SchemeHomOver t f₀),
      pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ μ₀ = (L₀.mul t x y).1 := by
    intro S t x y
    have hψ : pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ (pullback.fst f₀ f₀ ≫ f₀) = t := by
      rw [← Category.assoc, pullback.lift_fst, x.2]
    have hnat := L₀.mul_natural (pullback.fst f₀ f₀ ≫ f₀) t (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
      ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩
    have hx : schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
        (⟨pullback.fst f₀ f₀, rfl⟩ : SchemeHomOver (pullback.fst f₀ f₀ ≫ f₀) f₀) = x :=
      Subtype.ext (pullback.lift_fst _ _ _)
    have hy : schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
        (⟨pullback.snd f₀ f₀, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst f₀ f₀ ≫ f₀) f₀) = y :=
      Subtype.ext (pullback.lift_snd _ _ _)
    rw [hx, hy] at hnat
    rw [hμ₀, ← hnat]
    rfl

  have hgAA := K4Aux.isPullback_prod (Spec.map (CommRingCat.ofHom π)) f f₀ g hg f f₀ g hg
  obtain ⟨gAA, hgAAdef⟩ : ∃ gAA : pullback f₀ f₀ ⟶ pullback f f,
      gAA = pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]) := ⟨_, rfl⟩
  have hgAA' : IsPullback gAA (pullback.fst f₀ f₀ ≫ f₀) (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom π)) := by
    rw [hgAAdef]; exact hgAA
  have hm3' : gAA ≫ m = μ₀ ≫ g := by rw [hgAAdef]; exact hm3
  have hgAA1 : gAA ≫ pullback.fst f f = pullback.fst f₀ f₀ ≫ g := by rw [hgAAdef, pullback.lift_fst]
  have hgAA2 : gAA ≫ pullback.snd f f = pullback.snd f₀ f₀ ≫ g := by rw [hgAAdef, pullback.lift_snd]
  have hef : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T')), (t ≫ e.1) ≫ f = t := fun t => by
    rw [Category.assoc, e.2, Category.comp_id]
  have hfe : (f ≫ e.1) ≫ f = 𝟙 A ≫ f := by rw [Category.assoc, e.2, Category.id_comp, Category.comp_id]

  obtain ⟨p1, hp1⟩ : ∃ p1 : pullback (pullback.fst f f ≫ f) f ⟶ A, p1 = pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.fst f f := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2 : pullback (pullback.fst f f ≫ f) f ⟶ A, p2 = pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.snd f f := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p3 : pullback (pullback.fst f f ≫ f) f ⟶ A, p3 = pullback.snd (pullback.fst f f ≫ f) f := ⟨_, rfl⟩
  have c12 : p1 ≫ f = p2 ≫ f := by rw [hp1, hp2, Category.assoc, Category.assoc, pullback.condition]
  have c13 : p1 ≫ f = p3 ≫ f := by rw [hp1, hp3, Category.assoc]; exact pullback.condition
  have c23 : p2 ≫ f = p3 ≫ f := c12.symm.trans c13
  have hlm : ∀ {S : Scheme.{u}} (a b : S ⟶ A) (hab : a ≫ f = b ≫ f), (pullback.lift a b hab ≫ m) ≫ f = a ≫ f := by
    intro S a b hab; rw [Category.assoc, hm1, ← Category.assoc, pullback.lift_fst]

  have ONE_NAT : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)),
      L₀.one t = ⟨t ≫ (L₀.one (𝟙 _)).1, by rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id]⟩ := by
    intro S t

    set ε : SchemeHomOver t f₀ := ⟨t ≫ (L₀.one (𝟙 _)).1, by rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id]⟩ with hε
    have hsq : (L₀.one (𝟙 _)).1 ≫ (L₀.mul f₀ ⟨𝟙 A₀, Category.id_comp _⟩ ⟨𝟙 A₀, Category.id_comp _⟩).1 = (L₀.one (𝟙 _)).1 := by
      have h := L₀.mul_natural f₀ (𝟙 _) (L₀.one (𝟙 _)).1 (L₀.one (𝟙 _)).2 ⟨𝟙 A₀, Category.id_comp _⟩ ⟨𝟙 A₀, Category.id_comp _⟩
      have h1 : schemeHomOverComp (L₀.one (𝟙 _)).1 (L₀.one (𝟙 _)).2 (⟨𝟙 A₀, Category.id_comp _⟩ : SchemeHomOver f₀ f₀) = L₀.one (𝟙 _) :=
        Subtype.ext (Category.comp_id _)
      rw [h1, L₀.one_mul] at h
      exact congrArg Subtype.val h
    have hidem : L₀.mul t ε ε = ε := by
      have h := L₀.mul_natural f₀ t (t ≫ (L₀.one (𝟙 _)).1) ε.2 ⟨𝟙 A₀, Category.id_comp _⟩ ⟨𝟙 A₀, Category.id_comp _⟩
      have h1 : schemeHomOverComp (t ≫ (L₀.one (𝟙 _)).1) ε.2 (⟨𝟙 A₀, Category.id_comp _⟩ : SchemeHomOver f₀ f₀) = ε :=
        Subtype.ext (Category.comp_id _)
      rw [h1] at h
      rw [← h]
      apply Subtype.ext
      show (t ≫ (L₀.one (𝟙 _)).1) ≫ _ = t ≫ (L₀.one (𝟙 _)).1
      rw [Category.assoc, hsq]
    calc L₀.one t = L₀.mul t (L₀.inv t ε) ε := (L₀.inv_mul_cancel t ε).symm
      _ = L₀.mul t (L₀.inv t ε) (L₀.mul t ε ε) := by rw [hidem]
      _ = L₀.mul t (L₀.mul t (L₀.inv t ε) ε) ε := (L₀.mul_assoc t _ _ _).symm
      _ = ε := by rw [L₀.inv_mul_cancel, L₀.one_mul]
  have he₀f : ((f₀ ≫ (L₀.one (𝟙 _)).1) ≫ f₀ = 𝟙 A₀ ≫ f₀) := by
    rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id, Category.id_comp]
  have U2₀ : pullback.lift (f₀ ≫ (L₀.one (𝟙 _)).1) (𝟙 A₀) he₀f ≫ μ₀ = 𝟙 A₀ := by
    have := Obj19 f₀ ⟨f₀ ≫ (L₀.one (𝟙 _)).1, by rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id]⟩ ⟨𝟙 A₀, Category.id_comp _⟩
    have h2 : L₀.mul f₀ ⟨f₀ ≫ (L₀.one (𝟙 _)).1, by rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id]⟩ ⟨𝟙 A₀, Category.id_comp _⟩ =
        ⟨𝟙 A₀, Category.id_comp _⟩ := by rw [← ONE_NAT f₀, L₀.one_mul]
    rw [h2] at this
    exact this
  have U1₀ : pullback.lift (𝟙 A₀) (f₀ ≫ (L₀.one (𝟙 _)).1) he₀f.symm ≫ μ₀ = 𝟙 A₀ := by
    have := Obj19 f₀ ⟨𝟙 A₀, Category.id_comp _⟩ ⟨f₀ ≫ (L₀.one (𝟙 _)).1, by rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id]⟩
    have h2 : L₀.mul f₀ ⟨𝟙 A₀, Category.id_comp _⟩ ⟨f₀ ≫ (L₀.one (𝟙 _)).1, by rw [Category.assoc, (L₀.one (𝟙 _)).2, Category.comp_id]⟩ =
        ⟨𝟙 A₀, Category.id_comp _⟩ := by rw [← ONE_NAT f₀, L₀.mul_one]
    rw [h2] at this
    exact this

  have hnil : ∀ x : PrimeSpectrum T', RingHom.ker π ≤ x.asIdeal := by
    intro x a ha
    obtain ⟨n, hn⟩ := hker
    have han : a ^ n ∈ (RingHom.ker π) ^ n := Ideal.pow_mem_pow ha n
    rw [hn] at han
    rw [Ideal.zero_eq_bot, Ideal.mem_bot] at han
    exact x.isPrime.mem_of_pow_mem n (by rw [han]; exact x.asIdeal.zero_mem)
  have hsub : ∀ x y : PrimeSpectrum T', x = y := by
    intro x y
    have hx := IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime x.asIdeal)
    have hy := IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime y.asIdeal)
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  have hsub₀ : ∀ x y : PrimeSpectrum T, x = y := by
    intro x y
    exact PrimeSpectrum.comap_injective_of_surjective π hπ (hsub _ _)
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) := IsClosedImmersion.spec_of_surjective _ hπ
  haveI hsurjπ : Surjective (Spec.map (CommRingCat.ofHom π)) := by
    refine ⟨fun x => ?_⟩
    have h1 : (1 : T') ∉ x.asIdeal := fun h => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
    have hT : Nontrivial T := by
      refine ⟨⟨1, 0, fun h10 => h1 (hnil x ?_)⟩⟩
      rw [RingHom.mem_ker, map_one, h10]
    obtain ⟨M, hM⟩ := Ideal.exists_maximal T
    exact ⟨⟨M, hM.isPrime⟩, hsub _ _⟩
  obtain ⟨hgci, hgsurj, -, -, -⟩ :=
    AlgebraicGeometry.isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective (Spec.map (CommRingCat.ofHom π)) hg
  have hconn_f : ∀ x : ↥(Spec (CommRingCat.of T')), _root_.IsConnected (f.base ⁻¹' {x}) := by
    intro x
    obtain ⟨y, -⟩ := hsurjπ.surj x
    have hA₀ : _root_.IsConnected (Set.univ : Set ↥A₀) := by
      have := h₀.connectedFibres y
      rwa [show f₀.base ⁻¹' {y} = Set.univ from Set.eq_univ_of_forall fun a => hsub₀ _ _] at this
    have hA : _root_.IsConnected (Set.univ : Set ↥A) := by
      rw [← Set.image_univ_of_surjective hgsurj.surj]
      exact hA₀.image _ g.base.hom.continuous.continuousOn
    rwa [show f.base ⁻¹' {x} = Set.univ from Set.eq_univ_of_forall fun a => hsub _ _]
  haveI hGC : GeometricallyConnected f :=
    AlgebraicGeometry.geometricallyConnected_of_isConnected_preimage_of_section_of_isArtinianRing T' f hconn_f e.1 e.2

  have hgfe : g ≫ f ≫ e.1 = (f₀ ≫ (L₀.one (𝟙 _)).1) ≫ g := by
    rw [← Category.assoc, hg.w, Category.assoc, he, Category.assoc]
  have U2 : pullback.lift (f ≫ e.1) (𝟙 A) hfe ≫ m = 𝟙 A := by
    have key := GoodReductionJacobian.RelativeGroupLaw.eq_of_comp_eq_of_section_comp_eq_of_ker_mul_maximalIdeal_eq_bot_anyResidueField T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg
      f hs hp hconn_f f₀ g hg e
      ⟨pullback.lift (f ≫ e.1) (𝟙 A) hfe ≫ m, by rw [hlm, Category.assoc, e.2, Category.comp_id]⟩ ⟨𝟙 A, Category.id_comp _⟩
      (by
        show g ≫ pullback.lift (f ≫ e.1) (𝟙 A) hfe ≫ m = g ≫ 𝟙 A
        have : g ≫ pullback.lift (f ≫ e.1) (𝟙 A) hfe = pullback.lift (f₀ ≫ (L₀.one (𝟙 _)).1) (𝟙 A₀) he₀f ≫ gAA := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.assoc, hgAA1, pullback.lift_fst_assoc, hgfe]
          · rw [Category.assoc, pullback.lift_snd, Category.assoc, hgAA2, pullback.lift_snd_assoc,
              Category.comp_id, Category.id_comp]
        rw [← Category.assoc, this, Category.assoc, hm3', ← Category.assoc, U2₀, Category.id_comp, Category.comp_id])
      (by
        show e.1 ≫ pullback.lift (f ≫ e.1) (𝟙 A) hfe ≫ m = e.1 ≫ 𝟙 A
        have : e.1 ≫ pullback.lift (f ≫ e.1) (𝟙 A) hfe = pullback.lift e.1 e.1 rfl := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, e.2, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
        rw [← Category.assoc, this, hme, Category.comp_id])
    exact congrArg Subtype.val key
  have U1 : pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm ≫ m = 𝟙 A := by
    have key := GoodReductionJacobian.RelativeGroupLaw.eq_of_comp_eq_of_section_comp_eq_of_ker_mul_maximalIdeal_eq_bot_anyResidueField T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg
      f hs hp hconn_f f₀ g hg e
      ⟨pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm ≫ m, by rw [hlm, Category.id_comp]⟩ ⟨𝟙 A, Category.id_comp _⟩
      (by
        show g ≫ pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm ≫ m = g ≫ 𝟙 A
        have : g ≫ pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm = pullback.lift (𝟙 A₀) (f₀ ≫ (L₀.one (𝟙 _)).1) he₀f.symm ≫ gAA := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.assoc, hgAA1, pullback.lift_fst_assoc,
              Category.comp_id, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, Category.assoc, hgAA2, pullback.lift_snd_assoc, hgfe]
        rw [← Category.assoc, this, Category.assoc, hm3', ← Category.assoc, U1₀, Category.id_comp, Category.comp_id])
      (by
        show e.1 ≫ pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm ≫ m = e.1 ≫ 𝟙 A
        have : e.1 ≫ pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm = pullback.lift e.1 e.1 rfl := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, e.2, Category.id_comp]
        rw [← Category.assoc, this, hme, Category.comp_id])
    exact congrArg Subtype.val key

  haveI : GeometricallyConnected (pullback.fst f f ≫ f) := GeometricallyConnected.comp _ _
  have hconn2 : ∀ x : ↥(Spec (CommRingCat.of T')), _root_.IsConnected ((pullback.fst f f ≫ f).base ⁻¹' {x}) :=
    fun x => (pullback.fst f f ≫ f).isConnected_preimage_singleton x
  have hswap₀ : pullback.lift (pullback.snd f₀ f₀) (pullback.fst f₀ f₀) pullback.condition.symm ≫ μ₀ = μ₀ := by
    have := Obj19 (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩ ⟨pullback.fst f₀ f₀, rfl⟩
    rw [hc₀.mul_comm] at this
    rw [this, hμ₀]
  have COMM : pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm ≫ m = m := by
    have key := GoodReductionJacobian.RelativeGroupLaw.eq_of_comp_eq_of_section_comp_eq_of_ker_mul_maximalIdeal_eq_bot_anyResidueField T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg
      (pullback.fst f f ≫ f) inferInstance inferInstance hconn2 (pullback.fst f₀ f₀ ≫ f₀) gAA hgAA'
      ⟨pullback.lift e.1 e.1 rfl, by rw [← Category.assoc, pullback.lift_fst, e.2]⟩
      ⟨pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm ≫ m, by
        rw [hlm, pullback.condition]⟩
      ⟨m, hm1⟩
      (by
        show gAA ≫ pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm ≫ m = gAA ≫ m
        have : gAA ≫ pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm =
            pullback.lift (pullback.snd f₀ f₀) (pullback.fst f₀ f₀) pullback.condition.symm ≫ gAA := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, hgAA2, Category.assoc, hgAA1, pullback.lift_fst_assoc]
          · rw [Category.assoc, pullback.lift_snd, hgAA1, Category.assoc, hgAA2, pullback.lift_snd_assoc]
        rw [← Category.assoc, this, Category.assoc, hm3', ← Category.assoc, hswap₀])
      (by
        show pullback.lift e.1 e.1 rfl ≫ pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm ≫ m =
          pullback.lift e.1 e.1 rfl ≫ m
        have : pullback.lift e.1 e.1 rfl ≫ pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm =
            pullback.lift e.1 e.1 rfl := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
        rw [← Category.assoc, this])
    exact congrArg Subtype.val key

  haveI : GeometricallyConnected (pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f)) := GeometricallyConnected.comp _ _
  have hconn3 : ∀ x : ↥(Spec (CommRingCat.of T')),
      _root_.IsConnected ((pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f)).base ⁻¹' {x}) :=
    fun x => (pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f)).isConnected_preimage_singleton x
  have hg3P := K4Aux.isPullback_prod (Spec.map (CommRingCat.ofHom π)) (pullback.fst f f ≫ f) (pullback.fst f₀ f₀ ≫ f₀) gAA hgAA' f f₀ g hg
  obtain ⟨g3, hyp414⟩ : ∃ g3 : pullback (pullback.fst f₀ f₀ ≫ f₀) f₀ ⟶ pullback (pullback.fst f f ≫ f) f,
      g3 = pullback.lift (pullback.fst (pullback.fst f₀ f₀ ≫ f₀) f₀ ≫ gAA) (pullback.snd (pullback.fst f₀ f₀ ≫ f₀) f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hgAA'.w, hg.w, ← Category.assoc,
              pullback.condition (f := pullback.fst f₀ f₀ ≫ f₀) (g := f₀), Category.assoc]) := ⟨_, rfl⟩
  have hg3' : IsPullback g3 (pullback.fst (pullback.fst f₀ f₀ ≫ f₀) f₀ ≫ (pullback.fst f₀ f₀ ≫ f₀))
      (pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f)) (Spec.map (CommRingCat.ofHom π)) := by
    rw [hyp414]; exact hg3P

  obtain ⟨q1, hq1⟩ : ∃ q1 : pullback (pullback.fst f₀ f₀ ≫ f₀) f₀ ⟶ A₀, q1 = pullback.fst (pullback.fst f₀ f₀ ≫ f₀) f₀ ≫ pullback.fst f₀ f₀ := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q2 : pullback (pullback.fst f₀ f₀ ≫ f₀) f₀ ⟶ A₀, q2 = pullback.fst (pullback.fst f₀ f₀ ≫ f₀) f₀ ≫ pullback.snd f₀ f₀ := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ q3 : pullback (pullback.fst f₀ f₀ ≫ f₀) f₀ ⟶ A₀, q3 = pullback.snd (pullback.fst f₀ f₀ ≫ f₀) f₀ := ⟨_, rfl⟩
  have d12 : q1 ≫ f₀ = q2 ≫ f₀ := by rw [hq1, hq2, Category.assoc, Category.assoc, pullback.condition]
  have d13 : q1 ≫ f₀ = q3 ≫ f₀ := by rw [hq1, hq3, Category.assoc]; exact pullback.condition
  have hg3p1 : g3 ≫ p1 = q1 ≫ g := by rw [hp1, hq1, hyp414, pullback.lift_fst_assoc, Category.assoc, hgAA1, Category.assoc]
  have hg3p2 : g3 ≫ p2 = q2 ≫ g := by rw [hp2, hq2, hyp414, pullback.lift_fst_assoc, Category.assoc, hgAA2, Category.assoc]
  have hg3p3 : g3 ≫ p3 = q3 ≫ g := by rw [hp3, hq3, hyp414, pullback.lift_snd]

  have Obj20 : ∀ (a b : pullback (pullback.fst f₀ f₀ ≫ f₀) f₀ ⟶ A₀) (ha : a ≫ f₀ = q1 ≫ f₀) (hb : b ≫ f₀ = q1 ≫ f₀),
      pullback.lift (a ≫ g) (b ≫ g) (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, ha, hb]) ≫ m =
        (L₀.mul (q1 ≫ f₀) ⟨a, ha⟩ ⟨b, hb⟩).1 ≫ g := by
    intro a b ha hb
    have : pullback.lift (a ≫ g) (b ≫ g) (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, ha, hb]) =
        pullback.lift a b (ha.trans hb.symm) ≫ gAA := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, hgAA1, pullback.lift_fst_assoc]
      · rw [pullback.lift_snd, Category.assoc, hgAA2, pullback.lift_snd_assoc]
    rw [this, Category.assoc, hm3', ← Category.assoc, Obj19 (q1 ≫ f₀) ⟨a, ha⟩ ⟨b, hb⟩]
  have hs3 : pullback.lift e.1 e.1 rfl ≫ (pullback.fst f f ≫ f) = e.1 ≫ f := by rw [← Category.assoc, pullback.lift_fst]
  have Obj4 : pullback.lift (pullback.lift p1 p2 c12 ≫ m) p3 ((hlm p1 p2 c12).trans c13) ≫ m =
      pullback.lift p1 (pullback.lift p2 p3 c23 ≫ m) (c12.trans (hlm p2 p3 c23).symm) ≫ m := by
    have hu : (pullback.lift (pullback.lift p1 p2 c12 ≫ m) p3 ((hlm p1 p2 c12).trans c13) ≫ m) ≫ f =
        pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f) := by
      rw [hlm, hlm, hp1, Category.assoc]
    have hv : (pullback.lift p1 (pullback.lift p2 p3 c23 ≫ m) (c12.trans (hlm p2 p3 c23).symm) ≫ m) ≫ f =
        pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f) := by
      rw [hlm, hp1, Category.assoc]

    have hmulg : ∀ (x : SchemeHomOver (q1 ≫ f₀) f₀), (x.1 ≫ g) ≫ f = q1 ≫ f₀ ≫ Spec.map (CommRingCat.ofHom π) := by
      intro x; rw [Category.assoc, hg.w, ← Category.assoc, x.2, Category.assoc]
    have hredU : g3 ≫ (pullback.lift (pullback.lift p1 p2 c12 ≫ m) p3 ((hlm p1 p2 c12).trans c13) ≫ m) =
        (L₀.mul (q1 ≫ f₀) (L₀.mul (q1 ≫ f₀) ⟨q1, rfl⟩ ⟨q2, d12.symm⟩) ⟨q3, d13.symm⟩).1 ≫ g := by
      have h1 : g3 ≫ pullback.lift p1 p2 c12 ≫ m = (L₀.mul (q1 ≫ f₀) ⟨q1, rfl⟩ ⟨q2, d12.symm⟩).1 ≫ g := by
        rw [← Category.assoc]
        have : g3 ≫ pullback.lift p1 p2 c12 = pullback.lift (q1 ≫ g) (q2 ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, d12]) := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hg3p1]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hg3p2]
        rw [this]
        exact Obj20 q1 q2 rfl d12.symm
      rw [← Category.assoc]
      have : g3 ≫ pullback.lift (pullback.lift p1 p2 c12 ≫ m) p3 ((hlm p1 p2 c12).trans c13) =
          pullback.lift ((L₀.mul (q1 ≫ f₀) ⟨q1, rfl⟩ ⟨q2, d12.symm⟩).1 ≫ g) (q3 ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc,
                  (L₀.mul (q1 ≫ f₀) ⟨q1, rfl⟩ ⟨q2, d12.symm⟩).2, d13]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]; exact h1
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hg3p3]
      rw [this]
      exact Obj20 _ q3 (L₀.mul (q1 ≫ f₀) ⟨q1, rfl⟩ ⟨q2, d12.symm⟩).2 d13.symm
    have hredV : g3 ≫ (pullback.lift p1 (pullback.lift p2 p3 c23 ≫ m) (c12.trans (hlm p2 p3 c23).symm) ≫ m) =
        (L₀.mul (q1 ≫ f₀) ⟨q1, rfl⟩ (L₀.mul (q1 ≫ f₀) ⟨q2, d12.symm⟩ ⟨q3, d13.symm⟩)).1 ≫ g := by
      have h1 : g3 ≫ pullback.lift p2 p3 c23 ≫ m = (L₀.mul (q1 ≫ f₀) ⟨q2, d12.symm⟩ ⟨q3, d13.symm⟩).1 ≫ g := by
        rw [← Category.assoc]
        have : g3 ≫ pullback.lift p2 p3 c23 = pullback.lift (q2 ≫ g) (q3 ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, ← d12, d13]) := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hg3p2]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hg3p3]
        rw [this]
        exact Obj20 q2 q3 d12.symm d13.symm
      rw [← Category.assoc]
      have : g3 ≫ pullback.lift p1 (pullback.lift p2 p3 c23 ≫ m) (c12.trans (hlm p2 p3 c23).symm) =
          pullback.lift (q1 ≫ g) ((L₀.mul (q1 ≫ f₀) ⟨q2, d12.symm⟩ ⟨q3, d13.symm⟩).1 ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc,
                  (L₀.mul (q1 ≫ f₀) ⟨q2, d12.symm⟩ ⟨q3, d13.symm⟩).2]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hg3p1]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]; exact h1
      rw [this]
      exact Obj20 q1 _ rfl (L₀.mul (q1 ≫ f₀) ⟨q2, d12.symm⟩ ⟨q3, d13.symm⟩).2

    have hsp1 : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ p1 = e.1 := by rw [hp1, pullback.lift_fst_assoc, pullback.lift_fst]
    have hsp2 : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ p2 = e.1 := by rw [hp2, pullback.lift_fst_assoc, pullback.lift_snd]
    have hsp3 : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ p3 = e.1 := by rw [hp3, pullback.lift_snd]
    have hsecU : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫
        (pullback.lift (pullback.lift p1 p2 c12 ≫ m) p3 ((hlm p1 p2 c12).trans c13) ≫ m) = e.1 := by
      rw [← Category.assoc]
      have : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ pullback.lift (pullback.lift p1 p2 c12 ≫ m) p3 ((hlm p1 p2 c12).trans c13) =
          pullback.lift e.1 e.1 rfl := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
          have : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ pullback.lift p1 p2 c12 = pullback.lift e.1 e.1 rfl := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hsp1]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hsp2]
          rw [this, hme]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hsp3]
      rw [this, hme]
    have hsecV : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫
        (pullback.lift p1 (pullback.lift p2 p3 c23 ≫ m) (c12.trans (hlm p2 p3 c23).symm) ≫ m) = e.1 := by
      rw [← Category.assoc]
      have : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ pullback.lift p1 (pullback.lift p2 p3 c23 ≫ m) (c12.trans (hlm p2 p3 c23).symm) =
          pullback.lift e.1 e.1 rfl := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hsp1]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
          have : pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ pullback.lift p2 p3 c23 = pullback.lift e.1 e.1 rfl := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hsp2]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hsp3]
          rw [this, hme]
      rw [this, hme]
    have key := GoodReductionJacobian.RelativeGroupLaw.eq_of_comp_eq_of_section_comp_eq_of_ker_mul_maximalIdeal_eq_bot_anyResidueField T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg
      (pullback.fst (pullback.fst f f ≫ f) f ≫ (pullback.fst f f ≫ f)) inferInstance inferInstance hconn3
      (pullback.fst (pullback.fst f₀ f₀ ≫ f₀) f₀ ≫ (pullback.fst f₀ f₀ ≫ f₀)) g3 hg3'
      ⟨pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3, by
        rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, e.2]⟩
      ⟨_, hu⟩ ⟨_, hv⟩
      (by
        show g3 ≫ _ = g3 ≫ _
        rw [hredU, hredV, L₀.mul_assoc])
      (by
        show pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ _ = pullback.lift (pullback.lift e.1 e.1 rfl) e.1 hs3 ≫ _
        rw [hsecU, hsecV])
    exact congrArg Subtype.val key

  obtain ⟨sh, hshdef⟩ : ∃ sh : pullback f f ⟶ pullback f f, sh = pullback.lift (pullback.fst f f) m hm1.symm := ⟨_, rfl⟩
  have hshIso : IsIso sh := by

    have RINV₀ : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (x : SchemeHomOver t f₀),
        L₀.mul t x (L₀.inv t x) = L₀.one t := by
      intro S t x
      have h1 : L₀.mul t (L₀.inv t x) (L₀.mul t x (L₀.inv t x)) = L₀.inv t x := by
        rw [← L₀.mul_assoc, L₀.inv_mul_cancel, L₀.one_mul]
      have h2 := congrArg (fun z => L₀.mul t (L₀.inv t (L₀.inv t x)) z) h1
      rw [← L₀.mul_assoc, L₀.inv_mul_cancel, L₀.one_mul] at h2
      exact h2
    have Obj21 : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (a b : SchemeHomOver t f₀),
        L₀.mul t a b = L₀.one t → a = L₀.inv t b := by
      intro S t a b hab
      calc a = L₀.mul t a (L₀.one t) := (L₀.mul_one t a).symm
        _ = L₀.mul t a (L₀.mul t b (L₀.inv t b)) := by rw [RINV₀]
        _ = L₀.mul t (L₀.mul t a b) (L₀.inv t b) := (L₀.mul_assoc t _ _ _).symm
        _ = L₀.inv t b := by rw [hab, L₀.one_mul]
    have INV_NAT : ∀ {S S' : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (t' : S' ⟶ Spec (CommRingCat.of T))
        (ψ : S' ⟶ S) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f₀),
        schemeHomOverComp ψ hψ (L₀.inv t x) = L₀.inv t' (schemeHomOverComp ψ hψ x) := by
      intro S S' t t' ψ hψ x
      apply Obj21
      rw [← L₀.mul_natural, L₀.inv_mul_cancel, ONE_NAT t, ONE_NAT t']
      apply Subtype.ext
      show ψ ≫ t ≫ _ = t' ≫ _
      rw [← Category.assoc, hψ]

    have hμf : pullback.fst f₀ f₀ ≫ f₀ = μ₀ ≫ f₀ := by
      rw [hμ₀]; exact (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).2.symm
    obtain ⟨sh₀, hsh₀def⟩ : ∃ sh₀ : pullback f₀ f₀ ⟶ pullback f₀ f₀, sh₀ = pullback.lift (pullback.fst f₀ f₀) μ₀ hμf := ⟨_, rfl⟩
    have hsh₀1 : sh₀ ≫ pullback.fst f₀ f₀ = pullback.fst f₀ f₀ := by rw [hsh₀def, pullback.lift_fst]
    have hsh₀2 : sh₀ ≫ pullback.snd f₀ f₀ = μ₀ := by rw [hsh₀def, pullback.lift_snd]
    haveI : IsIso sh₀ := by
      set t₀ := pullback.fst f₀ f₀ ≫ f₀ with ht₀
      set X : SchemeHomOver t₀ f₀ := ⟨pullback.fst f₀ f₀, rfl⟩ with hX
      set Y : SchemeHomOver t₀ f₀ := ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩ with hY
      have hμXY : (L₀.mul t₀ X Y).1 = μ₀ := by rw [hμ₀]
      refine ⟨⟨pullback.lift (pullback.fst f₀ f₀) (L₀.mul t₀ (L₀.inv t₀ X) Y).1 (L₀.mul t₀ (L₀.inv t₀ X) Y).2.symm, ?_, ?_⟩⟩
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hsh₀1, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          have hψ : sh₀ ≫ t₀ = t₀ := by rw [ht₀, ← Category.assoc, hsh₀1]
          have hnat := L₀.mul_natural t₀ t₀ sh₀ hψ (L₀.inv t₀ X) Y
          have hcY : schemeHomOverComp sh₀ hψ Y = L₀.mul t₀ X Y := Subtype.ext (by rw [schemeHomOverComp_coe, hsh₀2, hμXY])
          have hcX : schemeHomOverComp sh₀ hψ X = X := Subtype.ext hsh₀1
          rw [INV_NAT t₀ t₀ sh₀ hψ X, hcX, hcY, ← L₀.mul_assoc, L₀.inv_mul_cancel, L₀.one_mul] at hnat
          exact (congrArg Subtype.val hnat).trans rfl
      · apply pullback.hom_ext
        · rw [Category.assoc, hsh₀1, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, hsh₀2, Category.id_comp]
          have := Obj19 t₀ X (L₀.mul t₀ (L₀.inv t₀ X) Y)
          rw [← L₀.mul_assoc, RINV₀, L₀.one_mul] at this
          exact this

    have hφ₀ : sh₀ ≫ gAA = gAA ≫ sh := by
      apply pullback.hom_ext
      · rw [Category.assoc, hgAA1, ← Category.assoc, hsh₀1, Category.assoc, hshdef, pullback.lift_fst, hgAA1]
      · rw [Category.assoc, hgAA2, ← Category.assoc, hsh₀2, Category.assoc, hshdef, pullback.lift_snd, hm3']
    have hφ₀q : sh₀ ≫ (pullback.fst f₀ f₀ ≫ f₀) = pullback.fst f₀ f₀ ≫ f₀ := by rw [← Category.assoc, hsh₀1]
    have hshq : sh ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by rw [← Category.assoc, hshdef, pullback.lift_fst]
    exact AlgebraicGeometry.isIso_of_isPullback_of_isIso_of_isNilpotent_ker T' T π hπ hker (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) sh hshq
      (pullback.fst f₀ f₀ ≫ f₀) (pullback.fst f₀ f₀ ≫ f₀) gAA hgAA' gAA hgAA' sh₀ hφ₀ hφ₀q
  obtain ⟨ι, hιdef⟩ : ∃ ι : A ⟶ A, ι = (pullback.lift (𝟙 A) (f ≫ e.1)
      hfe.symm ≫ inv sh) ≫ pullback.snd f f := ⟨_, rfl⟩
  have hιf : ι ≫ f = f := by
    rw [hιdef, Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (inv sh)]
    have : inv sh ≫ pullback.fst f f = pullback.fst f f := by
      rw [IsIso.inv_comp_eq, hshdef, pullback.lift_fst]
    rw [this, ← Category.assoc, pullback.lift_fst, Category.id_comp]
  have Obj31 : pullback.lift (𝟙 A) ι (by rw [hιf, Category.id_comp]) ≫ m = f ≫ e.1 := by
    have h1 : (pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm ≫ inv sh) ≫ sh =
        pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h2 : pullback.lift (𝟙 A) ι (by rw [hιf, Category.id_comp]) =
        pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm ≫ inv sh := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc]
        have : inv sh ≫ pullback.fst f f = pullback.fst f f := by rw [IsIso.inv_comp_eq, hshdef, pullback.lift_fst]
        rw [this, pullback.lift_fst]
      · rw [pullback.lift_snd, hιdef, Category.assoc]
    rw [h2]
    have h3 : sh ≫ pullback.snd f f = m := by rw [hshdef, pullback.lift_snd]
    rw [← h3, ← Category.assoc, h1, pullback.lift_snd]
  have Obj18 : pullback.lift ι (𝟙 A) (by rw [hιf, Category.id_comp]) ≫ m = f ≫ e.1 := by
    rw [← COMM, ← Category.assoc]
    have : pullback.lift ι (𝟙 A) (by rw [hιf, Category.id_comp]) ≫ pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm =
        pullback.lift (𝟙 A) ι (by rw [hιf, Category.id_comp]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
    rw [this, Obj31]

  let L : RelativeGroupLaw T' f :=
    { mul := fun t P Q => ⟨pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫ m, by
        rw [Category.assoc, hm1, ← Category.assoc, pullback.lift_fst, P.2]⟩
      one := fun t => ⟨t ≫ e.1, by rw [Category.assoc, e.2, Category.comp_id]⟩
      inv := fun t P => ⟨P.1 ≫ ι, by rw [Category.assoc, hιf, P.2]⟩
      mul_assoc := by
        intro S t x y z
        apply Subtype.ext
        show pullback.lift (pullback.lift x.1 y.1 _ ≫ m) z.1 _ ≫ m = pullback.lift x.1 (pullback.lift y.1 z.1 _ ≫ m) _ ≫ m
        have hw : pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ (pullback.fst f f ≫ f) = z.1 ≫ f := by
          rw [← Category.assoc, pullback.lift_fst, x.2, z.2]
        have hw1 : pullback.lift (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) z.1 hw ≫ p1 = x.1 := by
          rw [hp1, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]
        have hw2 : pullback.lift (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) z.1 hw ≫ p2 = y.1 := by
          rw [hp2, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]
        have hw3 : pullback.lift (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) z.1 hw ≫ p3 = z.1 := by
          rw [hp3, pullback.lift_snd]
        have := congrArg (fun φ => pullback.lift (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) z.1 hw ≫ φ) Obj4
        simp only [← Category.assoc] at this
        convert this using 2
        · apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hw1]
            · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hw2]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hw3]
        · apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hw1]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hw2]
            · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hw3]
      one_mul := by
        intro S t x
        apply Subtype.ext
        show pullback.lift (t ≫ e.1) x.1 _ ≫ m = x.1
        have : pullback.lift (t ≫ e.1) x.1 ((hef t).trans x.2.symm) =
            x.1 ≫ pullback.lift (f ≫ e.1) (𝟙 A) hfe := by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, x.2]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
        rw [this, Category.assoc, U2, Category.comp_id]
      mul_one := by
        intro S t x
        apply Subtype.ext
        show pullback.lift x.1 (t ≫ e.1) _ ≫ m = x.1
        have : pullback.lift x.1 (t ≫ e.1) (x.2.trans (hef t).symm) =
            x.1 ≫ pullback.lift (𝟙 A) (f ≫ e.1) hfe.symm := by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc, x.2]
        rw [this, Category.assoc, U1, Category.comp_id]
      inv_mul_cancel := by
        intro S t x
        apply Subtype.ext
        show pullback.lift (x.1 ≫ ι) x.1 _ ≫ m = t ≫ e.1
        have hxι : (x.1 ≫ ι) ≫ f = t := by rw [Category.assoc, hιf, x.2]
        have : pullback.lift (x.1 ≫ ι) x.1 (hxι.trans x.2.symm) =
            x.1 ≫ pullback.lift ι (𝟙 A) (by rw [hιf, Category.id_comp]) := by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
        rw [this, Category.assoc, Obj18, ← Category.assoc, x.2]
      mul_natural := by
        intro S S' t t' ψ hψ x y
        apply Subtype.ext
        show ψ ≫ (pullback.lift x.1 y.1 _ ≫ m) = pullback.lift (ψ ≫ x.1) (ψ ≫ y.1) _ ≫ m
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd] }
  have hLc : L.IsCommutative := by
    intro S t x y
    apply Subtype.ext
    show pullback.lift x.1 y.1 _ ≫ m = pullback.lift y.1 x.1 _ ≫ m
    conv_lhs => rw [← COMM]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
  have hbundle : AbelianSchemePropertyBundle T' f :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_isNilpotent_ker_of_relativeGroupLaw T' T π hπ hker
      f₀ h₀ f hs hp g hg L
  refine ⟨L, hLc, hbundle, ?_⟩
  intro S t P Q
  show (L₀.mul t P Q).1 ≫ g = pullback.lift (P.1 ≫ g) (Q.1 ≫ g) _ ≫ m
  have : pullback.lift (P.1 ≫ g) (Q.1 ≫ g)
        ((by rw [Category.assoc, hg.w, ← Category.assoc, P.2] : (P.1 ≫ g) ≫ f = t ≫ Spec.map (CommRingCat.ofHom π)).trans
          ((by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]) : (Q.1 ≫ g) ≫ f = t ≫ Spec.map (CommRingCat.ofHom π)).symm) =
      pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫ gAA := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hgAA1, ← Category.assoc, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, hgAA2, ← Category.assoc, pullback.lift_snd]
  rw [this, Category.assoc, hm3', ← Category.assoc, Obj19]
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u
theorem GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    ∃ (L : RelativeGroupLaw T' f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle T' f),
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t f₀),
        (L₀.mul t P Q).1 ≫ g =
          (L.mul (t ≫ Spec.map (CommRingCat.ofHom π))
            ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_isPullback_of_isNilpotent_ker_of_isLocalRing
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

namespace E3Body

theorem mul_val_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {S : Scheme.{u}} {t t' : S ⟶ Spec (CommRingCat.of R)} (h : t = t') (P Q : SchemeHomOver t f) (P' Q' : SchemeHomOver t' f)
    (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) : (L.mul t P Q).1 = (L.mul t' P' Q').1 := by
  subst h
  obtain rfl : P = P' := Subtype.ext hP
  obtain rfl : Q = Q' := Subtype.ext hQ
  rfl

set_option maxHeartbeats 6400000 in

theorem aux (k : ℕ) : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π)) {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative) (h₀ : AbelianSchemePropertyBundle T f₀) {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f) (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (hJ : RingHom.ker π * maximalIdeal T' ^ k = ⊥),
    ∃ (L : RelativeGroupLaw T' f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle T' f),
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t f₀),
        (L₀.mul t P Q).1 ≫ g =
          (L.mul (t ≫ Spec.map (CommRingCat.ofHom π))
            ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := by
  induction k with
  | zero =>
    intro T' T _ _ _ _ π hπ hker A₀ f₀ L₀ hc₀ h₀ A f hs hp g hg hJ
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top] at hJ
    exact GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension T' T π hπ hker
      (by rw [hJ, Ideal.bot_mul]) f₀ L₀ hc₀ h₀ f hs hp g hg
  | succ k ih =>
    intro T' T _ _ _ _ π hπ hker A₀ f₀ L₀ hc₀ h₀ A f hs hp g hg hJ

    have hkertop : RingHom.ker π ≠ ⊤ := by
      intro htop
      obtain ⟨n, hn⟩ := hker
      rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top] at hn
      exact (top_ne_bot hn)
    have hJle : RingHom.ker π * maximalIdeal T' ^ k ≤ RingHom.ker π := Ideal.mul_le_left
    have hJm : RingHom.ker π * maximalIdeal T' ^ k ≤ maximalIdeal T' := hJle.trans (IsLocalRing.le_maximalIdeal hkertop)
    haveI hnt : Nontrivial (T' ⧸ (RingHom.ker π * maximalIdeal T' ^ k)) :=
      Ideal.Quotient.nontrivial_iff.mpr (fun h => (maximalIdeal.isMaximal T').ne_top (top_le_iff.mp (h ▸ hJm)))
    haveI hloc : IsLocalRing (T' ⧸ (RingHom.ker π * maximalIdeal T' ^ k)) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

    have hπJ : ∀ a ∈ RingHom.ker π * maximalIdeal T' ^ k, π a = 0 := fun a ha => hJle ha
    have hfac : (Ideal.Quotient.lift _ π hπJ).comp (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k)) = π :=
      RingHom.ext fun _ => rfl
    have hπ'' : Function.Surjective (Ideal.Quotient.lift _ π hπJ) := by
      intro x; obtain ⟨a, rfl⟩ := hπ x; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    have hkermap : RingHom.ker (Ideal.Quotient.lift _ π hπJ) = (RingHom.ker π).map (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k)) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.mem_map_of_mem _ hx
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        exact ha
    have hker'' : IsNilpotent (RingHom.ker (Ideal.Quotient.lift _ π hπJ)) := by
      obtain ⟨n, hn⟩ := hker
      exact ⟨n, by rw [hkermap, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
    have hJ'' : RingHom.ker (Ideal.Quotient.lift _ π hπJ) * maximalIdeal (T' ⧸ (RingHom.ker π * maximalIdeal T' ^ k)) ^ k = ⊥ := by
      rw [hkermap, ← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective, ← Ideal.map_pow,
        ← Ideal.map_mul, Ideal.map_quotient_self]

    have hSpecπ : Spec.map (CommRingCat.ofHom π) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ π hπJ)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hfac]
    haveI : Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))))) :=
      MorphismProperty.pullback_snd _ _ hs
    haveI : IsProper (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))))) :=
      MorphismProperty.pullback_snd _ _ hp
    have hw : g ≫ f = (f₀ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ π hπJ))) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))) := by
      rw [hg.w, hSpecπ, Category.assoc]
    have hg' := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))))
    have hlift₁ := Limits.pullback.lift_fst g _ hw
    have hlift₂ := Limits.pullback.lift_snd g _ hw
    have hg'' : IsPullback (Limits.pullback.lift g _ hw) f₀
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k)))))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ π hπJ))) := by
      refine IsPullback.of_right ?_ hlift₂ hg'
      rw [hlift₁, ← hSpecπ]
      exact hg

    have hIH := ih (T' ⧸ (RingHom.ker π * maximalIdeal T' ^ k)) T (Ideal.Quotient.lift _ π hπJ) hπ'' hker'' f₀ L₀ hc₀ h₀
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))))) inferInstance inferInstance
      (Limits.pullback.lift g _ hw) hg'' hJ''
    obtain ⟨L'', hc'', hA'', hom''⟩ := hIH
    have hkerq : IsNilpotent (RingHom.ker (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))) := by
      rw [Ideal.mk_ker]
      obtain ⟨n, hn⟩ := hker
      exact ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono hJle n).trans hn.le)⟩
    have hsmallq : RingHom.ker (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k)) * maximalIdeal T' = ⊥ := by
      rw [Ideal.mk_ker, mul_assoc, ← pow_succ, hJ]
    have hGLL := GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension T' (T' ⧸ (RingHom.ker π * maximalIdeal T' ^ k))
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hkerq hsmallq
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π * maximalIdeal T' ^ k))))) L'' hc'' hA''
      f hs hp (Limits.pullback.fst f _) hg'
    obtain ⟨L, hc, hA, hom'⟩ := hGLL
    refine ⟨L, hc, hA, ?_⟩
    intro S t P Q
    have e1 := hom'' t P Q
    have e2 := hom' (t ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ π hπJ)))
      ⟨P.1 ≫ Limits.pullback.lift g _ hw, by rw [Category.assoc, hg''.w, ← Category.assoc, P.2]⟩
      ⟨Q.1 ≫ Limits.pullback.lift g _ hw, by rw [Category.assoc, hg''.w, ← Category.assoc, Q.2]⟩
    calc (L₀.mul t P Q).1 ≫ g
        = ((L₀.mul t P Q).1 ≫ Limits.pullback.lift g _ hw) ≫ Limits.pullback.fst f _ := by rw [Category.assoc, hlift₁]
      _ = _ := by rw [e1]
      _ = _ := e2
      _ = _ := mul_val_congr L (by rw [Category.assoc, ← hSpecπ]) _ _ _ _
            (by show (P.1 ≫ _) ≫ _ = P.1 ≫ g; rw [Category.assoc, hlift₁])
            (by show (Q.1 ≫ _) ≫ _ = Q.1 ≫ g; rw [Category.assoc, hlift₁])

end E3Body

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    ∃ (L : RelativeGroupLaw T' f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle T' f),
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t f₀),
        (L₀.mul t P Q).1 ≫ g =
          (L.mul (t ≫ Spec.map (CommRingCat.ofHom π))
            ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, maximalIdeal T' ^ k = ⊥ := by
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T')
    exact ⟨k, by rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk⟩
  exact E3Body.aux k T' T π hπ hker f₀ L₀ hc₀ h₀ f hs hp g hg (by rw [hk, Ideal.mul_bot])
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_isPullback_of_isNilpotent_ker_of_isLocalRing
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_isPullback_of_isNilpotent_ker_of_isLocalRing
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    ∃ (L : RelativeGroupLaw T' f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle T' f),
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t f₀),
        (L₀.mul t P Q).1 ≫ g =
          (L.mul (t ≫ Spec.map (CommRingCat.ofHom π))
            ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_isPullback_of_isNilpotent_ker_of_isLocalRing.solution
end
