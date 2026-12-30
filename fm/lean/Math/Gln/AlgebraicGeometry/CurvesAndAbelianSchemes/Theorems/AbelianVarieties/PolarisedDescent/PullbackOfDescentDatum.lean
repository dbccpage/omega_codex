import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.Separated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Localization.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.GeometricPointLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FaithfullyFlatAffinePoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianFaithfullyFlatDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_LocallyOfFiniteType_descendsAlong_surjective_inf_flat_inf_quasiCompact

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty AlgebraicGeometry"

theorem solution :
    DescendsAlong (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  refine HasRingHomProperty.descendsAlong (P := @LocallyOfFiniteType) (P' := @Surjective ⊓ @Flat)
    (Q := fun f => f.FiniteType) (Q' := fun f => f.FaithfullyFlat)
    (H₁ := ?_) (H₂ := ?_) RingHom.FiniteType.codescendsAlong_faithfullyFlat
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  · intro R S f hf
    exact (flat_and_surjective_SpecMap_iff f).mp ⟨hf.2, hf.1⟩
end S_AlgebraicGeometry_LocallyOfFiniteType_descendsAlong_surjective_inf_flat_inf_quasiCompact
end FermatProofs
end
section

universe u

open CategoryTheory MorphismProperty AlgebraicGeometry

theorem AlgebraicGeometry.LocallyOfFiniteType.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_LocallyOfFiniteType_descendsAlong_surjective_inf_flat_inf_quasiCompact.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty AlgebraicGeometry"

theorem solution :
    DescendsAlong (@IsProper : MorphismProperty Scheme.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := AlgebraicGeometry.IsSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := AlgebraicGeometry.LocallyOfFiniteType.descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  rw [isProper_eq]
  infer_instance
end S_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
end FermatProofs
end
section

universe u

open CategoryTheory MorphismProperty AlgebraicGeometry

theorem AlgebraicGeometry.IsProper.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@IsProper : MorphismProperty Scheme.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X A' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')}
    (c : A' ⟶ X) (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (hA' : AbelianSchemePropertyBundle S' f') (L : RelativeGroupLaw S f) :
    AbelianSchemePropertyBundle S f := by
  classical
  set ι : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom (algebraMap S S')) with hι

  have hsurjfun : Function.Surjective ι.base := by
    intro x
    obtain ⟨y, hy⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := S') x
    exact ⟨y, hy⟩
  haveI hsurj : Surjective ι := ⟨hsurjfun⟩
  haveI hflat : Flat ι := by
    rw [hι, HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap S S').Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) ι := ⟨⟨hsurj, hflat⟩, inferInstance⟩
  haveI := AlgebraicGeometry.IsProper.descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  haveI : Smooth f' := hA'.smooth
  haveI : IsProper f' := hA'.proper
  refine ⟨?_, ?_, ?_, ⟨L⟩⟩
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hc.flip hQ hA'.smooth
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hc.flip hQ hA'.proper
  ·
    intro s
    obtain ⟨s', hs'⟩ := hsurjfun s

    have hlift : ∀ x : X, f.base x = s → ∃ x' : A', c.base x' = x ∧ f'.base x' = s' := by
      intro x hx
      obtain ⟨z, hz1, hz2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := f) (g := ι) x s'
        (by rw [hx, hs'])
      refine ⟨hc.isoPullback.inv.base z, ?_, ?_⟩
      · change (hc.isoPullback.inv ≫ c).base z = x
        rw [hc.isoPullback_inv_fst]; exact hz1
      · change (hc.isoPullback.inv ≫ f').base z = s'
        rw [hc.isoPullback_inv_snd]; exact hz2
    have heq : f.base ⁻¹' {s} = c.base '' (f'.base ⁻¹' {s'}) := by
      ext x
      constructor
      · intro hx
        obtain ⟨x', h1, h2⟩ := hlift x hx
        exact ⟨x', h2, h1⟩
      · rintro ⟨x', hx', rfl⟩
        change (c ≫ f).base x' = s
        rw [hc.w]
        change ι.base (f'.base x') = s
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx'
        rw [hx', hs']
    rw [heq]
    exact (hA'.connectedFibres s').image _ c.base.hom.continuous.continuousOn
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_faithfullyFlat
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X A' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')}
    (c : A' ⟶ X) (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (hA' : AbelianSchemePropertyBundle S' f') (L : RelativeGroupLaw S f) :
    AbelianSchemePropertyBundle S f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_descendsAlong_surjective_inf_flat_inf_quasiCompact

set_option autoImplicit false

universe u

p2m_open "TensorProduct CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty"

namespace RingHom
p2m_export "RingHom" "Smooth.codescendsAlong_faithfullyFlat locally_of_locally Smooth CodescendsAlong.algebraMap_tensorProduct IsStandardSmoothOfRelativeDimension Etale Flat ext CodescendsAlong smooth_iff_locally_isStandardSmooth isStandardSmoothOfRelativeDimension_algebraMap isStandardSmoothOfRelativeDimension_respectsIso faithfullyFlat_algebraMap_iff locally_of_exists IsStableUnderBaseChange FaithfullyFlat mk CodescendsAlong.mk IsStandardSmoothOfRelativeDimension.isStandardSmooth id smooth_algebraMap locally_stableUnderCompositionWithLocalizationAwayTarget comp locally_respectsIso Locally isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway IsStandardSmooth toAlgebra"
p2m_open "RingHom"

theorem exists_mem_not_isNilpotent {A : Type u} [CommRing A] [Nontrivial A] {s : Set A}
    (hs : Ideal.span s = ⊤) : ∃ h ∈ s, ¬ IsNilpotent h := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hle : Ideal.span s ≤ nilradical A := by
    rw [Ideal.span_le]
    intro x hx
    exact mem_nilradical.mpr (hall x hx)
  rw [hs, top_le_iff] at hle
  have h1 : IsNilpotent (1 : A) := mem_nilradical.mp (hle ▸ Submodule.mem_top)
  obtain ⟨k, hk⟩ := h1
  exact one_ne_zero ((one_pow k).symm.trans hk)

theorem nontrivial_localizationAway {A : Type u} [CommRing A] {h : A} (hh : ¬ IsNilpotent h) :
    Nontrivial (Localization.Away h) := by
  rw [← not_subsingleton_iff_nontrivial,
    IsLocalization.subsingleton_iff (M := Submonoid.powers h) (S := Localization.Away h)]
  rintro ⟨k, hk⟩
  exact hh ⟨k, hk⟩

theorem dsrd_key (n : ℕ) {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Module.FaithfullyFlat R S] [Nontrivial T]
    [Algebra.IsStandardSmooth R T]
    (hST : Locally (IsStandardSmoothOfRelativeDimension n) (algebraMap S (S ⊗[R] T))) :
    Algebra.IsStandardSmoothOfRelativeDimension n R T := by
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R T›
  haveI hmT : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R T :=
    P.isStandardSmoothOfRelativeDimension rfl

  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential P.dimension]

  haveI : Nontrivial (S ⊗[R] T) := inferInstance
  haveI hmA : Algebra.IsStandardSmoothOfRelativeDimension P.dimension S (S ⊗[R] T) := inferInstance

  obtain ⟨s, hs1, hs⟩ := hST
  obtain ⟨h, hh, hnil⟩ := exists_mem_not_isNilpotent hs1
  haveI : Nontrivial (Localization.Away h) := nontrivial_localizationAway hnil

  have hn : Algebra.IsStandardSmoothOfRelativeDimension n S (Localization.Away h) := by
    have := hs h hh
    rwa [← IsScalarTower.algebraMap_eq, isStandardSmoothOfRelativeDimension_algebraMap] at this

  have hm : Algebra.IsStandardSmoothOfRelativeDimension (0 + P.dimension) S (Localization.Away h) := by
    haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 (S ⊗[R] T) (Localization.Away h) :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away h
    exact Algebra.IsStandardSmoothOfRelativeDimension.trans (P.dimension) 0 S (S ⊗[R] T)
      (Localization.Away h)

  haveI : Algebra.IsStandardSmooth S (Localization.Away h) := by
    haveI := hn
    exact Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have h1 := (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth n).mp hn
  have h2 := (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth
    (0 + P.dimension)).mp hm
  have : ((0 + P.dimension : ℕ) : Cardinal) = n := h2.symm.trans h1
  simpa using this

theorem locally_baseChange_localizationAway (n : ℕ) {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (g : T)
    (hST : Locally (IsStandardSmoothOfRelativeDimension n) (algebraMap S (S ⊗[R] T))) :
    Locally (IsStandardSmoothOfRelativeDimension n)
      (algebraMap S (S ⊗[R] Localization.Away g)) := by
  letI alg : Algebra (S ⊗[R] T) (S ⊗[R] Localization.Away g) :=
    (Algebra.TensorProduct.map (AlgHom.id S S)
      (IsScalarTower.toAlgHom R T (Localization.Away g))).toRingHom.toAlgebra
  have halg : algebraMap (S ⊗[R] T) (S ⊗[R] Localization.Away g) =
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (IsScalarTower.toAlgHom R T (Localization.Away g))).toRingHom := rfl
  haveI : IsScalarTower S (S ⊗[R] T) (S ⊗[R] Localization.Away g) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show algebraMap S (S ⊗[R] Localization.Away g) x =
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (IsScalarTower.toAlgHom R T (Localization.Away g))) (algebraMap S (S ⊗[R] T) x)
      rw [AlgHom.commutes]
  have H : (algebraMap (S ⊗[R] T) (S ⊗[R] Localization.Away g)).comp
        Algebra.TensorProduct.includeRight.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap T (Localization.Away g)) := by
    ext t
    simp [halg, Algebra.TensorProduct.map_tmul]
  have hloc := IsLocalization.tensorProduct_tensorProduct_right R S (Submonoid.powers g)
    (Localization.Away g) H
  rw [Submonoid.map_powers] at hloc
  haveI : IsLocalization.Away ((Algebra.TensorProduct.includeRight (R := R) (A := S)) g)
      (S ⊗[R] Localization.Away g) := hloc
  have key := locally_stableUnderCompositionWithLocalizationAwayTarget
    (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway (n := n)).2
    (S ⊗[R] Localization.Away g) ((Algebra.TensorProduct.includeRight (R := R) (A := S)) g)
    (algebraMap S (S ⊗[R] T)) hST
  rwa [← IsScalarTower.algebraMap_eq] at key

theorem locally_isStandardSmoothOfRelativeDimension_codescendsAlong (n : ℕ) :
    CodescendsAlong (Locally (IsStandardSmoothOfRelativeDimension n)) FaithfullyFlat := by
  refine CodescendsAlong.mk _ (locally_respectsIso isStandardSmoothOfRelativeDimension_respectsIso)
    fun R S T _ _ _ _ _ hS hST => ?_
  haveI : Module.FaithfullyFlat R S := (faithfullyFlat_algebraMap_iff).mp hS

  have hsmST : (algebraMap S (S ⊗[R] T)).Smooth :=
    smooth_iff_locally_isStandardSmooth.mpr
      (locally_of_locally
        (fun {_ _} _ _ {f} hf => IsStandardSmoothOfRelativeDimension.isStandardSmooth n f hf) hST)
  haveI : Algebra.Smooth R T :=
    smooth_algebraMap.mp
      (CodescendsAlong.algebraMap_tensorProduct (hPQ := Smooth.codescendsAlong_faithfullyFlat)
        (h := hS) (H := hsmST))

  choose g hg hgsm using fun q : PrimeSpectrum T =>
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q.asIdeal
  refine locally_of_exists isStandardSmoothOfRelativeDimension_respectsIso (algebraMap R T) g ?_
    (fun q => Localization.Away (g q)) fun q => ?_
  ·
    by_contra htop
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  ·
    rw [← IsScalarTower.algebraMap_eq, isStandardSmoothOfRelativeDimension_algebraMap]
    haveI := hgsm q
    haveI : Nontrivial (Localization.Away (g q)) := by
      refine nontrivial_localizationAway fun ⟨k, hk⟩ => hg q ?_
      exact q.isPrime.mem_of_pow_mem k (hk ▸ q.asIdeal.zero_mem)
    exact dsrd_key n (locally_baseChange_localizationAway n (g q) hST)

end RingHom

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective SmoothOfRelativeDimension HasRingHomProperty.descendsAlong IsLocalIso QuasiCompact IsLocalIso.le_of_isZariskiLocalAtSource Scheme Smooth Flat smoothOfRelativeDimension_isStableUnderBaseChange Etale flat_and_surjective_SpecMap_iff HasRingHomProperty"
p2m_open "AlgebraicGeometry"

theorem smoothOfRelativeDimension_descendsAlong (n : ℕ) :
    DescendsAlong (@SmoothOfRelativeDimension n : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  haveI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  refine HasRingHomProperty.descendsAlong (P := @SmoothOfRelativeDimension n)
    (P' := @Surjective ⊓ @Flat)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
    (Q' := fun f => f.FaithfullyFlat)
    (H₁ := ?_) (H₂ := ?_) (RingHom.locally_isStandardSmoothOfRelativeDimension_codescendsAlong n)
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  · intro R S f hf
    exact (flat_and_surjective_SpecMap_iff f).mp ⟨hf.2, hf.1⟩

end AlgebraicGeometry

open CategoryTheory _root_.CategoryTheory.MorphismProperty _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_descendsAlong_surjective_inf_flat_inf_quasiCompact.AlgebraicGeometry in
theorem solution (n : ℕ) :
    DescendsAlong (@SmoothOfRelativeDimension n : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  AlgebraicGeometry.smoothOfRelativeDimension_descendsAlong n
end S_AlgebraicGeometry_SmoothOfRelativeDimension_descendsAlong_surjective_inf_flat_inf_quasiCompact
end FermatProofs
end
section

universe u

open CategoryTheory MorphismProperty AlgebraicGeometry

theorem AlgebraicGeometry.SmoothOfRelativeDimension.descendsAlong_surjective_inf_flat_inf_quasiCompact
    (n : ℕ) :
    DescendsAlong (@SmoothOfRelativeDimension n : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_descendsAlong_surjective_inf_flat_inf_quasiCompact.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_level_indep_and_span_of_isPullback_of_faithfullyFlat

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_level_indep_and_span_of_isPullback_of_faithfullyFlat.GoodReductionJacobian"
open scoped TensorProduct

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw RelativeGroupLaw.nsmul_succ"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "finComb pointGroup mul_inv_cancel mul_assoc mul_one one mul_natural one_mul mul nsmul nsmul_succ"
namespace LevelDescentAux
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

section Hom

variable {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {A₁ A₂ T₁ T₂ : Scheme.{u}}
  {f₁ : A₁ ⟶ Spec (CommRingCat.of R₁)} {f₂ : A₂ ⟶ Spec (CommRingCat.of R₂)}
  (L₁ : RelativeGroupLaw R₁ f₁) (L₂ : RelativeGroupLaw R₂ f₂)
  (t₁ : T₁ ⟶ Spec (CommRingCat.of R₁)) (t₂ : T₂ ⟶ Spec (CommRingCat.of R₂))
  (φ : SchemeHomOver t₁ f₁ → SchemeHomOver t₂ f₂)
  (hmul : ∀ x y, φ (L₁.mul t₁ x y) = L₂.mul t₂ (φ x) (φ y))

include hmul

lemma map_one : φ (L₁.one t₁) = L₂.one t₂ := by
  letI := L₂.pointGroup t₂
  have h : φ (L₁.one t₁) * φ (L₁.one t₁) = φ (L₁.one t₁) := by
    change L₂.mul t₂ _ _ = _
    rw [← hmul, L₁.one_mul]
  calc φ (L₁.one t₁) = φ (L₁.one t₁) * φ (L₁.one t₁) * (φ (L₁.one t₁))⁻¹ := by
        rw [_root_.mul_assoc, _root_.mul_inv_cancel, _root_.mul_one]
    _ = 1 := by rw [h, _root_.mul_inv_cancel]

lemma map_nsmul (n : ℕ) (x : SchemeHomOver t₁ f₁) : φ (L₁.nsmul t₁ n x) = L₂.nsmul t₂ n (φ x) := by
  induction n with
  | zero => exact map_one L₁ L₂ t₁ t₂ φ hmul
  | succ n ih => rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ, hmul, ih]

lemma map_finComb {m : ℕ} (x : Fin m → SchemeHomOver t₁ f₁) (e : Fin m → ℕ) :
    φ (L₁.finComb t₁ x e) = L₂.finComb t₂ (fun i => φ (x i)) e := by
  letI i₁ := L₁.pointGroup t₁
  letI i₂ := L₂.pointGroup t₂
  let Φ : SchemeHomOver t₁ f₁ →* SchemeHomOver t₂ f₂ := MonoidHom.mk' φ hmul
  change Φ (List.ofFn fun i => x i ^ e i).prod = (List.ofFn fun i => φ (x i) ^ e i).prod
  rw [map_list_prod, List.map_ofFn]
  congr 1
  exact congrArg List.ofFn (funext fun i => by
    change Φ (x i ^ e i) = φ (x i) ^ e i
    rw [map_pow]; rfl)

end Hom

end GoodReductionJacobian.RelativeGroupLaw.LevelDescentAux

open GoodReductionJacobian.RelativeGroupLaw.LevelDescentAux in
theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X A' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (c : A' ⟶ X) (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (hcmul : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' f'),
      (L'.mul t' x y).1 ≫ c =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')))
          ⟨x.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, y.2]⟩).1)
    {m : ℕ} (n : ℕ) (P : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f)
    (P' : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of S'))) f')
    (hP : ∀ i, (P' i).1 ≫ c = Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ (P i).1)
    (hindep' : ∀ (K : Type u) [Field K] [IsAlgClosed K] (sK : S' →+* K) (c₁ c₂ : Fin m → Fin n),
      L'.finComb (Spec.map (CommRingCat.ofHom sK))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sK)) (Category.comp_id _) (P' i)) (fun i => (c₁ i : ℕ)) =
        L'.finComb (Spec.map (CommRingCat.ofHom sK))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sK)) (Category.comp_id _) (P' i)) (fun i => (c₂ i : ℕ)) →
        c₁ = c₂)
    (hspan' : ∀ (K : Type u) [Field K] [IsAlgClosed K] (sK : S' →+* K) (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sK)) f'),
      L'.nsmul (Spec.map (CommRingCat.ofHom sK)) n Q = L'.one (Spec.map (CommRingCat.ofHom sK)) →
        ∃ e : Fin m → Fin n,
          L'.finComb (Spec.map (CommRingCat.ofHom sK))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sK)) (Category.comp_id _) (P' i)) (fun i => (e i : ℕ)) = Q) :
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) (c₁ c₂ : Fin m → Fin n),
      L.finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c₁ i : ℕ)) =
        L.finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c₂ i : ℕ)) →
        c₁ = c₂) ∧
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f),
      L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
        ∃ e : Fin m → Fin n,
          L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (e i : ℕ)) = Q) := by
  classical
  set ι : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom (algebraMap S S')) with hι

  have main : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (sK : S' →+* K) (jj : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
        (hB : jj ≫ Spec.map (CommRingCat.ofHom sk) = Spec.map (CommRingCat.ofHom sK) ≫ ι),
        (∀ q₁ q₂ : Spec (CommRingCat.of k) ⟶ X, jj ≫ q₁ = jj ≫ q₂ → q₁ = q₂) := by
    intro k _ _ sk
    obtain ⟨K, _, _, j, sK, hsK⟩ := Module.FaithfullyFlat.exists_ringHom_isAlgClosed_comp_algebraMap_eq S' k sk
    refine ⟨K, inferInstance, inferInstance, sK, Spec.map (CommRingCat.ofHom j), ?_, ?_⟩
    · rw [hι, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun r : S →+* K => Spec.map (CommRingCat.ofHom r)) hsK.symm
    ·
      intro q₁ q₂ h
      letI : Algebra k K := j.toAlgebra
      haveI : Module.FaithfullyFlat k K := inferInstance
      have hcof : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[k] K)) ≫
            Spec.map (CommRingCat.ofHom j) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : K →ₐ[k] K ⊗[k] K).toRingHom) ≫
            Spec.map (CommRingCat.ofHom j) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext a
        change Algebra.TensorProduct.includeLeftRingHom (algebraMap k K a) =
          (Algebra.TensorProduct.includeRight : K →ₐ[k] K ⊗[k] K) (algebraMap k K a)
        rw [AlgHom.commutes]
        exact (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] K).commutes a
      have hex := AlgebraicGeometry.existsUnique_specMap_comp_eq_of_faithfullyFlat (B := k) (B' := K)
        (Spec.map (CommRingCat.ofHom j) ≫ q₂) (by rw [← Category.assoc, ← Category.assoc, hcof])
      exact hex.unique h rfl
  refine ⟨?_, ?_⟩
  ·
    intro k _ _ sk c₁ c₂ heq
    obtain ⟨K, _, _, sK, jj, hB, hinj⟩ := main k sk

    set tk := Spec.map (CommRingCat.ofHom sk) with htk
    set tK' := Spec.map (CommRingCat.ofHom sK) with htK'
    let α : SchemeHomOver tk f → SchemeHomOver (tK' ≫ ι) f := fun Q => schemeHomOverComp jj hB Q
    let β : SchemeHomOver tK' f' → SchemeHomOver (tK' ≫ ι) f :=
      fun Q' => ⟨Q'.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, Q'.2]⟩
    have hαmul : ∀ x y, α (L.mul tk x y) = L.mul (tK' ≫ ι) (α x) (α y) := fun x y => L.mul_natural _ _ jj hB x y
    have hβmul : ∀ x y, β (L'.mul tK' x y) = L.mul (tK' ≫ ι) (β x) (β y) := fun x y => Subtype.ext (hcmul tK' x y)
    have hβinj : Function.Injective β := by
      intro x y h
      apply Subtype.ext
      apply hc.hom_ext
      · exact congrArg Subtype.val h
      · rw [x.2, y.2]

    have hPP : ∀ i, α (schemeHomOverComp tk (Category.comp_id _) (P i)) = β (schemeHomOverComp tK' (Category.comp_id _) (P' i)) := by
      intro i
      apply Subtype.ext
      change jj ≫ (tk ≫ (P i).1) = (tK' ≫ (P' i).1) ≫ c
      rw [Category.assoc, hP i, ← Category.assoc jj, hB, Category.assoc]

    have h1 := congrArg α heq
    rw [map_finComb L L tk (tK' ≫ ι) α hαmul, map_finComb L L tk (tK' ≫ ι) α hαmul] at h1
    simp only [hPP] at h1
    rw [← map_finComb L' L tK' (tK' ≫ ι) β hβmul, ← map_finComb L' L tK' (tK' ≫ ι) β hβmul] at h1
    exact hindep' K sK c₁ c₂ (hβinj h1)
  ·
    intro k _ _ sk
    set tk := Spec.map (CommRingCat.ofHom sk) with htk
    intro Q hQ
    obtain ⟨K, _, _, sK, jj, hB, hinj⟩ := main k sk
    set tK' := Spec.map (CommRingCat.ofHom sK) with htK'
    let α : SchemeHomOver tk f → SchemeHomOver (tK' ≫ ι) f := fun Q => schemeHomOverComp jj hB Q
    let β : SchemeHomOver tK' f' → SchemeHomOver (tK' ≫ ι) f :=
      fun Q' => ⟨Q'.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, Q'.2]⟩
    have hαmul : ∀ x y, α (L.mul tk x y) = L.mul (tK' ≫ ι) (α x) (α y) := fun x y => L.mul_natural _ _ jj hB x y
    have hβmul : ∀ x y, β (L'.mul tK' x y) = L.mul (tK' ≫ ι) (β x) (β y) := fun x y => Subtype.ext (hcmul tK' x y)
    have hβinj : Function.Injective β := by
      intro x y h
      apply Subtype.ext
      apply hc.hom_ext
      · exact congrArg Subtype.val h
      · rw [x.2, y.2]
    have hαinj : Function.Injective α := by
      intro x y h
      apply Subtype.ext
      exact hinj x.1 y.1 (congrArg Subtype.val h)
    have hPP : ∀ i, α (schemeHomOverComp tk (Category.comp_id _) (P i)) = β (schemeHomOverComp tK' (Category.comp_id _) (P' i)) := by
      intro i
      apply Subtype.ext
      change jj ≫ (tk ≫ (P i).1) = (tK' ≫ (P' i).1) ≫ c
      rw [Category.assoc, hP i, ← Category.assoc jj, hB, Category.assoc]

    let Q' : SchemeHomOver tK' f' :=
      ⟨hc.lift (α Q).1 tK' (α Q).2, hc.lift_snd _ _ _⟩
    have hβQ' : β Q' = α Q := Subtype.ext (hc.lift_fst _ _ _)

    have hQ' : L'.nsmul tK' n Q' = L'.one tK' := by
      apply hβinj
      rw [map_nsmul L' L tK' (tK' ≫ ι) β hβmul, map_one L' L tK' (tK' ≫ ι) β hβmul, hβQ',
        ← map_nsmul L L tk (tK' ≫ ι) α hαmul, hQ, map_one L L tk (tK' ≫ ι) α hαmul]
    obtain ⟨e, he⟩ := hspan' K sK Q' hQ'
    refine ⟨e, hαinj ?_⟩
    rw [map_finComb L L tk (tK' ≫ ι) α hαmul]
    simp only [hPP]
    rw [← map_finComb L' L tK' (tK' ≫ ι) β hβmul, he, hβQ']
end S_GoodReductionJacobian_RelativeGroupLaw_level_indep_and_span_of_isPullback_of_faithfullyFlat
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.level_indep_and_span_of_isPullback_of_faithfullyFlat
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X A' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (c : A' ⟶ X) (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (hcmul : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' f'),
      (L'.mul t' x y).1 ≫ c =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')))
          ⟨x.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, y.2]⟩).1)
    {m : ℕ} (n : ℕ) (P : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f)
    (P' : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of S'))) f')
    (hP : ∀ i, (P' i).1 ≫ c = Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ (P i).1)
    (hindep' : ∀ (K : Type u) [Field K] [IsAlgClosed K] (sK : S' →+* K) (c₁ c₂ : Fin m → Fin n),
      L'.finComb (Spec.map (CommRingCat.ofHom sK))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sK)) (Category.comp_id _) (P' i)) (fun i => (c₁ i : ℕ)) =
        L'.finComb (Spec.map (CommRingCat.ofHom sK))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sK)) (Category.comp_id _) (P' i)) (fun i => (c₂ i : ℕ)) →
        c₁ = c₂)
    (hspan' : ∀ (K : Type u) [Field K] [IsAlgClosed K] (sK : S' →+* K) (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sK)) f'),
      L'.nsmul (Spec.map (CommRingCat.ofHom sK)) n Q = L'.one (Spec.map (CommRingCat.ofHom sK)) →
        ∃ e : Fin m → Fin n,
          L'.finComb (Spec.map (CommRingCat.ofHom sK))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sK)) (Category.comp_id _) (P' i)) (fun i => (e i : ℕ)) = Q) :
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) (c₁ c₂ : Fin m → Fin n),
      L.finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c₁ i : ℕ)) =
        L.finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c₂ i : ℕ)) →
        c₁ = c₂) ∧
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f),
      L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
        ∃ e : Fin m → Fin n,
          L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (e i : ℕ)) = Q) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_level_indep_and_span_of_isPullback_of_faithfullyFlat.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_of_descent_of_faithfullyFlat
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_of_descent_of_faithfullyFlat.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"
open scoped TensorProduct

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective SmoothOfRelativeDimension IsProper Scheme.Modules.pullback QuasiCompact Spec Spec.map Scheme Smooth Flat HasRingHomProperty.Spec_iff Scheme.Modules HasRingHomProperty Scheme.Modules.geomFibreH0Finrank PolarisedAbelianScheme PolarisedAbelianScheme.IsPullback Scheme.Modules.IsInvertible Scheme.Modules.ClosedImmersionBySections SmoothOfRelativeDimension.descendsAlong_surjective_inf_flat_inf_quasiCompact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq existsUnique_specMap_comp_eq_of_faithfullyFlat Scheme.Modules.geomFibreH0Finrank_comp_eq Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback"
namespace StructureDescentAux
p2m_open "AlgebraicGeometry"

universe u

variable {S : Type u} [CommRing S] {S' : Type u} [CommRing S'] [Algebra S S']
variable {X A' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')}

lemma nsmul_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
    (n : ℕ) (x : SchemeHomOver t₁ f) (y : SchemeHomOver t₂ f) (hxy : x.1 = y.1) :
    (L.nsmul t₁ n x).1 = (L.nsmul t₂ n y).1 := by
  subst h; cases x; cases y; cases hxy; rfl

lemma one_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂) :
    (L.one t₁).1 = (L.one t₂).1 := by
  subst h; rfl

lemma one_comp (c : A' ⟶ X) (hc : CategoryTheory.IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (hcmul : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' f'),
      (L'.mul t' x y).1 ≫ c =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')))
          ⟨x.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, y.2]⟩).1)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    (L'.one t').1 ≫ c = (L.one (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')))).1 := by
  letI := L.pointGroup (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')))
  let e : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))) f :=
    ⟨(L'.one t').1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, (L'.one t').2]⟩
  have h : e * e = e := by
    apply Subtype.ext
    change (L.mul _ e e).1 = e.1
    have := hcmul t' (L'.one t') (L'.one t')
    rw [L'.one_mul] at this
    exact this.symm
  have he : e = 1 := by
    calc e = e * e * e⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = e * e⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel e
  exact congrArg Subtype.val he

lemma nsmul_comp (c : A' ⟶ X) (hc : CategoryTheory.IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (hcmul : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' f'),
      (L'.mul t' x y).1 ≫ c =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')))
          ⟨x.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, y.2]⟩).1)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (n : ℕ) (x : SchemeHomOver t' f') :
    (L'.nsmul t' n x).1 ≫ c =
      (L.nsmul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))) n
        ⟨x.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, x.2]⟩).1 := by
  induction n with
  | zero => exact one_comp c hc L L' hcmul t'
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ, hcmul]
    congr 1
    apply congrArg (fun z => L.mul _ z _)
    exact Subtype.ext ih

end AlgebraicGeometry.StructureDescentAux

open AlgebraicGeometry.StructureDescentAux in
theorem solution
    {g d n : ℕ} {S : Type} [CommRing S]
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u' : PolarisedAbelianScheme g d n S')
    (v'' : PolarisedAbelianScheme g d n (S' ⊗[S] S')) (a₁ a₂ : v''.A ⟶ u'.A)
    (ha₁ : CategoryTheory.IsPullback a₁ v''.f u'.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : CategoryTheory.IsPullback a₂ v''.f u'.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (fst_map_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (x y : SchemeHomOver t' v''.f),
      (v''.L.mul t' x y).1 ≫ a₁ =
        (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom))
          ⟨x.1 ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, y.2]⟩).1)
    (snd_map_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (x y : SchemeHomOver t' v''.f),
      (v''.L.mul t' x y).1 ≫ a₂ =
        (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom))
          ⟨x.1 ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, y.2]⟩).1)
    (ha₁P : ∀ i, (v''.P i).1 ≫ a₁ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1)
    (ha₂P : ∀ i, (v''.P i).1 ≫ a₂ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1)

    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of S)) (c : u'.A ⟶ X)
    (hc : CategoryTheory.IsPullback c u'.f f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (hca : a₁ ≫ c = a₂ ≫ c)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hLva : Scheme.Modules.ClosedImmersionBySections L f)
    (hcL : Nonempty ((Scheme.Modules.pullback c).obj L ≅ u'.pol)) :
    ∃ u : PolarisedAbelianScheme g d n S, ∃ (hA : u.A = X), PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' := by
  classical
  set ι : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom (algebraMap S S')) with hι

  have hsurjfun : Function.Surjective ι.base := by
    intro x
    obtain ⟨y, hy⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := S') x
    exact ⟨y, hy⟩
  haveI hsurj : Surjective ι := ⟨hsurjfun⟩
  haveI hflat : Flat ι := by
    rw [hι, HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap S S').Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) ι := ⟨⟨hsurj, hflat⟩, inferInstance⟩
  have hcoface : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫ ι =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ ι := by
    rw [hι, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext s
    change Algebra.TensorProduct.includeLeftRingHom (algebraMap S S' s) =
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S') (algebraMap S S' s)
    rw [AlgHom.commutes]
    exact (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').commutes s

  obtain ⟨LX, hcmul, hcomm⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_relativeGroupLaw_comp_eq_mul_of_isPullback_of_faithfullyFlat
      S' f u'.f c hc v''.f a₁ a₂ ha₁ ha₂ hca u'.L v''.L fst_map_mul snd_map_mul

  have hbundle : AbelianSchemePropertyBundle S f :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_faithfullyFlat S' c hc u'.bundle LX

  haveI : Smooth u'.f := u'.bundle.smooth
  have hrel' : SmoothOfRelativeDimension g u'.f :=
    GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq u'.L g u'.dim_fibre
  haveI := AlgebraicGeometry.SmoothOfRelativeDimension.descendsAlong_surjective_inf_flat_inf_quasiCompact.{0} g
  have hrel : SmoothOfRelativeDimension g f :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @SmoothOfRelativeDimension g)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hc.flip hQ hrel'
  have hdim : ∀ s : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g := fun s =>
    AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f g s
      (hbundle.connectedFibres s).nonempty

  have key : ∀ i, Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫ ((u'.P i).1 ≫ c) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ ((u'.P i).1 ≫ c) := by
    intro i
    rw [← Category.assoc, ← Category.assoc]
    have e1 : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫ (u'.P i).1 =
        (v''.P i).1 ≫ a₁ := (ha₁P i).symm
    have e2 : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1 =
        (v''.P i).1 ≫ a₂ := (ha₂P i).symm
    rw [e1, e2, Category.assoc, Category.assoc, hca]
  have hPd : ∀ i, ∃ p : Spec (CommRingCat.of S) ⟶ X, ι ≫ p = (u'.P i).1 ≫ c := fun i =>
    (AlgebraicGeometry.existsUnique_specMap_comp_eq_of_faithfullyFlat ((u'.P i).1 ≫ c) (key i)).exists
  choose p hp using hPd

  have huniq : ∀ {Y : Scheme.{0}} (q₁ q₂ : Spec (CommRingCat.of S) ⟶ Y), ι ≫ q₁ = ι ≫ q₂ → q₁ = q₂ := by
    intro Y q₁ q₂ h
    have hex := AlgebraicGeometry.existsUnique_specMap_comp_eq_of_faithfullyFlat (B := S) (B' := S') (ι ≫ q₂)
      (by rw [← Category.assoc, ← Category.assoc, hcoface])
    exact hex.unique h rfl
  have hpf : ∀ i, p i ≫ f = 𝟙 _ := by
    intro i
    apply huniq
    rw [← Category.assoc, hp i, Category.assoc, hc.w, ← Category.assoc, (u'.P i).2, Category.id_comp, Category.comp_id]
  let P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f := fun i => ⟨p i, hpf i⟩
  have hPc : ∀ i, (u'.P i).1 ≫ c = ι ≫ (P i).1 := fun i => (hp i).symm

  have hPt : ∀ i, LX.nsmul (𝟙 _) n (P i) = LX.one (𝟙 _) := by
    intro i
    apply Subtype.ext
    apply huniq

    have h1 : ι ≫ (LX.nsmul (𝟙 _) n (P i)).1 = (LX.nsmul (ι ≫ 𝟙 _) n (schemeHomOverComp ι rfl (P i))).1 := by
      rw [← LX.nsmul_natural (𝟙 _) (ι ≫ 𝟙 _) ι rfl n (P i)]; rfl
    have h2 : (LX.nsmul (ι ≫ 𝟙 _) n (schemeHomOverComp ι rfl (P i))).1 =
        (LX.nsmul (𝟙 _ ≫ ι) n ⟨(u'.P i).1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, (u'.P i).2]⟩).1 :=
      nsmul_val_congr LX (by simp) n _ _ (by rw [schemeHomOverComp_coe]; exact (hPc i).symm)
    have h3 := nsmul_comp c hc LX u'.L hcmul (𝟙 _) n (u'.P i)
    have h4 : ι ≫ (LX.one (𝟙 _)).1 = (LX.one (ι ≫ 𝟙 _)).1 := by
      rw [← LX.one_natural (𝟙 _) (ι ≫ 𝟙 _) ι rfl]; rfl
    rw [h1, h2, ← h3, u'.P_torsion i, one_comp c hc LX u'.L hcmul, h4]
    exact one_val_congr LX (by simp [hι])

  obtain ⟨hind, hspan⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.level_indep_and_span_of_isPullback_of_faithfullyFlat
      S' LX u'.L c hc hcmul n P u'.P hPc u'.P_indep u'.P_span

  haveI : IsProper f := hbundle.proper
  have polarization_condition : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k), Scheme.Modules.geomFibreH0Finrank f L k sk = d := by
    intro k _ _ sk
    obtain ⟨K, _, _, j, sK, hsK⟩ := Module.FaithfullyFlat.exists_ringHom_isAlgClosed_comp_algebraMap_eq S' k sk
    rw [← AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_comp_eq f L hL k K sk j, ← hsK,
      ← AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback (algebraMap S S') f u'.f c hc L u'.pol
        hcL.some K sK]
    exact u'.pol_finrank K sK

  refine ⟨⟨X, f, LX, hcomm u'.comm, hbundle, hdim, P, hPt, hind, hspan, L, hL, hLva, polarization_condition⟩, rfl, c, hc, ?_, hPc, hcL⟩
  intro T t' x y
  exact hcmul t' x y
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_of_descent_of_faithfullyFlat
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback_of_descent_of_faithfullyFlat
    {g d n : ℕ} {S : Type} [CommRing S]
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u' : PolarisedAbelianScheme g d n S')
    (v'' : PolarisedAbelianScheme g d n (S' ⊗[S] S')) (a₁ a₂ : v''.A ⟶ u'.A)
    (ha₁ : CategoryTheory.IsPullback a₁ v''.f u'.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : CategoryTheory.IsPullback a₂ v''.f u'.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (fst_map_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (x y : SchemeHomOver t' v''.f),
      (v''.L.mul t' x y).1 ≫ a₁ =
        (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom))
          ⟨x.1 ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, y.2]⟩).1)
    (snd_map_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (x y : SchemeHomOver t' v''.f),
      (v''.L.mul t' x y).1 ≫ a₂ =
        (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom))
          ⟨x.1 ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, y.2]⟩).1)
    (ha₁P : ∀ i, (v''.P i).1 ≫ a₁ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1)
    (ha₂P : ∀ i, (v''.P i).1 ≫ a₂ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1)

    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of S)) (c : u'.A ⟶ X)
    (hc : CategoryTheory.IsPullback c u'.f f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (hca : a₁ ≫ c = a₂ ≫ c)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hLva : Scheme.Modules.ClosedImmersionBySections L f)
    (hcL : Nonempty ((Scheme.Modules.pullback c).obj L ≅ u'.pol)) :
    ∃ u : PolarisedAbelianScheme g d n S, ∃ (hA : u.A = X), PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_of_descent_of_faithfullyFlat.solution
end
