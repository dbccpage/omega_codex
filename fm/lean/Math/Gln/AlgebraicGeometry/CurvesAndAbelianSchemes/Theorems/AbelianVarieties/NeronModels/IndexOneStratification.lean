import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.SmoothnessDefect
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.AffineChartOfPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section

namespace FermatProofs.IndexOneVanishingIdealClosure

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (S : Set X)
    (hS : ∀ s ∈ S, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.1 (IsLocalRing.closedPoint R') = s)
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ closure S})
    ∀ g : Γ(X, U),
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : Γ(X, U) →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J := by
  letI : Algebra R Γ(X, U) :=
    ((X.presheaf.map (homOfLE le_top).op).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
  intro J g hg
  rw [PrimeSpectrum.mem_vanishingIdeal]
  rintro 𝔭 ⟨y, hy, rfl⟩

  let Z : Set U := {z : U | g ∈ (hU.primeIdealOf z).asIdeal}
  have hZ : IsClosed Z := by
    have : Z = hU.isoSpec.hom.base ⁻¹' PrimeSpectrum.zeroLocus {g} := by
      ext z
      change g ∈ (hU.isoSpec.hom.base z).asIdeal ↔ ({g} : Set Γ(X, U)) ⊆ ((hU.isoSpec.hom.base z).asIdeal : Set Γ(X, U))
      rw [Set.singleton_subset_iff]
      rfl
    rw [this]
    exact (PrimeSpectrum.isClosed_zeroLocus _).preimage hU.isoSpec.hom.base.hom.continuous

  let A : Set U := {s : U | (s : X) ∈ S}
  have hAZ : A ⊆ Z := by
    intro s hs
    obtain ⟨R', _, _, _, _, _, hR', x, hx⟩ := hS s.1 hs
    have hxU : x.1 (IsLocalRing.closedPoint R') ∈ U := by rw [hx]; exact s.2
    obtain ⟨c, hc⟩ :=
      NeronModelInfra.exists_algHom_comap_maximalIdeal_eq_primeIdealOf_of_apply_closedPoint_mem f R' x U hU hxU
    have hs' : (⟨x.1 (IsLocalRing.closedPoint R'), hxU⟩ : U) = s := Subtype.ext hx
    have hJc : J ≤ (IsLocalRing.maximalIdeal R').comap c := by
      rw [hc]
      intro j hj
      rw [PrimeSpectrum.mem_vanishingIdeal] at hj
      exact hj _ ⟨_, by rw [hs']; exact subset_closure hs, rfl⟩
    have := hg R' hR' c hJc
    rw [hc, hs'] at this
    exact this

  have hyA : y ∈ closure A := by
    have hind : Topology.IsInducing ((↑) : U → X) := Topology.IsInducing.subtypeVal
    have key : y ∈ ((↑) : U → X) ⁻¹' closure (((↑) : U → X) '' A) := by
      rw [Set.mem_preimage]
      refine closure_mono ?_ (show (y : X) ∈ closure ((U : Set X) ∩ S) from U.2.inter_closure ⟨y.2, hy⟩)
      rintro _ ⟨hzU, hzS⟩
      exact ⟨⟨_, hzU⟩, hzS, rfl⟩
    exact (hind.closure_eq_preimage_closure_image A).symm ▸ key
  exact hZ.closure_subset_iff.mpr hAZ hyA
end IndexOneVanishingIdealClosure
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~exists_algHom_comap_maximalIdeal_eq_primeIdealOf_of_apply_closedPoint_mem TensorProduct"

universe u

theorem NeronModelInfra.mem_vanishingIdeal_closure_of_forall_indexOne_algHom
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (S : Set X)
    (hS : ∀ s ∈ S, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.1 (IsLocalRing.closedPoint R') = s)
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ closure S})
    ∀ g : Γ(X, U),
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : Γ(X, U) →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J := by p2m_exact_reverting @_root_.FermatProofs.IndexOneVanishingIdealClosure.solution
end
section
namespace FermatProofs.SmoothFreeLocusBasicOpen

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

namespace GoodLocalises29

open TensorProduct

theorem core_smooth {R k A A' : Type u} [CommRing R] [CommRing k] [CommRing A] [CommRing A']
    [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    [Algebra R A] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A'] (h : A) [IsLocalization.Away h A']
    (J : Ideal A) (J' : Ideal A') (hJ' : J' = J.map (algebraMap A A')) (hle : J ≤ J'.comap (algebraMap A A'))
    (φ : k →+* A ⧸ J) (hφ : φ.comp (algebraMap R k) = algebraMap R (A ⧸ J))
    (𝔮' : Ideal (A' ⧸ J')) [𝔮'.IsPrime]
    (hsm : ∀ [Algebra k (A ⧸ J)] [IsScalarTower R k (A ⧸ J)],
      Algebra.IsSmoothAt k (𝔮'.comap (Ideal.quotientMap J' (algebraMap A A') hle)))
    [Algebra k (A' ⧸ J')] [IsScalarTower R k (A' ⧸ J')] :
    Algebra.IsSmoothAt k 𝔮' := by
  classical
  set ι : A ⧸ J →+* A' ⧸ J' := Ideal.quotientMap J' (algebraMap A A') hle with hι
  letI algBB' : Algebra (A ⧸ J) (A' ⧸ J') := ι.toAlgebra
  have hιalg : algebraMap (A ⧸ J) (A' ⧸ J') = ι := rfl
  haveI : IsScalarTower A (A ⧸ J) (A' ⧸ J') := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hιalg, hι, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]; rfl
  haveI : IsScalarTower R (A ⧸ J) (A' ⧸ J') := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ J), IsScalarTower.algebraMap_apply R A' (A' ⧸ J'),
      IsScalarTower.algebraMap_apply R A A', ← IsScalarTower.algebraMap_apply A (A ⧸ J) (A' ⧸ J'),
      IsScalarTower.algebraMap_apply A A' (A' ⧸ J')]

  haveI hloc : IsLocalization.Away (algebraMap A (A ⧸ J) h) (A' ⧸ J') := by
    have := IsLocalization.of_surjective (.powers h) A' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk J') Ideal.Quotient.mk_surjective
      (by ext a; rw [RingHom.comp_apply, RingHom.comp_apply, hιalg, hι, Ideal.quotientMap_mk])
      (by rw [Ideal.mk_ker, Ideal.mk_ker, hJ'])
    rwa [Submonoid.map_powers] at this

  letI : Algebra k (A ⧸ J) := φ.toAlgebra
  haveI : IsScalarTower R k (A ⧸ J) := IsScalarTower.of_algebraMap_eq fun r => by
    rw [RingHom.algebraMap_toAlgebra, ← RingHom.comp_apply, hφ]
  haveI : IsScalarTower k (A ⧸ J) (A' ⧸ J') := IsScalarTower.of_algebraMap_eq fun x => by
    obtain ⟨r, rfl⟩ := hk x
    rw [← IsScalarTower.algebraMap_apply R k (A' ⧸ J'), ← IsScalarTower.algebraMap_apply R k (A ⧸ J),
      ← IsScalarTower.algebraMap_apply R (A ⧸ J) (A' ⧸ J')]
  have hmem : (⟨𝔮', ‹_›⟩ : PrimeSpectrum (A' ⧸ J')) ∈ Algebra.smoothLocus k (A' ⧸ J') := by
    rw [← Algebra.smoothLocus_comap_of_isLocalization (R := k) (algebraMap A (A ⧸ J) h), Set.mem_preimage]
    change Algebra.IsSmoothAt k (𝔮'.comap (algebraMap (A ⧸ J) (A' ⧸ J')))
    exact hsm
  exact hmem

theorem core_free {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A'] (h : A) [IsLocalization.Away h A']
    (J : Ideal A) (J' : Ideal A') (hJ' : J' = J.map (algebraMap A A')) (hle : J ≤ J'.comap (algebraMap A A'))
    (𝔮' : Ideal (A' ⧸ J')) [𝔮'.IsPrime]
    (hfr : (⟨𝔮'.comap (Ideal.quotientMap J' (algebraMap A A') hle), inferInstance⟩ :
        PrimeSpectrum (A ⧸ J)) ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] Ω[A⁄R])) :
    (⟨𝔮', ‹_›⟩ : PrimeSpectrum (A' ⧸ J')) ∈ Module.freeLocus (A' ⧸ J') ((A' ⧸ J') ⊗[A'] Ω[A'⁄R]) := by
  classical
  set ι : A ⧸ J →+* A' ⧸ J' := Ideal.quotientMap J' (algebraMap A A') hle with hι
  letI algBB' : Algebra (A ⧸ J) (A' ⧸ J') := ι.toAlgebra
  have hιalg : algebraMap (A ⧸ J) (A' ⧸ J') = ι := rfl
  haveI : IsScalarTower A (A ⧸ J) (A' ⧸ J') := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hιalg, hι, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]; rfl
  haveI : IsScalarTower R (A ⧸ J) (A' ⧸ J') := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ J), IsScalarTower.algebraMap_apply R A' (A' ⧸ J'),
      IsScalarTower.algebraMap_apply R A A', ← IsScalarTower.algebraMap_apply A (A ⧸ J) (A' ⧸ J'),
      IsScalarTower.algebraMap_apply A A' (A' ⧸ J')]

  haveI hloc : IsLocalization.Away (algebraMap A (A ⧸ J) h) (A' ⧸ J') := by
    have := IsLocalization.of_surjective (.powers h) A' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk J') Ideal.Quotient.mk_surjective
      (by ext a; rw [RingHom.comp_apply, RingHom.comp_apply, hιalg, hι, Ideal.quotientMap_mk])
      (by rw [Ideal.mk_ker, Ideal.mk_ker, hJ'])
    rwa [Submonoid.map_powers] at this

  have h1 : (⟨𝔮', ‹_›⟩ : PrimeSpectrum (A' ⧸ J')) ∈
      Module.freeLocus (A' ⧸ J') ((A' ⧸ J') ⊗[A ⧸ J] ((A ⧸ J) ⊗[A] Ω[A⁄R])) :=
    Module.comap_freeLocus_le (Set.mem_preimage.mpr hfr)

  have hbc : IsBaseChange A' (KaehlerDifferential.map R R A A') :=
    (isLocalizedModule_iff_isBaseChange (.powers h) A' _).mp inferInstance
  let e₁ := AlgebraTensorModule.cancelBaseChange A (A ⧸ J) (A' ⧸ J') (A' ⧸ J') Ω[A⁄R]
  let e₂ := (AlgebraTensorModule.cancelBaseChange A A' (A' ⧸ J') (A' ⧸ J') Ω[A⁄R]).symm
  let e₃ : (A' ⧸ J') ⊗[A'] (A' ⊗[A] Ω[A⁄R]) ≃ₗ[A' ⧸ J'] (A' ⧸ J') ⊗[A'] Ω[A'⁄R] :=
    AlgebraTensorModule.congr (LinearEquiv.refl (A' ⧸ J') (A' ⧸ J')) hbc.equiv
  rw [Module.freeLocus_congr (e₁.trans (e₂.trans e₃))] at h1
  exact h1

end GoodLocalises29

namespace GoodLoc29

theorem comap_primeIdealOf_basicOpen {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (h : Γ(X, U))
    (z : X) (hz : z ∈ U) (hz' : z ∈ X.basicOpen h) :
    ((hU.basicOpen h).primeIdealOf ⟨z, hz'⟩).asIdeal.comap (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) =
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal := by
  have key : PrimeSpectrum.comap (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) ((hU.basicOpen h).primeIdealOf ⟨z, hz'⟩) =
      hU.primeIdealOf ⟨z, hz⟩ := by
    rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint, IsAffineOpen.primeIdealOf_eq_map_closedPoint]
    change (Spec.map (X.presheaf.germ (X.basicOpen h) z hz') ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(X, X.basicOpen h)))).base
        (IsLocalRing.closedPoint _) = _
    rw [← Spec.map_comp]
    have hg : CommRingCat.ofHom (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) ≫ X.presheaf.germ (X.basicOpen h) z hz' =
        X.presheaf.germ U z hz :=
      TopCat.Presheaf.germ_res X.presheaf (homOfLE (X.basicOpen_le h)) z hz'
    rw [hg]
  exact congrArg PrimeSpectrum.asIdeal key

theorem algebraMap_mem_primeIdealOf_of_mem_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) (z : U) (hz : f z.1 = IsLocalRing.closedPoint R)
    (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    algebraMap R Γ(X, U) r ∈ (hU.primeIdealOf z).asIdeal := by

  have hsq := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hU
    (show U ≤ f ⁻¹ᵁ ⊤ from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hsq

  have h1 := congrArg (fun g : Spec Γ(X, U) ⟶ Spec (CommRingCat.of R) => g.base (hU.primeIdealOf z)) hsq
  have h1' : (Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv).base ((Spec.map (f.appLE ⊤ U le_top)).base (hU.primeIdealOf z)) =
      f.base (hU.fromSpec.base (hU.primeIdealOf z)) := h1
  rw [hU.fromSpec_primeIdealOf] at h1'
  replace h1 := h1'.trans hz

  have h2 : r ∈ (PrimeSpectrum.comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
      (PrimeSpectrum.comap (f.appLE ⊤ U le_top).hom (hU.primeIdealOf z))).asIdeal := by
    have : (PrimeSpectrum.comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
      (PrimeSpectrum.comap (f.appLE ⊤ U le_top).hom (hU.primeIdealOf z))) = IsLocalRing.closedPoint R := h1
    rw [this]
    exact hr
  rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_comap] at h2
  have happ : (f.appLE ⊤ U le_top).hom = (X.presheaf.map (homOfLE le_top).op).hom.comp f.appTop.hom := by
    have : f.appLE ⊤ U le_top = f.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [this, CommRingCat.hom_comp]
  rw [happ] at h2
  exact h2

end GoodLoc29

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (C : Set X) (hC : ∀ y ∈ C, f y = IsLocalRing.closedPoint R)
    (U : X.Opens) (hU : IsAffineOpen U) (h : Γ(X, U)) (y : X) (hyU : y ∈ U) (hyh : y ∈ X.basicOpen h) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    letI : Algebra R Γ(X, X.basicOpen h) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ C})
    let J' : Ideal Γ(X, X.basicOpen h) :=
      PrimeSpectrum.vanishingIdeal ((fun z : X.basicOpen h => (hU.basicOpen h).primeIdealOf z) ''
        {z : X.basicOpen h | (z : X) ∈ C})
    (∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
      𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
      (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
        [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
        Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
      (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
        Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) →
    ∀ (𝔮' : Ideal (Γ(X, X.basicOpen h) ⧸ J')) [𝔮'.IsPrime],
      𝔮'.comap (Ideal.Quotient.mk J') = ((hU.basicOpen h).primeIdealOf ⟨y, hyh⟩).asIdeal →
      (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, X.basicOpen h) ⧸ J')]
        [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, X.basicOpen h) ⧸ J')],
        Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮') ∧
      (⟨𝔮', ‹_›⟩ : PrimeSpectrum (Γ(X, X.basicOpen h) ⧸ J')) ∈
        Module.freeLocus (Γ(X, X.basicOpen h) ⧸ J')
          ((Γ(X, X.basicOpen h) ⧸ J') ⊗[Γ(X, X.basicOpen h)] Ω[Γ(X, X.basicOpen h)⁄R]) := by
  intro J J' hgood 𝔮' _ h𝔮'
  classical
  letI algA : Algebra R Γ(X, U) :=
    ((X.presheaf.map (homOfLE le_top).op).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
  letI algA' : Algebra R Γ(X, X.basicOpen h) :=
    ((X.presheaf.map (homOfLE le_top).op).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra

  haveI : IsLocalization.Away h Γ(X, X.basicOpen h) := hU.isLocalization_basicOpen h
  have halg : ∀ t : Γ(X, U), algebraMap Γ(X, U) Γ(X, X.basicOpen h) t = (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom t :=
    fun t => rfl
  haveI : IsScalarTower R Γ(X, U) Γ(X, X.basicOpen h) := IsScalarTower.of_algebraMap_eq fun r => by
    rw [halg]
    show (X.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) =
      (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom
        ((X.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)))
    rw [← CommRingCat.comp_apply (X.presheaf.map (homOfLE le_top).op) (X.presheaf.map (homOfLE (X.basicOpen_le h)).op),
      ← X.presheaf.map_comp]
    rfl

  have hS2 : ∀ (z : X) (hz : z ∈ U) (hz' : z ∈ X.basicOpen h),
      ((hU.basicOpen h).primeIdealOf ⟨z, hz'⟩).asIdeal.comap (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) =
        (hU.primeIdealOf ⟨z, hz⟩).asIdeal := GoodLoc29.comap_primeIdealOf_basicOpen hU h
  have hbo : ∀ (z : X) (hz : z ∈ U), z ∉ X.basicOpen h → h ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal := by
    intro z hz hzh
    by_contra hh
    apply hzh
    have h1 : hU.primeIdealOf ⟨z, hz⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen h := by
      rw [hU.fromSpec_preimage_basicOpen]; exact hh
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨z, hz⟩) ∈ X.basicOpen h := h1
    rwa [hU.fromSpec_primeIdealOf] at h2

  have hJle : J ≤ J'.comap (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) := by
    intro g hg
    rw [Ideal.mem_comap]
    change _ ∈ PrimeSpectrum.vanishingIdeal _
    rw [PrimeSpectrum.mem_vanishingIdeal]
    rintro _ ⟨⟨z, hz'⟩, hzC, rfl⟩
    have hzU : z ∈ U := X.basicOpen_le h hz'
    rw [← Ideal.mem_comap, hS2 z hzU hz']
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hg _ ⟨⟨z, hzU⟩, hzC, rfl⟩
  have hJ' : J' = J.map (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) := by
    apply le_antisymm _ (Ideal.map_le_iff_le_comap.mpr hJle)
    intro g' hg'
    obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.surj (Submonoid.powers h) g'
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h)]
    refine ⟨⟨⟨g * h, ?_⟩, ⟨(s : Γ(X, U)) * h, Submonoid.mul_mem _ s.2 (Submonoid.mem_powers h)⟩⟩, ?_⟩
    · change g * h ∈ PrimeSpectrum.vanishingIdeal _
      rw [PrimeSpectrum.mem_vanishingIdeal]
      rintro _ ⟨⟨z, hzU⟩, hzC, rfl⟩
      by_cases hz' : z ∈ X.basicOpen h
      · have h1 : algebraMap Γ(X, U) Γ(X, X.basicOpen h) g ∈ ((hU.basicOpen h).primeIdealOf ⟨z, hz'⟩).asIdeal := by
          rw [← hgs]
          exact Ideal.mul_mem_right _ _ ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hg' _ ⟨⟨z, hz'⟩, hzC, rfl⟩)
        rw [← Ideal.mem_comap, hS2 z hzU hz'] at h1
        exact Ideal.mul_mem_right _ _ h1
      · exact Ideal.mul_mem_left _ _ (hbo z hzU hz')
    · change g' * algebraMap Γ(X, U) Γ(X, X.basicOpen h) ((s : Γ(X, U)) * h) = algebraMap Γ(X, U) Γ(X, X.basicOpen h) (g * h)
      rw [map_mul, map_mul, ← hgs, mul_assoc]

  set ι' : Γ(X, U) ⧸ J →+* Γ(X, X.basicOpen h) ⧸ J' :=
    Ideal.quotientMap J' (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) hJle with hι'
  haveI : (𝔮'.comap ι').IsPrime := Ideal.comap_isPrime ι' 𝔮'
  have h𝔮 : (𝔮'.comap ι').comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Ideal.comap_comap, hι', Ideal.quotientMap_comp_mk hJle, ← Ideal.comap_comap, h𝔮', hS2 y hyU hyh]
  obtain ⟨hsm, hfr⟩ := hgood (𝔮'.comap ι') h𝔮

  have hmJ : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R Γ(X, U) r ∈ J := by
    intro r hr
    change _ ∈ PrimeSpectrum.vanishingIdeal _
    rw [PrimeSpectrum.mem_vanishingIdeal]
    rintro _ ⟨z, hzC, rfl⟩
    exact GoodLoc29.algebraMap_mem_primeIdealOf_of_mem_maximalIdeal f hU z (hC _ hzC) r hr
  let φ : IsLocalRing.ResidueField R →+* Γ(X, U) ⧸ J :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) (algebraMap R (Γ(X, U) ⧸ J)) (fun r hr => by
      rw [IsScalarTower.algebraMap_apply R Γ(X, U) (Γ(X, U) ⧸ J), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hmJ r hr)
  have hφ : φ.comp (algebraMap R (IsLocalRing.ResidueField R)) = algebraMap R (Γ(X, U) ⧸ J) := by
    ext r; rfl
  have hk : Function.Surjective (algebraMap R (IsLocalRing.ResidueField R)) := Ideal.Quotient.mk_surjective
  refine ⟨?_, ?_⟩
  · intro instK instT
    exact GoodLocalises29.core_smooth hk h J J' hJ' hJle φ hφ 𝔮' hsm
  · exact GoodLocalises29.core_free (R := R) h J J' hJ' hJle 𝔮' hfr
end SmoothFreeLocusBasicOpen
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

theorem NeronModelInfra.isSmoothAt_and_mem_freeLocus_basicOpen_of_isSmoothAt_of_mem_freeLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (C : Set X) (hC : ∀ y ∈ C, f y = IsLocalRing.closedPoint R)
    (U : X.Opens) (hU : IsAffineOpen U) (h : Γ(X, U)) (y : X) (hyU : y ∈ U) (hyh : y ∈ X.basicOpen h) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    letI : Algebra R Γ(X, X.basicOpen h) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ C})
    let J' : Ideal Γ(X, X.basicOpen h) :=
      PrimeSpectrum.vanishingIdeal ((fun z : X.basicOpen h => (hU.basicOpen h).primeIdealOf z) ''
        {z : X.basicOpen h | (z : X) ∈ C})
    (∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
      𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
      (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
        [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
        Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
      (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
        Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) →
    ∀ (𝔮' : Ideal (Γ(X, X.basicOpen h) ⧸ J')) [𝔮'.IsPrime],
      𝔮'.comap (Ideal.Quotient.mk J') = ((hU.basicOpen h).primeIdealOf ⟨y, hyh⟩).asIdeal →
      (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, X.basicOpen h) ⧸ J')]
        [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, X.basicOpen h) ⧸ J')],
        Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮') ∧
      (⟨𝔮', ‹_›⟩ : PrimeSpectrum (Γ(X, X.basicOpen h) ⧸ J')) ∈
        Module.freeLocus (Γ(X, X.basicOpen h) ⧸ J')
          ((Γ(X, X.basicOpen h) ⧸ J') ⊗[Γ(X, X.basicOpen h)] Ω[Γ(X, X.basicOpen h)⁄R]) := by p2m_exact_reverting @_root_.FermatProofs.SmoothFreeLocusBasicOpen.solution
end
section
namespace FermatProofs.S_KaehlerDifferential_D_ne_zero_of_forall_pow_ne

set_option autoImplicit false

universe u

open Polynomial IntermediateField

theorem solution
    {k : Type u} [Field k] (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (c : k) (hc : ∀ b : k, b ^ p ≠ c) :
    KaehlerDifferential.D (⊥ : Subfield k) k c ≠ 0 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hchark : CharP k p := by
    cases ‹ExpChar k p› with
    | zero => exact absurd hp Nat.not_prime_one
    | prime hprime => assumption
  haveI := hchark

  set 𝒮 : Set (Set k) := {F | (∃ F' : Subfield k, (F' : Set k) = F) ∧ (∀ y : k, y ^ p ∈ F) ∧ c ∉ F} with h𝒮
  set F₀ : Subfield k := (frobenius k p).fieldRange with hF₀
  have hF₀S : (F₀ : Set k) ∈ 𝒮 := by
    refine ⟨⟨F₀, rfl⟩, fun y => ⟨y, frobenius_def p y⟩, ?_⟩
    rintro ⟨b, hb⟩
    exact hc b (by rw [← hb, frobenius_def])
  have hchain : ∀ C ⊆ 𝒮, IsChain (fun x1 x2 => x1 ⊆ x2) C → C.Nonempty → ∃ ub ∈ 𝒮, ∀ s ∈ C, s ⊆ ub := by
    intro C hC hCc hCne

    let T : Set (Subfield k) := {F' | (F' : Set k) ∈ C}
    have hTne : T.Nonempty := by
      obtain ⟨s, hs⟩ := hCne
      obtain ⟨⟨F', rfl⟩, -, -⟩ := hC hs
      exact ⟨F', hs⟩
    have hTdir : DirectedOn (fun x1 x2 => x1 ≤ x2) T := by
      rintro F₁ h₁ F₂ h₂
      rcases hCc.total h₁ h₂ with h | h
      · exact ⟨F₂, h₂, SetLike.coe_subset_coe.mp h, le_rfl⟩
      · exact ⟨F₁, h₁, le_rfl, SetLike.coe_subset_coe.mp h⟩
    have hcoe : ((sSup T : Subfield k) : Set k) = ⋃ s ∈ T, (s : Set k) := Subfield.coe_sSup_of_directedOn hTne hTdir
    refine ⟨(sSup T : Subfield k), ⟨⟨_, rfl⟩, ?_, ?_⟩, ?_⟩
    · intro y
      obtain ⟨F', hF'⟩ := hTne
      obtain ⟨-, hpow, -⟩ := hC hF'
      rw [hcoe]; exact Set.mem_biUnion hF' (hpow y)
    · intro hcm
      rw [hcoe] at hcm
      obtain ⟨F', hF', hcF'⟩ := Set.mem_iUnion₂.mp hcm
      exact (hC hF').2.2 hcF'
    · intro s hs
      obtain ⟨⟨F', rfl⟩, -, -⟩ := hC hs
      rw [hcoe]
      exact Set.subset_biUnion_of_mem (u := fun x : Subfield k => (x : Set k)) hs
  obtain ⟨Fset, -, hFmax⟩ := zorn_subset_nonempty 𝒮 hchain _ hF₀S
  obtain ⟨⟨F, rfl⟩, hFpow, hcF⟩ := hFmax.prop

  have hpF : ((p : ℕ) : F) = 0 :=
    (algebraMap F k).injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])

  have hpoly : ∀ y : k, (aeval y) (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)) = 0 := by
    intro y; simp [sub_eq_zero]; rfl
  have hmonic : ∀ y : k, (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)).Monic := fun y =>
    (monic_X_pow p).sub_of_left (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.pos))
  have hint : ∀ y : k, IsIntegral F y := fun y => ⟨_, hmonic y, by rw [← aeval_def]; exact hpoly y⟩
  have hirr : ∀ y : k, y ∉ F → Irreducible (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)) := by
    intro y hy
    rw [X_pow_sub_C_irreducible_iff_of_prime hp]
    intro b hb
    apply hy
    have hb' : ((b : F) : k) ^ p = y ^ p := by
      have := congrArg (fun z : F => (z : k)) hb; simpa using this
    rw [← frobenius_def, ← frobenius_def] at hb'
    rw [← frobenius_inj k p hb']
    exact b.2
  have hmin : ∀ y : k, y ∉ F → minpoly F y = X ^ p - C (⟨y ^ p, hFpow y⟩ : F) := fun y hy =>
    (minpoly.eq_of_irreducible_of_monic (hirr y hy) (hpoly y) (hmonic y)).symm
  have hdeg : ∀ y : k, y ∉ F → Module.finrank F F⟮y⟯ = p := by
    intro y hy
    rw [adjoin.finrank (hint y), hmin y hy, natDegree_X_pow_sub_C]

  have htop : F⟮c⟯ = ⊤ := by
    rw [eq_top_iff]
    intro a _
    by_cases ha : a ∈ F
    · exact (F⟮c⟯).algebraMap_mem ⟨a, ha⟩
    ·
      have hca : c ∈ F⟮a⟯ := by
        by_contra hca
        have hmem : ((F⟮a⟯.toSubfield : Subfield k) : Set k) ∈ 𝒮 := by
          refine ⟨⟨_, rfl⟩, fun y => ?_, hca⟩
          exact (F⟮a⟯).algebraMap_mem ⟨y ^ p, hFpow y⟩
        have hle : (F : Set k) ⊆ ((F⟮a⟯.toSubfield : Subfield k) : Set k) := fun y hy => (F⟮a⟯).algebraMap_mem ⟨y, hy⟩
        have heq := hFmax.eq_of_subset hmem hle
        have : a ∈ (F : Set k) := by rw [heq]; exact mem_adjoin_simple_self F a
        exact ha this
      haveI : FiniteDimensional F F⟮a⟯ := adjoin.finiteDimensional (hint a)
      have hle : F⟮c⟯ ≤ F⟮a⟯ := adjoin_simple_le_iff.mpr hca
      have heq : F⟮c⟯ = F⟮a⟯ := eq_of_le_of_finrank_eq hle (by rw [hdeg c hcF, hdeg a ha])
      rw [heq]; exact mem_adjoin_simple_self F a

  have hDF : KaehlerDifferential.D F k c ≠ 0 := by
    intro h0
    have hall : ∀ x : k, KaehlerDifferential.D F k x = 0 := by
      intro x
      have hx : x ∈ (F⟮c⟯).toSubalgebra := by rw [htop]; exact Algebra.mem_top
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic (hint c).isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨f, rfl⟩ := hx
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, h0, smul_zero]
    have hsub : Subsingleton Ω[k⁄F] := by
      have htop' := KaehlerDifferential.span_range_derivation F k
      have hbot : (⊤ : Submodule k Ω[k⁄F]) = ⊥ := by
        rw [← htop', Submodule.span_eq_bot]
        rintro _ ⟨x, rfl⟩; exact hall x
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊤ : Submodule k Ω[k⁄F]) := Submodule.mem_top
      have hb : b ∈ (⊤ : Submodule k Ω[k⁄F]) := Submodule.mem_top
      rw [hbot, Submodule.mem_bot] at ha hb
      rw [ha, hb]
    haveI : Algebra.FormallyUnramified F k := ⟨hsub⟩
    have hfr : Module.finrank F k = p := by rw [← IntermediateField.finrank_top', ← htop, hdeg c hcF]
    haveI : Module.Finite F k := Module.finite_of_finrank_pos (by rw [hfr]; exact hp.pos)
    haveI : Algebra.EssFiniteType F k := inferInstance
    haveI := Algebra.FormallyEtale.of_formallyUnramified_of_field F k
    have hsep : Algebra.IsSeparable F k := (Algebra.FormallyEtale.iff_isSeparable F k).mp ‹_›
    have hcsep : IsSeparable F c := Algebra.IsSeparable.isSeparable F c
    rw [IsSeparable, hmin c hcF, Polynomial.Separable] at hcsep
    have hder : derivative (X ^ p - C (⟨c ^ p, hFpow c⟩ : F)) = 0 := by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, hpF, C_0, zero_mul]
    rw [hder, isCoprime_zero_right] at hcsep
    have h1 := natDegree_eq_zero_of_isUnit hcsep
    rw [natDegree_X_pow_sub_C] at h1
    exact hp.ne_zero h1

  letI : Algebra (⊥ : Subfield k) F := (Subfield.inclusion (bot_le : (⊥ : Subfield k) ≤ F)).toAlgebra
  haveI : IsScalarTower (⊥ : Subfield k) F k := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  intro h0
  apply hDF
  have := KaehlerDifferential.map_D (⊥ : Subfield k) F k k c
  rw [h0, map_zero, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this.symm
end S_KaehlerDifferential_D_ne_zero_of_forall_pow_ne
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem KaehlerDifferential.D_ne_zero_of_forall_pow_ne
    {k : Type u} [Field k] (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (c : k) (hc : ∀ b : k, b ^ p ≠ c) :
    KaehlerDifferential.D (⊥ : Subfield k) k c ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_KaehlerDifferential_D_ne_zero_of_forall_pow_ne.solution
end
section
namespace FermatProofs.S_Algebra_FormallySmooth_linearIndepOn_pow_of_linearIndepOn_id

set_option autoImplicit false

universe u

open TensorProduct

namespace Algebra p2m_export "Algebra" "FormallySmooth algebraMap smul_def id FormallySmooth.subsingleton_h1Cotangent H1Cotangent H1Cotangent.exact_δ_mapBaseChange" namespace FormallySmooth p2m_export "Algebra.FormallySmooth" "subsingleton_h1Cotangent" end Algebra.FormallySmooth
p2m_open_scoped "Algebra Algebra.FormallySmooth" in
theorem Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id₂
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.FormallySmooth k K]
    (p : ℕ) (hp : p.Prime) [ExpChar k p] :
    ∀ s : Finset K, LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K) := by
  classical

  haveI : Fact p.Prime := ⟨hp⟩
  have hchark : CharP k p := by
    cases ‹ExpChar k p› with
    | zero => exact absurd hp Nat.not_prime_one
    | prime hprime => assumption
  haveI := hchark
  haveI hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p

  let k₀ : Subfield k := ⊥

  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k₀ k K) := by
    have hex := Algebra.H1Cotangent.exact_δ_mapBaseChange k₀ k K
    haveI : Subsingleton (Algebra.H1Cotangent k K) := Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := (hex x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

  let B := Module.Free.chooseBasis k (Ω[k⁄k₀])
  let BK := B.baseChange K
  intro s
  induction s using Finset.strongInduction with
  | H s IH =>
    intro hs
    rw [linearIndepOn_finset_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨x₀, hx₀, hgx₀⟩ := hne

    set c : K → k := fun x => (g x₀)⁻¹ * g x with hc
    have hc₀ : c x₀ = 1 := by simp [hc, inv_mul_cancel₀ hgx₀]
    have hrel : ∑ x ∈ s, c x • x ^ p = 0 := by
      simp only [hc, mul_smul, ← Finset.smul_sum, hg, smul_zero]

    have hD : ∀ x ∈ s, KaehlerDifferential.D k₀ k (c x) = 0 := by

      set T : K ⊗[k] Ω[k⁄k₀] := ∑ x ∈ s, (x ^ p) ⊗ₜ[k] KaehlerDifferential.D k₀ k (c x) with hT
      have hT0 : T = 0 := by
        apply hinj
        rw [map_zero, hT, map_sum]
        simp_rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]

        have hDrel := congrArg (KaehlerDifferential.D k₀ K) hrel
        rw [map_zero, map_sum] at hDrel
        rw [← hDrel]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero,
          zero_smul, smul_zero, zero_add]

      have hcoord : ∀ j, ∑ x ∈ s, (B.repr (KaehlerDifferential.D k₀ k (c x)) j) • x ^ p = 0 := by
        intro j
        have := congrArg (fun t => BK.repr t j) hT0
        simp only [hT, map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
          Module.Basis.baseChange_repr_tmul, BK] at this
        exact this

      have hsub : s.erase x₀ ⊂ s := Finset.erase_ssubset hx₀
      have hind' : LinearIndepOn k (· ^ p) ((s.erase x₀ : Finset K) : Set K) :=
        IH _ hsub (hs.mono (by intro y hy; exact Finset.mem_of_mem_erase (Finset.mem_coe.mp hy)))
      rw [linearIndepOn_finset_iff] at hind'
      have hzero : ∀ j, ∀ x ∈ s, B.repr (KaehlerDifferential.D k₀ k (c x)) j = 0 := by
        intro j x hx
        by_cases hxx : x = x₀
        · subst hxx; rw [hc₀, Derivation.map_one_eq_zero, map_zero, Finsupp.zero_apply]
        · apply hind' (fun x => B.repr (KaehlerDifferential.D k₀ k (c x)) j) _ x (Finset.mem_erase.mpr ⟨hxx, hx⟩)
          have h0 : B.repr (KaehlerDifferential.D k₀ k (c x₀)) j • x₀ ^ p = 0 := by
            rw [hc₀, Derivation.map_one_eq_zero, map_zero, Finsupp.zero_apply, zero_smul]
          have := Finset.add_sum_erase s (fun x => B.repr (KaehlerDifferential.D k₀ k (c x)) j • x ^ p) hx₀
          rw [hcoord j, h0, zero_add] at this
          exact this
      intro x hx
      apply B.repr.injective
      rw [map_zero]
      ext j
      rw [hzero j x hx, Finsupp.zero_apply]

    have hroot : ∀ x ∈ s, ∃ b : k, b ^ p = c x := by
      intro x hx
      by_contra h
      push Not at h
      exact KaehlerDifferential.D_ne_zero_of_forall_pow_ne p hp (c x) h (hD x hx)
    choose! b hb using hroot

    have hsum : (∑ x ∈ s, b x • x) ^ p = 0 := by
      rw [sum_pow_char p, ← hrel]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hb x hx]
    have hsum0 : ∑ x ∈ s, b x • x = 0 := pow_eq_zero_iff hp.ne_zero |>.mp hsum
    rw [linearIndepOn_finset_iff] at hs
    have hb0 := hs b (by simpa using hsum0) x₀ hx₀
    have : c x₀ = 0 := by rw [← hb x₀ hx₀, hb0, zero_pow hp.ne_zero]
    rw [hc₀] at this
    exact one_ne_zero this

theorem solution
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.FormallySmooth k K]
    (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (s : Finset K) (hs : LinearIndepOn k _root_.id (s : Set K)) :
    LinearIndepOn k (· ^ p) (s : Set K) := by
  exact Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id₂ p hp s hs
end S_Algebra_FormallySmooth_linearIndepOn_pow_of_linearIndepOn_id
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.FormallySmooth k K]
    (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (s : Finset K) (hs : LinearIndepOn k _root_.id (s : Set K)) :
    LinearIndepOn k (· ^ p) (s : Set K) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_FormallySmooth_linearIndepOn_pow_of_linearIndepOn_id.solution
end
section
namespace FermatProofs.S_Algebra_linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense

set_option autoImplicit false

universe u

namespace PowLinearIndependenceMinimalPrime

def PR (k : Type u) [Field k] (p : ℕ) (C : Type u) [CommRing C] [Algebra k C] : Prop :=
  ∀ (n : ℕ) (a : Fin n → k) (y : Fin n → C),
    (∀ d : Fin n → k, ∑ j, d j ^ p * a j = 0 → d = 0) → ∑ j, a j • y j ^ p = 0 → y = 0

variable {k : Type u} [Field k] {p : ℕ}

theorem PR.of_injective {C D : Type u} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
    (f : C →ₐ[k] D) (hf : Function.Injective f) (h : PR k p D) : PR k p C := by
  intro n a y hind hsum
  have : (fun j => f (y j)) = 0 := by
    apply h n a _ hind
    have := congrArg f hsum
    rw [map_sum, map_zero] at this
    simpa only [map_smul, map_pow] using this
  funext j
  apply hf
  have hj := congrFun this j
  simp only [Pi.zero_apply] at hj
  rw [hj, Pi.zero_apply, map_zero]

theorem PR.of_dense {B : Type u} [CommRing B] [Algebra k B] (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hS : ∀ 𝔰 ∈ S, PR k p 𝔰.asIdeal.ResidueField) : PR k p B := by
  intro n a y hind hsum
  funext j
  apply hdense
  intro 𝔰 h𝔰
  have h := hS 𝔰 h𝔰 n a (fun j => algebraMap B 𝔰.asIdeal.ResidueField (y j)) hind (by
    have := congrArg (IsScalarTower.toAlgHom k B 𝔰.asIdeal.ResidueField) hsum
    rw [map_sum, map_zero] at this
    simpa only [map_smul, map_pow, IsScalarTower.coe_toAlgHom'] using this)
  have hj := congrFun h j
  simp only [Pi.zero_apply] at hj
  exact Ideal.algebraMap_residueField_eq_zero.mp hj

theorem PR.localization {B : Type u} [CommRing B] [Algebra k B] (hp : 0 < p) (M : Submonoid B)
    (L : Type u) [CommRing L] [Algebra B L] [Algebra k L] [IsScalarTower k B L] [IsLocalization M L]
    (h : PR k p B) : PR k p L := by
  intro n a y hind hsum
  classical
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite M y
  choose b hb using hu

  have h1 : algebraMap B L (∑ j, a j • b j ^ p) = 0 := by
    have e1 : (IsScalarTower.toAlgHom k B L) (∑ j, a j • b j ^ p) =
        ∑ j, algebraMap B L u ^ p * (a j • y j ^ p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_pow, IsScalarTower.coe_toAlgHom', hb j, Algebra.smul_def (↑u : B), mul_pow, ← mul_smul_comm]
    rw [IsScalarTower.coe_toAlgHom'] at e1
    rw [e1, ← Finset.mul_sum, hsum, mul_zero]
  obtain ⟨v, hv⟩ := (IsLocalization.map_eq_zero_iff M L _).mp h1
  have h2 : ∑ j, a j • ((v : B) * b j) ^ p = 0 := by
    have e2 : ∀ j, a j • ((v : B) * b j) ^ p = (v : B) ^ p * (a j • b j ^ p) := by
      intro j; rw [mul_pow, ← mul_smul_comm]
    simp only [e2]
    rw [← Finset.mul_sum]
    calc (v : B) ^ p * ∑ j, a j • b j ^ p = (v : B) ^ (p - 1) * ((v : B) * ∑ j, a j • b j ^ p) := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
      _ = 0 := by rw [hv, mul_zero]
  have h3 := h n a (fun j => (v : B) * b j) hind h2
  funext j
  have hj : (v : B) * b j = 0 := congrFun h3 j
  have : algebraMap B L v * algebraMap B L (b j) = 0 := by rw [← map_mul, hj, map_zero]
  rw [hb j, Algebra.smul_def (↑u : B), (IsLocalization.map_units L v).mul_right_eq_zero,
    (IsLocalization.map_units L u).mul_right_eq_zero] at this
  exact this

theorem PR.of_field (K : Type u) [Field K] [Algebra k K] (hp : p.Prime) [CharP K p]
    (HK : ∀ t : Finset K, LinearIndepOn k _root_.id (t : Set K) → LinearIndepOn k (· ^ p) (t : Set K)) :
    PR k p K := by
  intro n a y hind hsum
  classical
  haveI : Fact p.Prime := ⟨hp⟩

  let V : Submodule k K := Submodule.span k (Set.range y)
  haveI : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range y)
  let bV := Module.finBasis k V
  let w : Fin (Module.finrank k V) → K := fun i => (bV i : K)
  have hw : LinearIndependent k w := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hwinj : Function.Injective w := hw.injective

  have hwp : LinearIndependent k (fun i => w i ^ p) := by
    have h1 : LinearIndepOn k _root_.id ((Finset.univ.image w : Finset K) : Set K) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hw.linearIndepOn_id
    have h2 := HK _ h1
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, linearIndepOn_range_iff hwinj] at h2
    exact h2

  have hyV : ∀ j, y j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  let μ : Fin n → Fin (Module.finrank k V) → k := fun j i => bV.repr ⟨y j, hyV j⟩ i
  have hy : ∀ j, y j = ∑ i, μ j i • w i := by
    intro j
    have := bV.sum_repr ⟨y j, hyV j⟩
    have := congrArg (fun v : V => (v : K)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm

  have hyp : ∀ j, y j ^ p = ∑ i, μ j i ^ p • w i ^ p := by
    intro j
    rw [hy j, sum_pow_char]
    simp only [smul_pow]
  have hsum' : ∑ i, (∑ j, a j * μ j i ^ p) • w i ^ p = 0 := by
    rw [← hsum]
    simp only [hyp, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hcoef : ∀ i, ∑ j, a j * μ j i ^ p = 0 := Fintype.linearIndependent_iff.mp hwp _ hsum'
  have hμ : ∀ j i, μ j i = 0 := by
    intro j i
    have := hind (fun j => μ j i) (by simpa only [mul_comm] using hcoef i)
    exact congrFun this j
  funext j
  rw [Pi.zero_apply, hy j]
  simp only [hμ, zero_smul, Finset.sum_const_zero]

theorem linearIndepOn_pow_of_aux_condition (L : Type u) [Field L] [Algebra k L] (hp : p.Prime) [ExpChar k p] [CharP L p]
    (h : PR k p L) (t : Finset L) (ht : LinearIndepOn k _root_.id (t : Set L)) :
    LinearIndepOn k (· ^ p) (t : Set L) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  unfold LinearIndepOn at ht ⊢
  rw [Fintype.linearIndependent_iff] at ht ⊢
  intro g hg

  let K₀ : Subfield k := (frobenius k p).fieldRange
  let W : Submodule K₀ k := Submodule.span K₀ (Set.range g)
  haveI : Module.Finite K₀ W := Module.Finite.span_of_finite K₀ (Set.finite_range g)
  let bW := Module.finBasis K₀ W
  let aW : Fin (Module.finrank K₀ W) → k := fun m => (bW m : k)
  have hind : ∀ d : Fin (Module.finrank K₀ W) → k, ∑ m, d m ^ p * aW m = 0 → d = 0 := by
    intro d hd
    have hd' : ∑ m, (⟨d m ^ p, RingHom.mem_fieldRange_self (f := frobenius k p) (d m)⟩ : K₀) • bW m = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul] at hd ⊢
      exact hd
    have := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hd'
    funext m
    have hm := congrArg Subtype.val (this m)
    exact pow_eq_zero_iff hp.ne_zero |>.mp hm
  have hgW : ∀ x, g x ∈ W := fun x => Submodule.subset_span ⟨x, rfl⟩
  let κ : ↥(t : Set L) → Fin (Module.finrank K₀ W) → K₀ := fun x m => bW.repr ⟨g x, hgW x⟩ m
  have hgexp : ∀ x, g x = ∑ m, (κ x m : k) * aW m := by
    intro x
    have := bW.sum_repr ⟨g x, hgW x⟩
    have := congrArg (fun v : W => (v : k)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm

  have hκ : ∀ x m, ∃ e : k, e ^ p = (κ x m : k) := by
    intro x m
    obtain ⟨e, he⟩ := RingHom.mem_fieldRange.mp (κ x m).2
    exact ⟨e, by rw [← he, frobenius_def]⟩
  choose e he using hκ

  have hY : ∑ m, aW m • (∑ x, e x m • (x : L)) ^ p = 0 := by
    rw [← hg]
    simp only [sum_pow_char, smul_pow, Finset.smul_sum, smul_smul, hgexp, Finset.sum_smul, he]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm]
  have hzero := h _ aW (fun m => ∑ x, e x m • (x : L)) hind hY
  have he0 : ∀ x m, e x m = 0 := by
    intro x m
    have hm : ∑ x, e x m • (x : L) = 0 := congrFun hzero m
    exact ht (fun x => e x m) hm x
  intro x
  rw [hgexp x]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← he x m, he0 x m, zero_pow hp.ne_zero, zero_mul]

end PowLinearIndependenceMinimalPrime

open PowLinearIndependenceMinimalPrime

theorem solution
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      (∀ t : Finset K, LinearIndepOn k _root_.id (t : Set K) → LinearIndepOn k (· ^ p) (t : Set K)) ∧
      Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B)
    (s : Finset (Localization.AtPrime 𝔮)) (hs : LinearIndepOn k _root_.id (s : Set (Localization.AtPrime 𝔮))) :
    LinearIndepOn k (· ^ p) (s : Set (Localization.AtPrime 𝔮)) := by
  classical

  haveI : CharP k p := by
    obtain h0 | ⟨p', hp', hc⟩ := CharP.exists' k
    · have h1 : 1 = p := ExpChar.eq (@ExpChar.zero k _ h0) ‹ExpChar k p›
      exact absurd h1 hp.one_lt.ne
    · have h1 : p' = p := ExpChar.eq (@ExpChar.prime k _ p' hp'.out hc) ‹ExpChar k p›
      exact h1 ▸ hc

  have hRS : ∀ 𝔰 ∈ S, PR k p 𝔰.asIdeal.ResidueField := by
    intro 𝔰 h𝔰
    obtain ⟨K, iF, iA, hK, ⟨φ⟩⟩ := hsep 𝔰 h𝔰
    letI := iF; letI := iA
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    exact PR.of_injective φ φ.toRingHom.injective (PR.of_field K hp hK)
  have hRB : PR k p B := PR.of_dense S hdense hRS
  have hRL : PR k p (Localization.AtPrime 𝔮) := PR.localization hp.pos 𝔮.primeCompl _ hRB

  have hrad : ((⊥ : Ideal B).map (algebraMap B (Localization.AtPrime 𝔮))).radical =
      𝔮.map (algebraMap B (Localization.AtPrime 𝔮)) :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime 𝔮) 𝔮 ⊥ h𝔮
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← hrad, Ideal.map_bot]
    exact nilradical_eq_zero (Localization.AtPrime 𝔮)
  have hfield : IsField (Localization.AtPrime 𝔮) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax
  letI : Field (Localization.AtPrime 𝔮) := hfield.toField
  haveI : CharP (Localization.AtPrime 𝔮) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.AtPrime 𝔮)).injective p
  exact linearIndepOn_pow_of_aux_condition (Localization.AtPrime 𝔮) hp hRL s hs
end S_Algebra_linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Algebra.linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      (∀ t : Finset K, LinearIndepOn k _root_.id (t : Set K) → LinearIndepOn k (· ^ p) (t : Set K)) ∧
      Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B)
    (s : Finset (Localization.AtPrime 𝔮)) (hs : LinearIndepOn k _root_.id (s : Set (Localization.AtPrime 𝔮))) :
    LinearIndepOn k (· ^ p) (s : Set (Localization.AtPrime 𝔮)) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense.solution
end
section
namespace FermatProofs.S_Algebra_isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField

set_option autoImplicit false

universe u

namespace GenericSmoothnessMinimalPrime

theorem isSmoothAt_of_forall_linearIndepOn_pow
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (p : ℕ) [ExpChar k p]
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B)
    (H : ∀ s : Finset (Localization.AtPrime 𝔮), LinearIndepOn k _root_.id (s : Set (Localization.AtPrime 𝔮)) →
      LinearIndepOn k (· ^ p) (s : Set (Localization.AtPrime 𝔮))) :
    Algebra.IsSmoothAt k 𝔮 := by
  classical

  have hrad : ((⊥ : Ideal B).map (algebraMap B (Localization.AtPrime 𝔮))).radical =
      𝔮.map (algebraMap B (Localization.AtPrime 𝔮)) :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime 𝔮) 𝔮 ⊥ h𝔮
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← hrad, Ideal.map_bot]
    exact nilradical_eq_zero (Localization.AtPrime 𝔮)
  have hfield : IsField (Localization.AtPrime 𝔮) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax
  letI : Field (Localization.AtPrime 𝔮) := hfield.toField
  haveI : Algebra.EssFiniteType k (Localization.AtPrime 𝔮) := inferInstance
  show Algebra.FormallySmooth k (Localization.AtPrime 𝔮)
  rcases expChar_is_prime_or_one k p with hprime | hp1
  swap
  · subst hp1
    haveI : CharZero k := charZero_of_expChar_one' k
    haveI : PerfectField k := PerfectField.ofCharZero
    exact Algebra.FormallySmooth.of_perfectField
  · obtain ⟨s, hs, hsep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hprime H
    have : Algebra.IsSeparable
        ↥(IntermediateField.adjoin k (Set.range ((↑) : s → Localization.AtPrime 𝔮))) (Localization.AtPrime 𝔮) := by
      convert! hsep <;> simp
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

end GenericSmoothnessMinimalPrime

theorem solution
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B) :
    Algebra.IsSmoothAt k 𝔮 := by
  classical
  obtain ⟨p, hp⟩ := ExpChar.exists k
  rcases hp with ⟨hp0⟩ | ⟨hpp, hpc⟩
  · haveI : ExpChar k 1 := ExpChar.zero
    exact GenericSmoothnessMinimalPrime.isSmoothAt_of_forall_linearIndepOn_pow 1 𝔮 h𝔮 (fun s hs => by simp only [pow_one] at hs ⊢; exact hs)
  · haveI : ExpChar k p := ExpChar.prime hpp
    refine GenericSmoothnessMinimalPrime.isSmoothAt_of_forall_linearIndepOn_pow p 𝔮 h𝔮 (fun s hs => ?_)
    refine Algebra.linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense p hpp S hdense
      (fun 𝔰 h𝔰 => ?_) 𝔮 h𝔮 s hs
    obtain ⟨K, iF, iA, hK, hne⟩ := hsep 𝔰 h𝔰
    exact ⟨K, iF, iA, fun t ht => @Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id k K _ iF iA hK p hpp _ t ht, hne⟩
end S_Algebra_isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B) :
    Algebra.IsSmoothAt k 𝔮 := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField.solution
end
section
namespace FermatProofs.S_Algebra_isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset

set_option autoImplicit false

open TensorProduct

universe u

theorem solution
    {k : Type u} [Field k] {A : Type u} [CommRing A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (J : Ideal A)
    [Algebra k (A ⧸ J)] [Algebra.FiniteType k (A ⧸ J)] [IsReduced (A ⧸ J)]
    (S : Set (PrimeSpectrum (A ⧸ J)))
    (hdense : ∀ g : A ⧸ J, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K)) :
    IsOpen {𝔮 : PrimeSpectrum (A ⧸ J) | Algebra.IsSmoothAt k 𝔮.asIdeal ∧
      𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)} ∧
    ∀ 𝔮 : PrimeSpectrum (A ⧸ J), 𝔮.asIdeal ∈ minimalPrimes (A ⧸ J) →
      Algebra.IsSmoothAt k 𝔮.asIdeal ∧ 𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M) := by
  classical
  haveI : Algebra.FinitePresentation k (A ⧸ J) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_, ?_⟩
  · have h1 : IsOpen (Algebra.smoothLocus k (A ⧸ J)) := Algebra.isOpen_smoothLocus
    have h2 : IsOpen (Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)) := Module.isOpen_freeLocus
    have : {𝔮 : PrimeSpectrum (A ⧸ J) | Algebra.IsSmoothAt k 𝔮.asIdeal ∧
        𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)} =
        Algebra.smoothLocus k (A ⧸ J) ∩ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M) := by
      ext 𝔮; rfl
    rw [this]
    exact h1.inter h2
  · intro 𝔮 h𝔮
    refine ⟨Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField S hdense hsep 𝔮.asIdeal h𝔮, ?_⟩
    rw [Module.mem_freeLocus]
    haveI : Ring.KrullDimLE 0 (Localization.AtPrime 𝔮.asIdeal) :=
      Ring.KrullDimLE.of_isLocalization 𝔮.asIdeal h𝔮 (Localization.AtPrime 𝔮.asIdeal)
    letI hF : Field (Localization.AtPrime 𝔮.asIdeal) := Ring.KrullDimLE.isField_of_isReduced.toField
    exact Module.Free.of_divisionRing (Localization.AtPrime 𝔮.asIdeal) _
end S_Algebra_isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct

universe u

theorem Algebra.isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset
    {k : Type u} [Field k] {A : Type u} [CommRing A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (J : Ideal A)
    [Algebra k (A ⧸ J)] [Algebra.FiniteType k (A ⧸ J)] [IsReduced (A ⧸ J)]
    (S : Set (PrimeSpectrum (A ⧸ J)))
    (hdense : ∀ g : A ⧸ J, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K)) :
    IsOpen {𝔮 : PrimeSpectrum (A ⧸ J) | Algebra.IsSmoothAt k 𝔮.asIdeal ∧
      𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)} ∧
    ∀ 𝔮 : PrimeSpectrum (A ⧸ J), 𝔮.asIdeal ∈ minimalPrimes (A ⧸ J) →
      Algebra.IsSmoothAt k 𝔮.asIdeal ∧ 𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset.solution
end
section
namespace FermatProofs.SmoothFreeLocusOpenInClosure

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

namespace Stratum29

section ResidueAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R] {B : Type u} [CommRing B] [Algebra R B]

@[reducible] noncomputable def residueFieldAlgebra
    (h : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R B r = 0) :
    Algebra (IsLocalRing.ResidueField R) B :=
  (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) (algebraMap R B) h).toAlgebra

theorem residueFieldAlgebra_algebraMap_residue
    (h : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R B r = 0) (r : R) :
    @algebraMap (IsLocalRing.ResidueField R) B _ _ (residueFieldAlgebra h) (IsLocalRing.residue R r) =
      algebraMap R B r := rfl

theorem isScalarTower_residueFieldAlgebra
    (h : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R B r = 0) :
    letI := residueFieldAlgebra h
    IsScalarTower R (IsLocalRing.ResidueField R) B := by
  letI := residueFieldAlgebra h
  exact IsScalarTower.of_algebraMap_eq fun r => rfl

theorem algebra_residueField_ext (i₁ i₂ : Algebra (IsLocalRing.ResidueField R) B)
    (h₁ : ∀ r : R, @algebraMap _ _ _ _ i₁ (IsLocalRing.residue R r) = algebraMap R B r)
    (h₂ : ∀ r : R, @algebraMap _ _ _ _ i₂ (IsLocalRing.residue R r) = algebraMap R B r) : i₁ = i₂ :=
  Algebra.algebra_ext _ _ fun x => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    rw [h₁, h₂]

theorem algebraMap_residue_of_isScalarTower [i : Algebra (IsLocalRing.ResidueField R) B]
    [IsScalarTower R (IsLocalRing.ResidueField R) B] (r : R) :
    algebraMap (IsLocalRing.ResidueField R) B (IsLocalRing.residue R r) = algebraMap R B r := by
  rw [IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) B r]
  rfl

end ResidueAlgebra

theorem isSmoothAt_of_algebra_eq {k B : Type u} [CommRing k] [CommRing B] (i₁ i₂ : Algebra k B)
    (e : i₁ = i₂) (𝔮 : Ideal B) [𝔮.IsPrime] (h : @Algebra.IsSmoothAt k B _ _ i₂ 𝔮 _) :
    @Algebra.IsSmoothAt k B _ _ i₁ 𝔮 _ := by
  subst e; exact h

theorem setOf_coe_mem_closure {X : Type u} [TopologicalSpace X] (U : TopologicalSpace.Opens X)
    (S : Set X) : {z : U | (z : X) ∈ closure S} = closure {z : U | (z : X) ∈ S} := by
  have h : IsOpenMap (Subtype.val : U → X) := U.2.isOpenMap_subtype_val
  exact h.preimage_closure_eq_closure_preimage continuous_subtype_val S

theorem image_primeIdealOf_closure {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (S : Set X) :
    (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure S} =
      closure ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ S}) := by
  have e : (fun z : U => hU.primeIdealOf z) = Scheme.homeoOfIso hU.isoSpec := rfl
  rw [e, setOf_coe_mem_closure U S]
  exact (Scheme.homeoOfIso hU.isoSpec).image_closure _

theorem finiteType_chart {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) :
    ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).FiniteType := by
  have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.FiniteType := by
    refine RingHom.FiniteType.of_surjective _ fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x, ?_⟩
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv).hom x = x
    rw [Iso.hom_inv_id]; rfl
  exact h1.comp h2

end Stratum29

open Stratum29

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] (S : Set X)
    (hS : ∀ s ∈ S, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.1 (IsLocalRing.closedPoint R') = s)
    (hSk : ∀ s ∈ S, f s = IsLocalRing.closedPoint R)
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure S})
    ∃ W : X.Opens, (W : Set X) ⊆ U ∧
      ((closure S ∩ (U : Set X)).Nonempty → (closure S ∩ (W : Set X)).Nonempty) ∧
      ∀ (y : X) (hyU : y ∈ U), y ∈ closure S →
        (y ∈ W ↔
          ∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
            𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
            (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
              [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
              Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
            (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
              Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) := by
  letI iRA : Algebra R Γ(X, U) :=
    ((X.presheaf.map (homOfLE le_top).op).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
  intro J

  set S₀ : Set (PrimeSpectrum Γ(X, U)) := (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ S}
    with hS₀def
  have hT : (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure S} = closure S₀ :=
    image_primeIdealOf_closure hU S
  have hJ : J = PrimeSpectrum.vanishingIdeal S₀ := by
    show PrimeSpectrum.vanishingIdeal _ = _
    rw [hT, PrimeSpectrum.vanishingIdeal_closure]
  have hZ : PrimeSpectrum.zeroLocus (J : Set Γ(X, U)) = closure S₀ := by
    rw [hJ, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hrange : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) = closure S₀ := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, hZ]

  have key : ∀ p ∈ S₀, ∃ (R' : Type u) (_ : CommRing R') (_ : IsLocalRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')),
      Algebra.FormallySmooth (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R') ∧
      ∃ c : Γ(X, U) →ₐ[R] R', (IsLocalRing.maximalIdeal R').comap c = p.asIdeal := by
    rintro p ⟨z, hz, rfl⟩
    obtain ⟨R', _, _, _, _, _, hidx, x, hx⟩ := hS z hz
    have hxU : x.1 (IsLocalRing.closedPoint R') ∈ U := by rw [hx]; exact z.2
    obtain ⟨c, hc⟩ :=
      NeronModelInfra.exists_algHom_comap_maximalIdeal_eq_primeIdealOf_of_apply_closedPoint_mem f R' x U hU hxU
    have hz' : (⟨x.1 (IsLocalRing.closedPoint R'), hxU⟩ : U) = z := Subtype.ext hx
    refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hidx.formallySmooth_residueField, c, ?_⟩
    rw [hc, hz']

  have hmJ : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R Γ(X, U) r ∈ J := by
    intro r hr
    rw [hJ, PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    obtain ⟨R', _, _, _, _, -, c, hc⟩ := key p hp
    rw [← hc, Ideal.mem_comap, AlgHom.commutes]
    exact (IsLocalRing.mem_maximalIdeal _).2
      ((map_mem_nonunits_iff (algebraMap R R') r).2 ((IsLocalRing.mem_maximalIdeal r).1 hr))
  have hmB : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R (Γ(X, U) ⧸ J) r = 0 := by
    intro r hr
    rw [← Ideal.Quotient.mk_algebraMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmJ r hr)
  letI ikB : Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J) := residueFieldAlgebra hmB
  haveI itow : IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J) :=
    isScalarTower_residueFieldAlgebra hmB

  haveI : IsReduced (Γ(X, U) ⧸ J) :=
    (Ideal.isRadical_iff_quotient_reduced J).1 (PrimeSpectrum.isRadical_vanishingIdeal _)
  haveI iFT : Algebra.FiniteType R Γ(X, U) := finiteType_chart f U hU
  haveI : Algebra.FiniteType R (Γ(X, U) ⧸ J) := inferInstance
  haveI : Algebra.FiniteType (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  haveI : Algebra.FinitePresentation R Γ(X, U) := Algebra.FinitePresentation.of_finiteType.1 iFT
  haveI : Module.FinitePresentation Γ(X, U) Ω[Γ(X, U)⁄R] := inferInstance
  set S' : Set (PrimeSpectrum (Γ(X, U) ⧸ J)) := PrimeSpectrum.comap (Ideal.Quotient.mk J) ⁻¹' S₀ with hS'def
  have hdense : ∀ g : Γ(X, U) ⧸ J, (∀ 𝔰 ∈ S', g ∈ 𝔰.asIdeal) → g = 0 := by
    intro g hg
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective g
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [hJ, PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    obtain ⟨𝔰, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
      rw [hrange]; exact subset_closure hp
    exact Ideal.mem_comap.1 (hg 𝔰 hp)
  have hsep : ∀ 𝔰 ∈ S', ∃ (K : Type u) (_ : Field K) (_ : Algebra (IsLocalRing.ResidueField R) K),
      Algebra.FormallySmooth (IsLocalRing.ResidueField R) K ∧
        Nonempty (𝔰.asIdeal.ResidueField →ₐ[IsLocalRing.ResidueField R] K) := by
    intro 𝔰 h𝔰
    obtain ⟨R', _, _, _, _, hfs, c, hc⟩ := key _ h𝔰
    have hc' : ∀ a : Γ(X, U), Ideal.Quotient.mk J a ∈ 𝔰.asIdeal ↔ c a ∈ IsLocalRing.maximalIdeal R' := by
      intro a
      have h1 : a ∈ (IsLocalRing.maximalIdeal R').comap c ↔ c a ∈ IsLocalRing.maximalIdeal R' := Ideal.mem_comap
      rw [← h1, hc]
      exact Ideal.mem_comap.symm
    let ψ₀ : Γ(X, U) ⧸ J →+* IsLocalRing.ResidueField R' :=
      Ideal.Quotient.lift J ((IsLocalRing.residue R').comp c.toRingHom) fun a ha => by
        have : Ideal.Quotient.mk J a ∈ 𝔰.asIdeal := by
          rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact 𝔰.asIdeal.zero_mem
        show IsLocalRing.residue R' (c a) = 0
        exact (IsLocalRing.residue_eq_zero_iff _).2 ((hc' a).1 this)
    have hψcomm : ∀ x, ψ₀ (algebraMap (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J) x) =
        algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R') x := by
      intro x
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
      change IsLocalRing.residue R' (c (algebraMap R Γ(X, U) r)) = _
      rw [AlgHom.commutes]
      simp
    let ψ : Γ(X, U) ⧸ J →ₐ[IsLocalRing.ResidueField R] IsLocalRing.ResidueField R' := AlgHom.mk ψ₀ hψcomm
    have hψ : ∀ a, ψ (Ideal.Quotient.mk J a) = IsLocalRing.residue R' (c a) := fun a => rfl
    refine ⟨IsLocalRing.ResidueField R', inferInstance, inferInstance, hfs,
      ⟨Ideal.ResidueField.liftₐ 𝔰.asIdeal ψ ?_ ?_⟩⟩
    · intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker]
      change ψ (Ideal.Quotient.mk J a) = 0
      rw [hψ]
      exact (IsLocalRing.residue_eq_zero_iff _).2 ((hc' a).1 hx)
    · intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      change IsUnit (ψ (Ideal.Quotient.mk J a))
      rw [hψ]
      exact isUnit_iff_ne_zero.2 fun h0 => hx ((hc' a).2 ((IsLocalRing.residue_eq_zero_iff _).1 h0))

  obtain ⟨hopen, hmin⟩ :=
    Algebra.isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset
      (k := IsLocalRing.ResidueField R) Ω[Γ(X, U)⁄R] J S' hdense hsep
  obtain ⟨O, hO, hOG⟩ :=
    ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective).isInducing.isOpen_iff).1 hopen
  have hGiff : ∀ 𝔮 : PrimeSpectrum (Γ(X, U) ⧸ J), PrimeSpectrum.comap (Ideal.Quotient.mk J) 𝔮 ∈ O ↔
      (Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮.asIdeal ∧
        𝔮 ∈ Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) := fun 𝔮 =>
    Set.ext_iff.1 hOG 𝔮
  let W : X.Opens := hU.fromSpec ''ᵁ ⟨O, hO⟩
  have hWmem : ∀ (y : X) (hy : y ∈ U), y ∈ W ↔ hU.primeIdealOf ⟨y, hy⟩ ∈ O := by
    intro y hy
    have := hU.fromSpec.apply_mem_image_iff (U := ⟨O, hO⟩) (x := hU.primeIdealOf ⟨y, hy⟩)
    rw [hU.fromSpec_primeIdealOf] at this
    exact this
  refine ⟨W, ?_, ?_, ?_⟩
  ·
    rintro x ⟨q, -, rfl⟩
    have := hU.range_fromSpec
    rw [Set.ext_iff] at this
    exact (this _).1 ⟨q, rfl⟩
  ·
    rintro ⟨x, hxc, hxU⟩
    obtain ⟨𝔮₁, h𝔮₁⟩ : hU.primeIdealOf ⟨x, hxU⟩ ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
      rw [hrange, ← hT]; exact ⟨⟨x, hxU⟩, hxc, rfl⟩
    obtain ⟨q, hqmin, -⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (Γ(X, U) ⧸ J))) (J := 𝔮₁.asIdeal) bot_le
    haveI hqprime : q.IsPrime := hqmin.1.1
    have hqO : PrimeSpectrum.comap (Ideal.Quotient.mk J) ⟨q, hqprime⟩ ∈ O :=
      (hGiff _).2 (hmin ⟨q, hqprime⟩ hqmin)
    obtain ⟨z, hz, hzq⟩ : PrimeSpectrum.comap (Ideal.Quotient.mk J) ⟨q, hqprime⟩ ∈
        (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure S} := by
      rw [hT, ← hrange]; exact ⟨_, rfl⟩
    refine ⟨z, hz, (hWmem z z.2).2 ?_⟩
    have hzq' : hU.primeIdealOf z = _ := hzq
    change hU.primeIdealOf z ∈ O
    rw [hzq']; exact hqO
  ·
    intro y hyU hyc
    obtain ⟨𝔮₁, h𝔮₁⟩ : hU.primeIdealOf ⟨y, hyU⟩ ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
      rw [hrange, ← hT]; exact ⟨⟨y, hyU⟩, hyc, rfl⟩
    rw [hWmem y hyU, ← h𝔮₁, hGiff]
    constructor
    · rintro ⟨hsm, hfr⟩ 𝔮 _ h𝔮
      have e : (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) = 𝔮₁ := by
        apply PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        apply PrimeSpectrum.ext
        change 𝔮.comap (Ideal.Quotient.mk J) = _
        rw [h𝔮]
      have e' : 𝔮 = 𝔮₁.asIdeal := congrArg PrimeSpectrum.asIdeal e
      subst e'
      refine ⟨?_, hfr⟩
      intro inst tow
      exact isSmoothAt_of_algebra_eq inst _ (algebra_residueField_ext inst _
        (fun r => @algebraMap_residue_of_isScalarTower R _ _ _ _ _ inst tow r)
        (residueFieldAlgebra_algebraMap_residue hmB)) _ hsm
    · intro h
      obtain ⟨hsm, hfr⟩ := h 𝔮₁.asIdeal rfl
      exact ⟨hsm, hfr⟩
end SmoothFreeLocusOpenInClosure
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~exists_algHom_comap_maximalIdeal_eq_primeIdealOf_of_apply_closedPoint_mem TensorProduct"

universe u

theorem NeronModelInfra.exists_opens_inter_closure_eq_setOf_isSmoothAt_and_mem_freeLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] (S : Set X)
    (hS : ∀ s ∈ S, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.1 (IsLocalRing.closedPoint R') = s)
    (hSk : ∀ s ∈ S, f s = IsLocalRing.closedPoint R)
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure S})
    ∃ W : X.Opens, (W : Set X) ⊆ U ∧
      ((closure S ∩ (U : Set X)).Nonempty → (closure S ∩ (W : Set X)).Nonempty) ∧
      ∀ (y : X) (hyU : y ∈ U), y ∈ closure S →
        (y ∈ W ↔
          ∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
            𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
            (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
              [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
              Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
            (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
              Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) := by p2m_exact_reverting @_root_.FermatProofs.SmoothFreeLocusOpenInClosure.solution
end
section

namespace FermatProofs.IndexOneClosedStratification

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

namespace Partition29

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

def IsIdxSpec (y : X) : Prop :=
  ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
    (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.1 (IsLocalRing.closedPoint R') = y

def GoodClause (C : Set X) (U : X.Opens) (hU : IsAffineOpen U) (y : X) (hyU : y ∈ U) : Prop :=
  letI : Algebra R Γ(X, U) :=
    ((X.presheaf.map (homOfLE le_top).op).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
  let J : Ideal Γ(X, U) :=
    PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ C})
  ∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
    𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
    (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
      [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
      Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
    (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
      Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])

def Good (C : Set X) : Set X := {y | ∃ (U : X.Opens) (hU : IsAffineOpen U) (hyU : y ∈ U), GoodClause f C U hU y hyU}

def step (S : Set X) : Set X := S \ Good f (closure S)

theorem step_subset (S : Set X) : step f S ⊆ S := Set.diff_subset

theorem iterate_step_subset (S : Set X) (n : ℕ) : (step f)^[n] S ⊆ S := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_subset f _).trans ih

theorem iterate_step_succ_subset (S : Set X) (n : ℕ) : (step f)^[n + 1] S ⊆ (step f)^[n] S := by
  rw [Function.iterate_succ_apply']; exact step_subset f _

end Partition29

open Partition29

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (t : ℕ) (Y : ℕ → Set X), (∀ i, IsClosed (Y i)) ∧ (∀ i, Y (i + 1) ⊆ Y i) ∧ Y t = ∅ ∧
      (∀ y ∈ Y 0, f y = IsLocalRing.closedPoint R) ∧ (∀ y ∈ Y 0, y ∉ (f.smoothLocus : Set X)) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          x.1 (IsLocalRing.closedPoint R') ∉ (f.smoothLocus : Set X) →
          x.1 (IsLocalRing.closedPoint R') ∈ Y 0) ∧
      (∀ (i : ℕ), i < t → ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
        [Algebra R R'] [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          x.1 (IsLocalRing.closedPoint R') ∈ Y i → x.1 (IsLocalRing.closedPoint R') ∉ Y (i + 1) →
          ∃ (U : X.Opens) (hU : IsAffineOpen U) (hxU : x.1 (IsLocalRing.closedPoint R') ∈ U),
            (∀ y ∈ (U : Set X), y ∉ Y (i + 1)) ∧
            letI : Algebra R Γ(X, U) :=
              ((X.presheaf.map (homOfLE le_top).op).hom.comp
                (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
            let J : Ideal Γ(X, U) :=
              PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i})

            (∀ g : Γ(X, U),
              (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
                [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
                ∀ c : Γ(X, U) →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
                  g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J) ∧

            (∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
              𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨x.1 (IsLocalRing.closedPoint R'), hxU⟩).asIdeal →
              (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
                [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
                Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
              (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
                Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]))) := by
  classical

  let S₀ : Set X := {y | IsIdxSpec f y ∧ y ∉ (f.smoothLocus : Set X)}
  let Sq : ℕ → Set X := fun n => (step f)^[n] S₀
  have hSq_succ : ∀ n, Sq (n + 1) = step f (Sq n) := fun n => Function.iterate_succ_apply' (step f) n S₀

  have hidx_k : ∀ y : X, IsIdxSpec f y → f y = IsLocalRing.closedPoint R := by
    rintro y ⟨R', _, _, _, _, _, _, x, rfl⟩
    show (x.1 ≫ f).base (IsLocalRing.closedPoint R') = _
    rw [x.2]
    exact IsLocalRing.comap_closedPoint (algebraMap R R')
  have hSqidx : ∀ n, ∀ y ∈ Sq n, IsIdxSpec f y := fun n y hy => (iterate_step_subset f S₀ n hy).1
  have hSqk : ∀ n, ∀ y ∈ Sq n, f y = IsLocalRing.closedPoint R := fun n y hy => hidx_k y (hSqidx n y hy)

  have hSq_shape : ∀ n, ∀ s ∈ Sq n, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : Algebra R R') (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.1 (IsLocalRing.closedPoint R') = s :=
    fun n s hs => hSqidx n s hs

  have exists_place_above₆ : IsClosed {y : X | f y = IsLocalRing.closedPoint R} := by
    have h1 : IsClosed ({IsLocalRing.closedPoint R} : Set (Spec (CommRingCat.of R))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (IsLocalRing.maximalIdeal.isMaximal R)
    exact h1.preimage f.base.hom.continuous
  have hYk : ∀ n, ∀ y ∈ closure (Sq n), f y = IsLocalRing.closedPoint R := fun n =>
    (exists_place_above₆.closure_subset_iff.mpr (fun y hy => hSqk n y hy))
  have hyp353 : ∀ y ∈ closure (Sq 0), y ∉ (f.smoothLocus : Set X) := by
    have : closure (Sq 0) ⊆ (f.smoothLocus : Set X)ᶜ :=
      (f.smoothLocus.2.isClosed_compl).closure_subset_iff.mpr (fun y hy => hy.2)
    exact fun y hy => this hy

  have hstrict : ∀ S : Set X, S ⊆ S₀ → S.Nonempty → ¬ closure S ⊆ closure (step f S) := by
    intro S hS ⟨s, hs⟩ hle

    obtain ⟨_, ⟨U, hU, rfl⟩, hsU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
    obtain ⟨W, hWU, hWne, hWgood⟩ :=
      NeronModelInfra.exists_opens_inter_closure_eq_setOf_isSmoothAt_and_mem_freeLocus f S
        (fun s hs => (hS hs).1) (fun s hs => hidx_k s (hS hs).1) U hU
    obtain ⟨w, hwS, hwW⟩ := hWne ⟨s, subset_closure hs, hsU⟩

    have hmiss : closure (step f S) ⊆ (W : Set X)ᶜ := by
      refine (W.2.isClosed_compl).closure_subset_iff.mpr ?_
      rintro y ⟨hyS, hyngood⟩ hyW
      exact hyngood ⟨U, hU, hWU hyW, (hWgood y (hWU hyW) (subset_closure hyS)).mp hyW⟩
    exact hmiss (hle hwS) hwW

  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  have hterm : ∃ t : ℕ, Sq t = ∅ := by
    by_contra hne
    push_neg at hne

    have hchain : ∀ n, (⟨closure (Sq (n + 1)), isClosed_closure⟩ : TopologicalSpace.Closeds X) <
        ⟨closure (Sq n), isClosed_closure⟩ := by
      intro n
      refine lt_of_le_of_ne ?_ ?_
      · exact closure_mono (by rw [hSq_succ]; exact step_subset f _)
      · intro h
        have h' : closure (Sq n) ⊆ closure (Sq (n + 1)) := by
          have := congrArg (fun C : TopologicalSpace.Closeds X => (C : Set X)) h
          exact this.symm.subset
        rw [hSq_succ] at h'
        exact hstrict (Sq n) (iterate_step_subset f S₀ n) (hne n) h'
    exact (RelEmbedding.natGT (fun n => (⟨closure (Sq n), isClosed_closure⟩ : TopologicalSpace.Closeds X)) hchain).not_wellFounded
      wellFounded_lt
  obtain ⟨t, ht⟩ := hterm

  have hmemSq : ∀ (i : ℕ) (y : X), y ∈ S₀ → y ∈ closure (Sq i) → y ∈ Sq i := by
    intro i
    induction i with
    | zero => exact fun y hy _ => hy
    | succ j ih =>
      intro y hy0 hyY
      have hyj : y ∈ Sq j := ih y hy0 (closure_mono (by rw [hSq_succ]; exact step_subset f _) hyY)
      rw [hSq_succ]
      refine ⟨hyj, ?_⟩
      rintro ⟨U, hU, hyU, hgood⟩
      obtain ⟨W, hWU, -, hWgood⟩ :=
        NeronModelInfra.exists_opens_inter_closure_eq_setOf_isSmoothAt_and_mem_freeLocus f (Sq j)
          (hSq_shape j) (hSqk j) U hU
      have hyW : y ∈ W := (hWgood y hyU (subset_closure hyj)).mpr hgood
      have hmiss : closure (step f (Sq j)) ⊆ (W : Set X)ᶜ := by
        refine (W.2.isClosed_compl).closure_subset_iff.mpr ?_
        rintro y' ⟨hy'S, hy'ngood⟩ hy'W
        exact hy'ngood ⟨U, hU, hWU hy'W, (hWgood y' (hWU hy'W) (subset_closure hy'S)).mp hy'W⟩
      rw [hSq_succ] at hyY
      exact hmiss hyY hyW

  refine ⟨t, fun n => closure (Sq n), fun n => isClosed_closure,
    fun n => closure_mono (by rw [hSq_succ]; exact step_subset f _), by show closure (Sq t) = ∅; rw [ht, closure_empty],
    hYk 0, hyp353, ?_, ?_⟩
  ·
    intro R' _ _ _ _ _ hR' x hx
    exact subset_closure ⟨⟨R', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hR', x, rfl⟩, hx⟩
  ·
    intro i hi R' _ _ _ _ _ hR' x hyi hyi1
    set y := x.1 (IsLocalRing.closedPoint R') with hy
    have hy0 : y ∈ S₀ := ⟨⟨R', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hR', x, rfl⟩,
      hyp353 y (closure_mono (iterate_step_subset f S₀ i) hyi)⟩
    have hySi : y ∈ Sq i := hmemSq i y hy0 hyi
    have hgood : y ∈ Good f (closure (Sq i)) := by
      by_contra h
      exact hyi1 (subset_closure (by rw [hSq_succ]; exact ⟨hySi, h⟩))
    obtain ⟨U, hU, hyU, hgoodU⟩ := hgood

    letI algU : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    have hmem_basic : ∀ (h : Γ(X, U)) (z : X) (hz : z ∈ U), z ∈ X.basicOpen h ↔ h ∉ (hU.primeIdealOf ⟨z, hz⟩).asIdeal := by
      intro h z hz
      rw [← PrimeSpectrum.mem_basicOpen, show (hU.primeIdealOf ⟨z, hz⟩ ∈ PrimeSpectrum.basicOpen h) ↔
        hU.primeIdealOf ⟨z, hz⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen h from by rw [hU.fromSpec_preimage_basicOpen]; rfl]
      show z ∈ X.basicOpen h ↔ hU.fromSpec.base (hU.primeIdealOf ⟨z, hz⟩) ∈ X.basicOpen h
      rw [hU.fromSpec_primeIdealOf]
    obtain ⟨h, hhvan, hhy⟩ : ∃ h : Γ(X, U), (∀ z : U, (z : X) ∈ closure (Sq (i + 1)) → h ∈ (hU.primeIdealOf z).asIdeal) ∧
        h ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      let T : Set (PrimeSpectrum Γ(X, U)) := (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure (Sq (i + 1))}
      have hT : IsClosed T := by
        have hcl : IsClosed {z : U | (z : X) ∈ closure (Sq (i + 1))} := isClosed_closure.preimage continuous_subtype_val
        have : T = Scheme.homeoOfIso hU.isoSpec '' {z : U | (z : X) ∈ closure (Sq (i + 1))} := by
          ext q
          simp only [T, Set.mem_image, Scheme.homeoOfIso_apply]
          rfl
        rw [this]
        exact (Scheme.homeoOfIso hU.isoSpec).isClosed_image.mpr hcl
      have hyT : hU.primeIdealOf ⟨y, hyU⟩ ∉ T := by
        rintro ⟨z, hz, hzy⟩
        apply hyi1
        have : (z : X) = y := by
          have := congrArg (fun q => hU.fromSpec.base q) hzy
          simpa only [IsAffineOpen.fromSpec_primeIdealOf] using this
        rw [← this]; exact hz
      have hnot : ¬ ((PrimeSpectrum.vanishingIdeal T : Ideal Γ(X, U)) ≤ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) := by
        intro hle
        apply hyT
        have : hU.primeIdealOf ⟨y, hyU⟩ ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal T : Set Γ(X, U)) := hle
        rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hT.closure_eq] at this
      obtain ⟨h, hhI, hhy⟩ := Set.not_subset.mp hnot
      refine ⟨h, fun z hz => ?_, hhy⟩
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hhI _ ⟨z, hz, rfl⟩
    have hyh : y ∈ X.basicOpen h := (hmem_basic h y hyU).mpr hhy
    refine ⟨X.basicOpen h, hU.basicOpen h, hyh, ?_, ?_, ?_⟩
    · intro z hz hz'
      have hzU : z ∈ U := X.basicOpen_le h hz
      exact (hmem_basic h z hzU).mp hz (hhvan ⟨z, hzU⟩ hz')
    ·
      exact NeronModelInfra.mem_vanishingIdeal_closure_of_forall_indexOne_algHom f (Sq i) (hSq_shape i)
        (X.basicOpen h) (hU.basicOpen h)
    ·
      exact NeronModelInfra.isSmoothAt_and_mem_freeLocus_basicOpen_of_isSmoothAt_of_mem_freeLocus f (closure (Sq i))
        (hYk i) U hU h y hyU hyh hgoodU
end IndexOneClosedStratification
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

theorem NeronModelInfra.exists_antitone_isClosed_forall_indexOne_chart_of_smooth_pullback_snd
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (t : ℕ) (Y : ℕ → Set X), (∀ i, IsClosed (Y i)) ∧ (∀ i, Y (i + 1) ⊆ Y i) ∧ Y t = ∅ ∧
      (∀ y ∈ Y 0, f y = IsLocalRing.closedPoint R) ∧ (∀ y ∈ Y 0, y ∉ (f.smoothLocus : Set X)) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          x.1 (IsLocalRing.closedPoint R') ∉ (f.smoothLocus : Set X) →
          x.1 (IsLocalRing.closedPoint R') ∈ Y 0) ∧
      (∀ (i : ℕ), i < t → ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
        [Algebra R R'] [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          x.1 (IsLocalRing.closedPoint R') ∈ Y i → x.1 (IsLocalRing.closedPoint R') ∉ Y (i + 1) →
          ∃ (U : X.Opens) (hU : IsAffineOpen U) (hxU : x.1 (IsLocalRing.closedPoint R') ∈ U),
            (∀ y ∈ (U : Set X), y ∉ Y (i + 1)) ∧
            letI : Algebra R Γ(X, U) :=
              ((X.presheaf.map (homOfLE le_top).op).hom.comp
                (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
            let J : Ideal Γ(X, U) :=
              PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y i})

            (∀ g : Γ(X, U),
              (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
                [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
                ∀ c : Γ(X, U) →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
                  g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J) ∧

            (∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
              𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨x.1 (IsLocalRing.closedPoint R'), hxU⟩).asIdeal →
              (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
                [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
                Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
              (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
                Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]))) := by p2m_exact_reverting @_root_.FermatProofs.IndexOneClosedStratification.solution
end
