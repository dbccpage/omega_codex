import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.KrullHeightDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ReducedInducedSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.PartialAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentGeometricallyConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedClosedSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianSmoothIdentityComponentPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Topology.KrullDimension.ProperClosedSubset
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianFixedPointOfAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianAffineOfFixedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianStableSubsetOfNonProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianComplementOfProperSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FiniteOfRelativeDimensionZero
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Hom IsAffineOpen.SpecMap_appLE_fromSpec LocallyOfFiniteType Spec IsIntegral Spec.map Scheme Scheme.basicOpen_zero IsReduced exists_isAffineOpen_mem_and_subset isAffineOpen_top IsAffineOpen.comap_primeIdealOf_appLE IsAffineOpen.primeIdealOf IsAffineOpen Scheme.Hom.comp_apply range_eq_univ Scheme.IdealSheafData Scheme.ΓSpecIso isIntegral_of_irreducibleSpace_of_isReduced Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker"
p2m_open "AlgebraicGeometry"

namespace FibreDimensionC1

section Algebra

theorem height_eq_ringKrullDim_of_isMaximal (k : Type u) [Field k] {A : Type v} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  have h := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k m
  have h0 : ringKrullDim (A ⧸ m) = 0 := by
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    exact ringKrullDim_eq_zero_of_field (A ⧸ m)
  rwa [h0, add_zero] at h

theorem exists_ringKrullDim_eq_natCast (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have hfin : m.height ≠ ⊤ := by
    haveI : m.FiniteHeight := inferInstance
    exact Ideal.height_ne_top hm.ne_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨n, ?_⟩
  rw [← height_eq_ringKrullDim_of_isMaximal k m, ← hn]
  rfl

theorem ringKrullDim_le_ringKrullDim_localization (k : Type u) [Field k] {A : Type v} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {g : A} (hg : g ≠ 0)
    (L : Type v) [CommRing L] [Algebra A L] [IsLocalization.Away g L] :
    ringKrullDim A ≤ ringKrullDim L := by
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)

  have hjac : (⊥ : Ideal A).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_noZeroDivisors]
  have hg' : g ∉ (⊥ : Ideal A).jacobson := by rw [hjac]; simpa using hg
  rw [Ideal.jacobson, Ideal.mem_sInf] at hg'
  simp only [Set.mem_setOf_eq, not_forall, exists_prop] at hg'
  obtain ⟨M, ⟨-, hM⟩, hgM⟩ := hg'
  haveI : M.IsMaximal := hM

  have hdisj : Disjoint ((Submonoid.powers g : Submonoid A) : Set A) (M : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hgM (hM.isPrime.mem_of_pow_mem n hn)
  have hMap : (M.map (algebraMap A L)).height = M.height :=
    IsLocalization.height_map_of_disjoint (Submonoid.powers g) M hdisj
  haveI : (M.map (algebraMap A L)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) L M hM.isPrime hdisj
  calc ringKrullDim A = M.height := (height_eq_ringKrullDim_of_isMaximal k M).symm
    _ = (M.map (algebraMap A L)).height := by rw [hMap]
    _ ≤ ringKrullDim L := Ideal.height_le_ringKrullDim_of_isPrime

theorem exists_minimalPrime_ringKrullDim_le (k : Type u) [Field k] {A : Type v} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {B : Type v} [CommRing B]
    [IsNoetherianRing B] (φ : B →+* A) (P : Ideal A) [P.IsPrime] (m : Ideal B) [hm : m.IsMaximal]
    (hmP : m = P.comap φ) :
    ∃ Q : Ideal A, Q.IsPrime ∧ Q ≤ P ∧ m.map φ ≤ Q ∧
      ringKrullDim A ≤ ringKrullDim (A ⧸ Q) +
        ((m.map (Ideal.Quotient.mk (RingHom.ker φ))).height : WithBot ℕ∞) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A

  set J : Ideal A := m.map φ with hJ
  have hJP : J ≤ P := by rw [hJ, Ideal.map_le_iff_le_comap, hmP]
  obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
  haveI hQ : Q.IsPrime := hQmin.1.1
  have hJQ : J ≤ Q := hQmin.1.2
  refine ⟨Q, hQ, hQP, hJQ, ?_⟩

  set I : Ideal B := RingHom.ker φ with hI
  let ψ : B ⧸ I →+* A := RingHom.kerLift φ
  have hψmk : ψ.comp (Ideal.Quotient.mk I) = φ := RingHom.ext fun b => RingHom.kerLift_mk φ b
  letI : Algebra (B ⧸ I) A := ψ.toAlgebra

  set m' : Ideal (B ⧸ I) := m.map (Ideal.Quotient.mk I) with hm'
  have hIm : I ≤ m := by
    rw [hmP, hI, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hm'c : m'.comap (Ideal.Quotient.mk I) = m := by
    rw [hm', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hIm]
  haveI hm'max : m'.IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hm).resolve_left ?_
    intro htop
    apply hm.ne_top
    rw [← hm'c]
    change Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) m) = ⊤
    rw [htop, Ideal.comap_top]
  have hm'J : m'.map (algebraMap (B ⧸ I) A) = J := by
    show (m.map (Ideal.Quotient.mk I)).map ψ = m.map φ
    rw [Ideal.map_map, hψmk]
  haveI : Q.LiesOver m' := by
    refine ⟨(hm'max.eq_of_le ?_ ?_)⟩
    · exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.under_def, ← Ideal.map_le_iff_le_comap, hm'J]
      exact hJQ

  have hkrull := Ideal.height_le_height_add_of_liesOver m' Q
  rw [hm'J] at hkrull
  have hQJ : (Q.map (Ideal.Quotient.mk J)).height = 0 := by
    obtain ⟨q, hq, hqQ⟩ : ∃ q ∈ minimalPrimes (A ⧸ J), Ideal.comap (Ideal.Quotient.mk J) q = Q := by
      have : Q ∈ Ideal.comap (Ideal.Quotient.mk J) '' minimalPrimes (A ⧸ J) := by
        rw [← Ideal.minimalPrimes_eq_comap]; exact hQmin
      exact this
    have hqeq : Q.map (Ideal.Quotient.mk J) = q := by
      rw [← hqQ, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    haveI : q.IsPrime := hq.1.1
    rw [hqeq]
    exact Ideal.height_eq_zero_iff.mpr hq
  rw [hQJ, add_zero] at hkrull

  have hdimf := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
  rw [← hdimf, add_comm]
  have hk' : ((Q.height : ℕ∞) : WithBot ℕ∞) ≤ ((m'.height : ℕ∞) : WithBot ℕ∞) := by
    exact_mod_cast hkrull
  exact add_le_add_right hk' _

end Algebra

section TopologyB

attribute [local instance] specializationOrder

theorem topologicalKrullDim_le_of_forall_exists_isOpenEmbedding {X : Type u} [TopologicalSpace X]
    [QuasiSober X] [T0Space X] (n : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (U : Type u) (_ : TopologicalSpace U) (g : U → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim U ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨U, _, g, hg, ⟨y, rfl⟩, hU⟩ := h x
  haveI : QuasiSober U := hg.quasiSober
  haveI : T0Space U := hg.isEmbedding.t0Space
  rw [hg.coheight_eq (x := y)]
  calc (↑(Order.coheight y) : WithBot ℕ∞) ≤ Order.krullDim U := Order.coheight_le_krullDim _
    _ = topologicalKrullDim U :=
        (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U))).symm
    _ ≤ n := hU

end TopologyB

section TopologyB2

theorem topologicalKrullDim_affineOpen {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    topologicalKrullDim ↥U = ringKrullDim Γ(X, U) := by
  have h : topologicalKrullDim (Spec Γ(X, U)) = ringKrullDim Γ(X, U) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph] at h
  exact h

theorem topologicalKrullDim_zeroLocus {A : Type u} [CommRing A] (I : Ideal A) :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set A)) = ringKrullDim (A ⧸ I) := by
  have hce := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (A ⧸ I) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have hr : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      PrimeSpectrum.zeroLocus (I : Set A) := by
    rw [range_comap_of_surjective (A ⧸ I) _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  let e : PrimeSpectrum (A ⧸ I) ≃ₜ PrimeSpectrum.zeroLocus (I : Set A) :=
    hce.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (A ⧸ I)]
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).symm

theorem topologicalKrullDim_le_of_isEmbedding_image {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) (s : Set X) (t : Set Y)
    (hst : f '' s ⊆ t) : topologicalKrullDim s ≤ topologicalKrullDim t := by
  let φ : s → t := fun z => ⟨f z.1, hst ⟨z.1, z.2, rfl⟩⟩
  have hφ : IsInducing φ := (hf.isInducing.comp IsInducing.subtypeVal).codRestrict _
  exact Topology.IsInducing.topologicalKrullDim_le hφ

end TopologyB2

section Integral

variable {k : Type u} [Field k]

noncomputable abbrev chartAlgebra {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    Algebra k Γ(X, U) :=
  ((fX.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

theorem chart_finiteType {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType fX] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := chartAlgebra fX U
    Algebra.FiniteType k Γ(X, U) := by
  have h1 : (fX.appLE ⊤ U le_top).hom.FiniteType :=
    fX.finiteType_appLE (isAffineOpen_top _) hU le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

theorem topologicalKrullDim_le_ringKrullDim {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType fX] [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (hUne : (U : Set X).Nonempty) :
    topologicalKrullDim X ≤ ringKrullDim Γ(X, U) := by
  refine topologicalKrullDim_le_of_forall_exists_isOpenEmbedding (X := X) _ fun ξ => ?_
  obtain ⟨U', hU', hξU', -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := ξ) (U := ⊤) trivial
  refine ⟨↥U', inferInstance, Subtype.val, U'.2.isOpenEmbedding_subtypeVal, ⟨⟨ξ, hξU'⟩, rfl⟩, ?_⟩
  rw [topologicalKrullDim_affineOpen hU']

  obtain ⟨z, hzU, hzU'⟩ := nonempty_preirreducible_inter U.2 U'.2 hUne ⟨ξ, hξU'⟩
  obtain ⟨g, hgU, hzg⟩ := hU'.exists_basicOpen_le ⟨z, hzU⟩ hzU'
  have hg : g ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hzg
    exact hzg

  haveI : Nonempty U' := ⟨⟨ξ, hξU'⟩⟩
  letI := chartAlgebra fX U'
  haveI := chart_finiteType fX hU'
  haveI := hU'.isLocalization_basicOpen g
  have h1 : ringKrullDim Γ(X, U') ≤ ringKrullDim Γ(X, X.basicOpen g) :=
    ringKrullDim_le_ringKrullDim_localization k hg _
  have h2 : ringKrullDim Γ(X, X.basicOpen g) = topologicalKrullDim ↥(X.basicOpen g) :=
    (topologicalKrullDim_affineOpen (hU'.basicOpen g)).symm
  have h3 : topologicalKrullDim ↥(X.basicOpen g) ≤ topologicalKrullDim ↥U :=
    Topology.IsInducing.topologicalKrullDim_le (IsEmbedding.inclusion hgU).isInducing
  rw [← topologicalKrullDim_affineOpen hU]
  exact h1.trans (h2.le.trans h3)

theorem main_integral {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fX] [IsIntegral X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fY]
    (o : X ⟶ Y) (_ho : o ≫ fY = fX) {y : ↥Y} (hy : IsClosed ({y} : Set ↥Y))
    {x : ↥X} (hx : o x = y) :
    ∃ Z : Set ↥X, x ∈ Z ∧ Z ⊆ o ⁻¹' {y} ∧ IsIrreducible Z ∧ IsClosed Z ∧
      topologicalKrullDim ↥X ≤
        topologicalKrullDim ↥Z + topologicalKrullDim ↥(closure (Set.range o)) := by

  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := ⊤) trivial
  have hxV : x ∈ o ⁻¹ᵁ V := by show o x ∈ V; rw [hx]; exact hyV
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  have hUV' : U ≤ o ⁻¹ᵁ V := hUV

  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI algA := chartAlgebra fX U
  haveI : Algebra.FiniteType k Γ(X, U) := chart_finiteType fX hU
  haveI : IsNoetherianRing Γ(Y, V) := by
    letI := chartAlgebra fY V
    haveI : Algebra.FiniteType k Γ(Y, V) := chart_finiteType fY hV
    exact Algebra.FiniteType.isNoetherianRing k Γ(Y, V)
  let φ : Γ(Y, V) →+* Γ(X, U) := (o.appLE V U hUV').hom

  let px : PrimeSpectrum Γ(X, U) := hU.primeIdealOf ⟨x, hxU⟩
  let py : PrimeSpectrum Γ(Y, V) := hV.primeIdealOf ⟨y, hyV⟩
  haveI hmax : py.asIdeal.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨y, hyV⟩ hy
  have hcomap : px.comap φ = py := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE (f := o) V hV U hU hUV' hxU

    have : (⟨o x, hUV' hxU⟩ : V) = ⟨y, hyV⟩ := Subtype.ext hx
    rw [this] at h
    exact h
  have hmP : py.asIdeal = px.asIdeal.comap φ := by
    rw [← hcomap]; rfl

  obtain ⟨Q, hQ, hQP, hmQ, hdim⟩ :=
    exists_minimalPrime_ringKrullDim_le k φ px.asIdeal py.asIdeal hmP

  let Z₀ : Set (PrimeSpectrum Γ(X, U)) := PrimeSpectrum.zeroLocus (Q : Set Γ(X, U))
  let ι : PrimeSpectrum Γ(X, U) → X := fun p => hU.fromSpec p
  have hιemb : IsOpenEmbedding ι := hU.fromSpec.isOpenEmbedding
  let Z : Set X := closure (ι '' Z₀)
  have hxZ₀ : px ∈ Z₀ := by
    show px ∈ PrimeSpectrum.zeroLocus (Q : Set Γ(X, U))
    rw [PrimeSpectrum.mem_zeroLocus]
    exact hQP
  have hιpx : ι px = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  refine ⟨Z, ?_, ?_, ?_, isClosed_closure, ?_⟩
  ·
    exact subset_closure ⟨px, hxZ₀, hιpx⟩
  ·
    refine closure_minimal ?_ (hy.preimage o.continuous)
    rintro _ ⟨p, hp, rfl⟩
    show o (hU.fromSpec p) = y
    have hsq := congrArg (fun f => f p) (congrArg (fun f : Spec Γ(X, U) ⟶ Y => (f : _ → Y))
      (IsAffineOpen.SpecMap_appLE_fromSpec o hV hU hUV'))
    simp only [Scheme.Hom.comp_apply] at hsq
    rw [← hsq]

    have hcp : PrimeSpectrum.comap φ p = py := by
      apply PrimeSpectrum.ext
      refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
      rw [PrimeSpectrum.comap_asIdeal, ← Ideal.map_le_iff_le_comap]
      exact hmQ.trans ((PrimeSpectrum.mem_zeroLocus _ _).mp hp)
    have : Spec.map (o.appLE V U hUV') p = py := hcp
    rw [this]
    exact hV.fromSpec_primeIdealOf ⟨y, hyV⟩
  ·
    refine IsIrreducible.closure (IsIrreducible.image ?_ ι hιemb.continuous.continuousOn)
    rw [PrimeSpectrum.isIrreducible_zeroLocus_iff, Ideal.IsPrime.radical hQ]
    exact hQ
  ·
    have hX : topologicalKrullDim X ≤ ringKrullDim Γ(X, U) :=
      topologicalKrullDim_le_ringKrullDim fX hU ⟨x, hxU⟩
    have hZ : ringKrullDim (Γ(X, U) ⧸ Q) ≤ topologicalKrullDim Z := by
      rw [← topologicalKrullDim_zeroLocus Q]
      exact topologicalKrullDim_le_of_isEmbedding_image hιemb.isEmbedding Z₀ Z subset_closure
    have hI : ((Ideal.map (Ideal.Quotient.mk (RingHom.ker φ)) py.asIdeal).height : WithBot ℕ∞) ≤
        topologicalKrullDim (closure (Set.range o)) := by
      refine (Ideal.height_le_ringKrullDim_of_ne_top ?_).trans ?_
      ·
        intro htop
        apply hmax.ne_top
        have hIm : RingHom.ker φ ≤ py.asIdeal := by
          rw [hmP, RingHom.ker_eq_comap_bot]; exact Ideal.comap_mono bot_le
        have := congrArg (Ideal.comap (Ideal.Quotient.mk (RingHom.ker φ))) htop
        rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
          Ideal.mk_ker, sup_eq_left.mpr hIm, Ideal.comap_top] at this
      ·
        rw [← topologicalKrullDim_zeroLocus (RingHom.ker φ), ← PrimeSpectrum.closure_range_comap]
        let ιV : PrimeSpectrum Γ(Y, V) → Y := fun p => hV.fromSpec p
        have hιV : IsOpenEmbedding ιV := hV.fromSpec.isOpenEmbedding
        refine topologicalKrullDim_le_of_isEmbedding_image hιV.isEmbedding _ _ ?_
        refine (image_closure_subset_closure_image hιV.continuous).trans (closure_mono ?_)
        rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
        refine ⟨ι p, ?_⟩
        have hsq := congrArg (fun f => f p) (congrArg (fun f : Spec Γ(X, U) ⟶ Y => (f : _ → Y))
          (IsAffineOpen.SpecMap_appLE_fromSpec o hV hU hUV'))
        simp only [Scheme.Hom.comp_apply] at hsq
        exact hsq.symm
    calc topologicalKrullDim X ≤ ringKrullDim Γ(X, U) := hX
      _ ≤ ringKrullDim (Γ(X, U) ⧸ Q) +
          ((Ideal.map (Ideal.Quotient.mk (RingHom.ker φ)) py.asIdeal).height : WithBot ℕ∞) := hdim
      _ ≤ topologicalKrullDim Z + topologicalKrullDim (closure (Set.range o)) := add_le_add hZ hI

end Integral

section Reduction

open AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k]

theorem main {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fX] [IrreducibleSpace ↥X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fY]
    (o : X ⟶ Y) (ho : o ≫ fY = fX) {y : ↥Y} (hy : IsClosed ({y} : Set ↥Y))
    {x : ↥X} (hx : o x = y) :
    ∃ Z : Set ↥X, x ∈ Z ∧ Z ⊆ o ⁻¹' {y} ∧ IsIrreducible Z ∧ IsClosed Z ∧
      topologicalKrullDim ↥X ≤
        topologicalKrullDim ↥Z + topologicalKrullDim ↥(closure (Set.range o)) := by

  let Xr : Scheme.{u} := (vanishingIdeal (⊤ : Closeds X)).subscheme
  let ι : Xr ⟶ X := (vanishingIdeal (⊤ : Closeds X)).subschemeι
  haveI : IsReduced Xr :=
    (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker
      (⊤ : Closeds X)).1
  have hrange : Set.range ι = Set.univ := by
    show Set.range (vanishingIdeal (⊤ : Closeds X)).subschemeι = Set.univ
    rw [range_subschemeι]
    apply Set.eq_univ_of_univ_subset
    have : (⊤ : Closeds X) ≤ (vanishingIdeal (⊤ : Closeds X)).support :=
      le_support_iff_le_vanishingIdeal.mpr le_rfl
    exact this
  have hsurj : Function.Surjective ι := Set.range_eq_univ.mp hrange
  have hemb : IsEmbedding ι := ι.isClosedEmbedding.isEmbedding
  let e : Xr ≃ₜ X := hemb.toHomeomorphOfSurjective hsurj
  have he : ∀ z, e z = ι z := fun z => rfl
  haveI : IrreducibleSpace Xr := e.irreducibleSpace_iff.mpr inferInstance
  haveI : IsIntegral Xr := isIntegral_of_irreducibleSpace_of_isReduced Xr

  obtain ⟨x', hx'⟩ := hsurj x
  have hx'' : (ι ≫ o) x' = y := by rw [Scheme.Hom.comp_apply, hx', hx]
  obtain ⟨Z', hxZ', hZ'fib, hZ'irr, hZ'cl, hdim⟩ :=
    main_integral (ι ≫ fX) fY (ι ≫ o) (by rw [Category.assoc, ho]) hy hx''
  refine ⟨ι '' Z', ⟨x', hxZ', hx'⟩, ?_, hZ'irr.image _ ι.continuous.continuousOn,
    ι.isClosedEmbedding.isClosedMap _ hZ'cl, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := hZ'fib hz
    rwa [Set.mem_preimage, Scheme.Hom.comp_apply] at this
  · have h1 : topologicalKrullDim X = topologicalKrullDim Xr :=
      (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).symm
    have h2 : topologicalKrullDim Z' ≤ topologicalKrullDim (ι '' Z') :=
      topologicalKrullDim_le_of_isEmbedding_image hemb Z' _ le_rfl
    have h3 : closure (Set.range (ι ≫ o)) = closure (Set.range o) := by
      congr 1
      ext z
      simp only [Set.mem_range, Scheme.Hom.comp_apply]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨w', rfl⟩ := hsurj w
        exact ⟨w', rfl⟩
    rw [h1, ← h3]
    exact hdim.trans (add_le_add h2 le_rfl)

end Reduction

end FibreDimensionC1

end AlgebraicGeometry

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton.AlgebraicGeometry"

theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fX] [IrreducibleSpace ↥X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fY]
    (o : X ⟶ Y) (ho : o ≫ fY = fX) {y : ↥Y} (hy : IsClosed ({y} : Set ↥Y))
    {x : ↥X} (hx : o x = y) :
    ∃ Z : Set ↥X, x ∈ Z ∧ Z ⊆ o ⁻¹' {y} ∧ IsIrreducible Z ∧ IsClosed Z ∧
      topologicalKrullDim ↥X ≤
        topologicalKrullDim ↥Z + topologicalKrullDim ↥(closure (Set.range o)) :=
  AlgebraicGeometry.FibreDimensionC1.main fX fY o ho hy hx
end S_AlgebraicGeometry_exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fX] [IrreducibleSpace ↥X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fY]
    (o : X ⟶ Y) (ho : o ≫ fY = fX) {y : ↥Y} (hy : IsClosed ({y} : Set ↥Y))
    {x : ↥X} (hx : o x = y) :
    ∃ Z : Set ↥X, x ∈ Z ∧ Z ⊆ o ⁻¹' {y} ∧ IsIrreducible Z ∧ IsClosed Z ∧
      topologicalKrullDim ↥X ≤
        topologicalKrullDim ↥Z + topologicalKrullDim ↥(closure (Set.range o)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open NeronModelInfra (SchemeHomOver)

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw PartialAction RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent RelativeGroupLaw.exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem"
p2m_open "GoodReductionJacobian"

namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "pair Defined liftDom liftDom_ι act act_coe UnitActs Assoc Stable dom"
p2m_open "GoodReductionJacobian.PartialAction"

namespace IsotropyB3

section Points

variable {B T'' T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {t'' : T'' ⟶ B} {g : A ⟶ B}

theorem comp_comp (ψ' : T'' ⟶ T') (hψ' : ψ' ≫ t' = t'') (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t g) :
    schemeHomOverComp ψ' hψ' (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp (ψ' ≫ ψ) (by rw [Category.assoc, hψ, hψ']) x :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem comp_congr {ψ₁ ψ₂ : T' ⟶ T} (e : ψ₁ = ψ₂) (h₁ : ψ₁ ≫ t = t') (h₂ : ψ₂ ≫ t = t')
    (x : SchemeHomOver t g) :
    schemeHomOverComp ψ₁ h₁ x = schemeHomOverComp ψ₂ h₂ x := by
  subst e; rfl

end Points

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

section Calculus

variable (a : PartialAction k f p)

theorem pair_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) :
    pair (schemeHomOverComp ψ hψ γ) (schemeHomOverComp ψ hψ x) = ψ ≫ pair γ x := by
  apply pullback.hom_ext <;>
    simp only [pair, schemeHomOverComp_coe, pullback.lift_fst, pullback.lift_snd, Category.assoc]

theorem defined_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    a.Defined (schemeHomOverComp ψ hψ γ) (schemeHomOverComp ψ hψ x) := by
  rintro _ ⟨τ, rfl⟩
  rw [pair_comp, Scheme.Hom.comp_apply]
  exact hd ⟨_, rfl⟩

theorem liftDom_eq {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x)
    (φ : T ⟶ (a.dom : Scheme.{u})) (h : φ ≫ a.dom.ι = pair γ x) : a.liftDom γ x hd = φ := by
  rw [← cancel_mono a.dom.ι, liftDom_ι, h]

theorem liftDom_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x)
    (hd' : a.Defined (schemeHomOverComp ψ hψ γ) (schemeHomOverComp ψ hψ x)) :
    a.liftDom _ _ hd' = ψ ≫ a.liftDom γ x hd :=
  liftDom_eq a _ _ hd' _ (by rw [Category.assoc, liftDom_ι, pair_comp])

theorem act_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x)
    (hd' : a.Defined (schemeHomOverComp ψ hψ γ) (schemeHomOverComp ψ hψ x)) :
    a.act _ _ hd' = schemeHomOverComp ψ hψ (a.act γ x hd) :=
  Subtype.ext (by simp only [act_coe, schemeHomOverComp_coe, liftDom_comp a ψ hψ γ x hd hd',
    Category.assoc])

theorem act_congr {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {γ γ' : SchemeHomOver t f} {x x' : SchemeHomOver t p} (eγ : γ = γ') (ex : x = x')
    (hd : a.Defined γ x) (hd' : a.Defined γ' x') : a.act γ x hd = a.act γ' x' hd' := by
  subst eγ ex; rfl

end Calculus

section Structure

variable (L : RelativeGroupLaw k f)

theorem comp_mul {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x y : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.mul t x y) =
      L.mul t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) :=
  L.mul_natural t t' ψ hψ x y

def const {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of k)} {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    SchemeHomOver t g :=
  schemeHomOverComp t (Category.comp_id t) x

@[scoped simp] theorem const_coe {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of k)} {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    (const t x).1 = t ≫ x.1 := rfl

theorem comp_const {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of k)} {T' T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    schemeHomOverComp ψ hψ (const t x) = const t' x :=
  Subtype.ext (by simp only [schemeHomOverComp_coe, const_coe, ← Category.assoc, hψ])

theorem const_id {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of k)}
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    const (𝟙 _) x = x :=
  Subtype.ext (Category.id_comp _)

theorem exists_kPoint [IsAlgClosed k] {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] {Z : Set X} (hZ : IsLocallyClosed Z) (hne : Z.Nonempty) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX,
      x.1 (IsLocalRing.closedPoint k) ∈ Z := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace tX
  obtain ⟨x, hxZ, hxc⟩ := nonempty_inter_closedPoints hne hZ
  exact ⟨⟨pointOfClosedPoint tX x hxc, pointOfClosedPoint_comp _ _ _⟩,
    by rwa [pointOfClosedPoint_apply]⟩

theorem exists_kPoint_eq [IsAlgClosed k] {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] {s : X} (hs : IsClosed ({s} : Set X)) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX, x.1 (IsLocalRing.closedPoint k) = s :=
  ⟨⟨pointOfClosedPoint tX s hs, pointOfClosedPoint_comp _ _ _⟩, pointOfClosedPoint_apply _ _ _ _⟩

theorem isClosed_kPoint [IsAlgClosed k] {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX) :
    IsClosed ({x.1 (IsLocalRing.closedPoint k)} : Set X) :=
  (pointEquivClosedPoint tX ⟨x.1, x.2⟩).2

theorem range_kPoint {X : Scheme.{u}} (x : Spec (CommRingCat.of k) ⟶ X) :
    Set.range x = {x (IsLocalRing.closedPoint k)} := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    obtain rfl : s = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rfl
  · rintro rfl; exact ⟨_, rfl⟩

def kLift {X : Scheme.{u}} (U : X.Opens) (x : Spec (CommRingCat.of k) ⟶ X)
    (hx : x (IsLocalRing.closedPoint k) ∈ U) : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}) :=
  IsOpenImmersion.lift U.ι x (by
    rw [Scheme.Opens.range_ι, range_kPoint, Set.singleton_subset_iff]; exact hx)

@[reassoc (attr := simp)]
theorem kLift_ι {X : Scheme.{u}} (U : X.Opens) (x : Spec (CommRingCat.of k) ⟶ X)
    (hx : x (IsLocalRing.closedPoint k) ∈ U) : kLift U x hx ≫ U.ι = x :=
  IsOpenImmersion.lift_fac _ _ _

include L in
theorem geometricallyIrreducible [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G] :
    GeometricallyIrreducible f := by
  obtain ⟨G₀, i, L₀, hoi, -, -, hgi, -, hrange, -⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  haveI : IsIso i :=
    (isIso_iff_isOpenImmersion_and_epi_base i).mpr ⟨hoi, (TopCat.epi_iff_surjective _).mpr hsurj⟩
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible i f).mp hgi

def ltrans (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ⟶ G :=
  (L.mul f (const f g) ⟨𝟙 G, Category.id_comp f⟩).1

theorem point_comp_leftTranslation (g x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    x.1 ≫ ltrans L g = (L.mul (𝟙 _) g x).1 := by
  have h : schemeHomOverComp x.1 x.2 (L.mul f (const f g) ⟨𝟙 G, Category.id_comp f⟩) =
      L.mul (𝟙 _) g x := by
    rw [comp_mul, comp_const, const_id]
    congr 1
  exact congrArg Subtype.val h

def rtrans (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ⟶ G :=
  (L.mul f ⟨𝟙 G, Category.id_comp f⟩ (const f g)).1

theorem rationalPoint_comp_rightTranslation (g x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    x.1 ≫ rtrans L g = (L.mul (𝟙 _) x g).1 := by
  have h : schemeHomOverComp x.1 x.2 (L.mul f ⟨𝟙 G, Category.id_comp f⟩ (const f g)) =
      L.mul (𝟙 _) x g := by
    rw [comp_mul, comp_const, const_id]
    congr 1
  exact congrArg Subtype.val h

end Structure

section Isotropy

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)
  (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)

def idG (f : G ⟶ Spec (CommRingCat.of k)) : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp f⟩

def sP : G ⟶ pullback f p := pair (idG f) (const f P₀)

theorem pair_rationalPoint_eq_comp_slice (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    pair γ P₀ = γ.1 ≫ sP P₀ := by
  rw [sP, ← pair_comp γ.1 γ.2, comp_const, const_id]
  congr 1

def Ω : G.Opens := sP P₀ ⁻¹ᵁ a.dom

theorem defined_iff_mem (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    a.Defined γ P₀ ↔ γ.1 (IsLocalRing.closedPoint k) ∈ Ω a P₀ := by
  rw [Defined, pair_rationalPoint_eq_comp_slice, range_kPoint, Set.singleton_subset_iff, Scheme.Hom.comp_apply]
  rfl

def γΩ : SchemeHomOver ((Ω a P₀).ι ≫ f) f := ⟨(Ω a P₀).ι, rfl⟩

def PΩ : SchemeHomOver ((Ω a P₀).ι ≫ f) p := const _ P₀

theorem pair_Ω : pair (γΩ a P₀) (PΩ a P₀) = (Ω a P₀).ι ≫ sP P₀ := by
  rw [sP, PΩ, ← pair_comp (Ω a P₀).ι rfl, comp_const]
  rfl

theorem defined_Ω : a.Defined (γΩ a P₀) (PΩ a P₀) := by
  rintro _ ⟨ω, rfl⟩
  rw [pair_Ω, Scheme.Hom.comp_apply]
  exact ω.2

def orb : ((Ω a P₀ : G.Opens) : Scheme.{u}) ⟶ P := (a.act (γΩ a P₀) (PΩ a P₀) (defined_Ω a P₀)).1

theorem orb_p : orb a P₀ ≫ p = (Ω a P₀).ι ≫ f := (a.act (γΩ a P₀) (PΩ a P₀) (defined_Ω a P₀)).2

def kΩ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ : a.Defined γ P₀) :
    Spec (CommRingCat.of k) ⟶ (Ω a P₀ : G.Opens) :=
  kLift (Ω a P₀) γ.1 ((defined_iff_mem a P₀ γ).mp hγ)

@[reassoc (attr := simp)]
theorem kΩ_ι (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ : a.Defined γ P₀) :
    kΩ a P₀ γ hγ ≫ (Ω a P₀).ι = γ.1 :=
  kLift_ι _ _ _

theorem kΩ_t (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ : a.Defined γ P₀) :
    kΩ a P₀ γ hγ ≫ (Ω a P₀).ι ≫ f = 𝟙 _ := by
  rw [kΩ_ι_assoc]; exact γ.2

theorem act_rationalPoint_eq_comp_universalAct (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ : a.Defined γ P₀) :
    a.act γ P₀ hγ = schemeHomOverComp (kΩ a P₀ γ hγ) (kΩ_t a P₀ γ hγ)
      (a.act (γΩ a P₀) (PΩ a P₀) (defined_Ω a P₀)) := by
  rw [← act_comp a _ _ _ _ _ (defined_comp a _ _ _ _ (defined_Ω a P₀))]
  refine act_congr a (Subtype.ext ?_) ?_ _ _
  · exact (kΩ_ι a P₀ γ hγ).symm
  · rw [PΩ, comp_const, const_id]

theorem act_rationalPoint_coe_eq_comp_orbitMap (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ : a.Defined γ P₀) :
    (a.act γ P₀ hγ).1 = kΩ a P₀ γ hγ ≫ orb a P₀ :=
  congrArg Subtype.val (act_rationalPoint_eq_comp_universalAct a P₀ γ hγ)

def StabilizerSet : Set ↥((Ω a P₀ : G.Opens) : Scheme.{u}) := orb a P₀ ⁻¹' {P₀.1 (IsLocalRing.closedPoint k)}

theorem isClosed_stabilizerSet [IsAlgClosed k] [LocallyOfFiniteType p] : IsClosed (StabilizerSet a P₀) :=
  (isClosed_kPoint p P₀).preimage (orb a P₀).continuous

theorem mem_stabilizerSet_iff [IsAlgClosed k] [LocallyOfFiniteType p]
    (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ : a.Defined γ P₀) :
    kΩ a P₀ γ hγ (IsLocalRing.closedPoint k) ∈ StabilizerSet a P₀ ↔ a.act γ P₀ hγ = P₀ := by
  constructor
  · intro h
    apply Subtype.ext
    refine ext_of_apply_closedPoint_eq p (a.act γ P₀ hγ).2 P₀.2 ?_
    rw [act_rationalPoint_coe_eq_comp_orbitMap, Scheme.Hom.comp_apply]
    exact h
  · intro h
    show orb a P₀ (kΩ a P₀ γ hγ _) = _
    rw [← Scheme.Hom.comp_apply, ← act_rationalPoint_coe_eq_comp_orbitMap, h]

def StabilizerImage : Set ↥G := (Ω a P₀).ι '' StabilizerSet a P₀

theorem mem_stabilizerImage_iff [IsAlgClosed k] [LocallyOfFiniteType p]
    (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    γ.1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀ ↔ ∃ hγ : a.Defined γ P₀, a.act γ P₀ hγ = P₀ := by
  constructor
  · rintro ⟨ω, hω, hωγ⟩
    have hγ : a.Defined γ P₀ := by
      rw [defined_iff_mem, ← hωγ]; exact ω.2
    refine ⟨hγ, (mem_stabilizerSet_iff a P₀ γ hγ).mp ?_⟩
    have : kΩ a P₀ γ hγ (IsLocalRing.closedPoint k) = ω := by
      apply (Ω a P₀).ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, kΩ_ι, hωγ]
    rw [this]; exact hω
  · rintro ⟨hγ, h⟩
    exact ⟨_, (mem_stabilizerSet_iff a P₀ γ hγ).mpr h, by rw [← Scheme.Hom.comp_apply, kΩ_ι]⟩

theorem one_mem_stabilizerImage [IsAlgClosed k] [LocallyOfFiniteType p] (hu : a.UnitActs L)
    (he : a.Defined (L.one (𝟙 _)) P₀) : (L.one (𝟙 _)).1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀ :=
  (mem_stabilizerImage_iff a P₀ _).mpr ⟨he, hu _ _ he⟩

theorem mul_mem_stabilizerImage [IsAlgClosed k] [LocallyOfFiniteType p] (ha : a.Assoc L)
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hx : x.1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀)
    (hy : y.1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀) :
    (L.mul (𝟙 _) x y).1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀ := by
  obtain ⟨hdx, ex⟩ := (mem_stabilizerImage_iff a P₀ x).mp hx
  obtain ⟨hdy, ey⟩ := (mem_stabilizerImage_iff a P₀ y).mp hy
  have hdx' : a.Defined x (a.act y P₀ hdy) := by rw [ey]; exact hdx
  obtain ⟨hd₃, e₃⟩ := ha _ x y P₀ hdy hdx'
  refine (mem_stabilizerImage_iff a P₀ _).mpr ⟨hd₃, ?_⟩
  rw [← e₃, act_congr a rfl ey hdx' hdx, ex]

theorem isLocallyClosed_stabilizerImage [IsAlgClosed k] [LocallyOfFiniteType p] :
    IsLocallyClosed (StabilizerImage a P₀) :=
  (isClosed_stabilizerSet a P₀).isLocallyClosed.image (Ω a P₀).ι.isOpenEmbedding.isInducing
    (by rw [Scheme.Opens.range_ι]; exact (Ω a P₀).2.isLocallyClosed)

def Zset : Set ↥G := closure (StabilizerImage a P₀)

theorem stabilizerClosure_eq_closure_closedPoints [IsAlgClosed k] [LocallyOfFiniteType p] [LocallyOfFiniteType f] :
    Zset a P₀ = closure (StabilizerImage a P₀ ∩ closedPoints G) := by
  haveI : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  exact (JacobsonSpace.closure_inter_closedPoints_eq_closure (isLocallyClosed_stabilizerImage a P₀)).symm

theorem leftTranslation_image_stabilizerClosure [IsAlgClosed k] [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (ha : a.Assoc L) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hx : x.1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀) :
    ltrans L x '' Zset a P₀ ⊆ Zset a P₀ := by
  rw [stabilizerClosure_eq_closure_closedPoints]
  refine (image_closure_subset_closure_image (ltrans L x).continuous).trans (closure_mono ?_)
  rintro _ ⟨s, ⟨hs, hsc⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exists_kPoint_eq f hsc
  refine ⟨?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, point_comp_leftTranslation]
    exact mul_mem_stabilizerImage L a P₀ ha x y hx hs
  · rw [← Scheme.Hom.comp_apply, point_comp_leftTranslation]
    exact isClosed_kPoint f _

theorem rightTranslation_image_stabilizerClosure [IsAlgClosed k] [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (ha : a.Assoc L) (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hy : y.1 (IsLocalRing.closedPoint k) ∈ StabilizerImage a P₀) :
    rtrans L y '' Zset a P₀ ⊆ Zset a P₀ := by
  rw [stabilizerClosure_eq_closure_closedPoints]
  refine (image_closure_subset_closure_image (rtrans L y).continuous).trans (closure_mono ?_)
  rintro _ ⟨s, ⟨hs, hsc⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_kPoint_eq f hsc
  refine ⟨?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, rationalPoint_comp_rightTranslation]
    exact mul_mem_stabilizerImage L a P₀ ha x y hs hy
  · rw [← Scheme.Hom.comp_apply, rationalPoint_comp_rightTranslation]
    exact isClosed_kPoint f _

theorem mul_mem_stabilizerClosure [IsAlgClosed k] [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (ha : a.Assoc L) (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hx : x.1 (IsLocalRing.closedPoint k) ∈ Zset a P₀)
    (hy : y.1 (IsLocalRing.closedPoint k) ∈ Zset a P₀) :
    (L.mul (𝟙 _) x y).1 (IsLocalRing.closedPoint k) ∈ Zset a P₀ := by

  have hsub : closure (StabilizerImage a P₀ ∩ closedPoints G) ⊆ ltrans L x ⁻¹' Zset a P₀ := by
    refine closure_minimal ?_ (isClosed_closure.preimage (ltrans L x).continuous)
    rintro s ⟨hs, hsc⟩
    obtain ⟨y', rfl⟩ := exists_kPoint_eq f hsc
    show ltrans L x _ ∈ Zset a P₀
    rw [← Scheme.Hom.comp_apply, point_comp_leftTranslation, ← rationalPoint_comp_rightTranslation, Scheme.Hom.comp_apply]
    exact rightTranslation_image_stabilizerClosure L a P₀ ha y' hs ⟨_, hx, rfl⟩
  have := hsub (by rw [← stabilizerClosure_eq_closure_closedPoints]; exact hy)
  rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, point_comp_leftTranslation] at this

theorem not_mem_stabilizerClosure_of_act_ne [IsAlgClosed k] [LocallyOfFiniteType p]
    (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀)
    (hne : a.act γ₀ P₀ hγ₀ ≠ P₀) : γ₀.1 (IsLocalRing.closedPoint k) ∉ Zset a P₀ := by
  intro h
  apply hne
  rw [← mem_stabilizerSet_iff, ← (isClosed_stabilizerSet a P₀).closure_eq,
    (Ω a P₀).ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Scheme.Hom.comp_apply, kΩ_ι]
  exact h

end Isotropy

section Assembly

theorem one_le_of_bounds {g : ℕ} {dZ dcl dW : WithBot ℕ∞} (h0 : 0 ≤ dZ)
    (hWg : dW + 1 ≤ (g : WithBot ℕ∞)) (hcl : dcl ≤ dW) (hdim : (g : WithBot ℕ∞) ≤ dZ + dcl) :
    1 ≤ dZ := by
  induction dZ using WithBot.recBotCoe with
  | bot => exact absurd (le_bot_iff.mp h0) WithBot.coe_ne_bot
  | coe n =>
    induction dcl using WithBot.recBotCoe with
    | bot => rw [WithBot.add_bot] at hdim; exact absurd (le_bot_iff.mp hdim) WithBot.coe_ne_bot
    | coe c =>
      induction dW using WithBot.recBotCoe with
      | bot => exact absurd (le_bot_iff.mp hcl) WithBot.coe_ne_bot
      | coe d =>
        have hWg' : d + 1 ≤ (g : ℕ∞) := by exact_mod_cast hWg
        have hcl' : c ≤ d := by exact_mod_cast hcl
        have hdim' : (g : ℕ∞) ≤ n + c := by exact_mod_cast hdim
        suffices h : (1 : ℕ∞) ≤ n by exact_mod_cast h
        induction n using ENat.recTopCoe with
        | top => exact le_top
        | coe n =>
          induction d using ENat.recTopCoe with
          | top =>
            rw [top_add] at hWg'
            exact absurd hWg' (by simp)
          | coe d =>
            induction c using ENat.recTopCoe with
            | top => exact absurd hcl' (by simp)
            | coe c =>
              have h1 : d + 1 ≤ g := by exact_mod_cast hWg'
              have h2 : c ≤ d := by exact_mod_cast hcl'
              have h3 : g ≤ n + c := by exact_mod_cast hdim'
              have : 1 ≤ n := by omega
              exact_mod_cast this

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)
  (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)

theorem range_orb_subset (W : Set ↥P) (hst : a.Stable W)
    (hP₀ : P₀.1 (IsLocalRing.closedPoint k) ∈ W) : Set.range (orb a P₀) ⊆ W := by
  rintro _ ⟨ω, rfl⟩
  have h1 : a.liftDom (γΩ a P₀) (PΩ a P₀) (defined_Ω a P₀) ≫ a.dom.ι ≫ pullback.snd f p =
      ((Ω a P₀).ι ≫ f) ≫ P₀.1 := by
    rw [← Category.assoc, liftDom_ι, pair, pullback.lift_snd]; rfl
  have h2 : pullback.snd f p (a.dom.ι (a.liftDom (γΩ a P₀) (PΩ a P₀) (defined_Ω a P₀) ω)) ∈ W := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
    convert hP₀ using 2
    exact Subsingleton.elim _ _
  have := hst _ h2
  rwa [← Scheme.Hom.comp_apply] at this

theorem apply_one_eq {H : Scheme.{u}} (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f))
    (hhom : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    i ((LH.one (𝟙 _)).1 (IsLocalRing.closedPoint k)) = (L.one (𝟙 _)).1 (IsLocalRing.closedPoint k) := by
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  set j := NeronModelInfra.schemeHomOverComp (LH.one (𝟙 _)) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)
  have h := hhom (𝟙 _) (LH.one (𝟙 _)) (LH.one (𝟙 _))
  rw [LH.one_mul] at h
  have hj : j = L.one (𝟙 _) := by
    have h' : j * 1 = j * j := (mul_one j).trans h
    exact (mul_left_cancel h').symm
  have := congrArg (fun z : SchemeHomOver (𝟙 _) f => z.1 (IsLocalRing.closedPoint k)) hj
  simpa [j, NeronModelInfra.schemeHomOverComp_coe, Scheme.Hom.comp_apply] using this

theorem main (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (W : Set ↥P) (hW : IsClosed W) (hWg : topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞))
    (hst : a.Stable W) (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hP₀ : P₀.1 (IsLocalRing.closedPoint k) ∈ W) (he : a.Defined (L.one (𝟙 _)) P₀)
    (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀)
    (hne : a.act γ₀ P₀ hγ₀ ≠ P₀) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      Set.range i ≠ Set.univ ∧
      1 ≤ topologicalKrullDim
        ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k))) := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f

  obtain ⟨H, i, LH, hci, -, hrange, hhom⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem k f L
      (Zset a P₀) isClosed_closure (subset_closure (one_mem_stabilizerImage L a P₀ hu he))
      (fun x y hx hy => mul_mem_stabilizerClosure L a P₀ ha x y hx hy)
  refine ⟨H, i, LH, hci, hhom, ?_, ?_⟩
  ·
    intro huniv
    have hmem : γ₀.1 (IsLocalRing.closedPoint k) ∈ Set.range i := huniv ▸ Set.mem_univ _
    rw [hrange] at hmem
    exact not_mem_stabilizerClosure_of_act_ne a P₀ γ₀ hγ₀ hne hmem
  ·
    haveI : GeometricallyIrreducible f := geometricallyIrreducible L
    haveI : IrreducibleSpace G := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
    have heΩ : (L.one (𝟙 _)).1 (IsLocalRing.closedPoint k) ∈ Ω a P₀ := (defined_iff_mem a P₀ _).mp he
    haveI : Nonempty ((Ω a P₀ : G.Opens) : Scheme.{u}) := ⟨⟨_, heΩ⟩⟩
    haveI : IrreducibleSpace ((Ω a P₀ : G.Opens) : Scheme.{u}) :=
      (Ω a P₀).ι.isOpenEmbedding.irreducibleSpace

    have horb : orb a P₀ (kΩ a P₀ (L.one _) he (IsLocalRing.closedPoint k)) =
        P₀.1 (IsLocalRing.closedPoint k) := (mem_stabilizerSet_iff a P₀ _ he).mpr (hu _ _ he)
    obtain ⟨Z₁, heZ₁, hZ₁sub, hZ₁irr, -, hdim⟩ :=
      AlgebraicGeometry.exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
        ((Ω a P₀).ι ≫ f) p (orb a P₀) (orb_p a P₀) (isClosed_kPoint p P₀) horb

    haveI : SmoothOfRelativeDimension g ((Ω a P₀).ι ≫ f) := by
      have : SmoothOfRelativeDimension (0 + g) ((Ω a P₀).ι ≫ f) := inferInstance
      rwa [zero_add] at this
    have hΩ : topologicalKrullDim ↥((Ω a P₀ : G.Opens) : Scheme.{u}) = g :=
      le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le ((Ω a P₀).ι ≫ f) g)
        (SmoothOfRelativeDimension.le_topologicalKrullDim ((Ω a P₀).ι ≫ f) g)

    have hcl : topologicalKrullDim ↥(closure (Set.range (orb a P₀))) ≤ topologicalKrullDim ↥W :=
      Topology.IsInducing.topologicalKrullDim_le
        (IsEmbedding.inclusion (closure_minimal (range_orb_subset a P₀ W hst hP₀) hW)).isInducing
    have h0 : 0 ≤ topologicalKrullDim ↥Z₁ := by
      haveI : IrreducibleSpace ↥Z₁ := Subtype.irreducibleSpace hZ₁irr
      haveI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥Z₁) :=
        ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
      exact Order.krullDim_nonneg
    have h1 : 1 ≤ topologicalKrullDim ↥Z₁ := one_le_of_bounds h0 hWg hcl (hΩ ▸ hdim)

    let T₁ : Set ↥G := (Ω a P₀).ι '' Z₁
    have hT₁ : T₁ ⊆ Set.range i := by
      rw [hrange]
      rintro _ ⟨z, hz, rfl⟩
      exact subset_closure ⟨z, hZ₁sub hz, rfl⟩
    have hT₁irr : IsIrreducible T₁ := hZ₁irr.image _ (Ω a P₀).ι.continuous.continuousOn
    let φ₁ : ↥Z₁ → ↥T₁ := Set.codRestrict ((Ω a P₀).ι ∘ Subtype.val) T₁ (fun z => ⟨z.1, z.2, rfl⟩)
    have hφ₁ : IsInducing φ₁ :=
      ((Ω a P₀).ι.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict _
    have hi := i.isClosedEmbedding
    let φ₂ : ↥T₁ → ↥H := fun t => hi.isEmbedding.toHomeomorph.symm ⟨t.1, hT₁ t.2⟩
    have hφ₂ : IsInducing φ₂ :=
      hi.isEmbedding.toHomeomorph.symm.isInducing.comp (IsEmbedding.inclusion hT₁).isInducing
    have hu₁ : φ₂ ⟨(L.one (𝟙 _)).1 (IsLocalRing.closedPoint k),
        ⟨_, heZ₁, by rw [← Scheme.Hom.comp_apply, kΩ_ι]⟩⟩ =
        (LH.one (𝟙 _)).1 (IsLocalRing.closedPoint k) := by
      show hi.isEmbedding.toHomeomorph.symm _ = _
      convert hi.isEmbedding.toHomeomorph_symm_apply ((LH.one (𝟙 _)).1 (IsLocalRing.closedPoint k))
      exact (apply_one_eq L i LH hhom).symm
    haveI : ConnectedSpace ↥T₁ := isConnected_iff_connectedSpace.mp hT₁irr.isConnected
    have hsub : Set.range φ₂ ⊆
        connectedComponent ((LH.one (𝟙 _)).1 (IsLocalRing.closedPoint k)) :=
      (isPreconnected_range hφ₂.continuous).subset_connectedComponent (hu₁ ▸ ⟨_, rfl⟩)
    have hψ : IsInducing (Set.codRestrict φ₂ _ (fun t => hsub ⟨t, rfl⟩)) := hφ₂.codRestrict _
    exact h1.trans ((Topology.IsInducing.topologicalKrullDim_le hφ₁).trans
      (Topology.IsInducing.topologicalKrullDim_le hψ))

end Assembly

end IsotropyB3
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction.IsotropyB3"

end PartialAction
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction.IsotropyB3 FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction"

end GoodReductionJacobian
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction.IsotropyB3 FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction.IsotropyB3 FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.GoodReductionJacobian"

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (W : Set ↥P) (hW : IsClosed W) (hWg : topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞))
    (hst : a.Stable W)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hP₀ : P₀.1 (IsLocalRing.closedPoint k) ∈ W)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀)
    (hne : a.act γ₀ P₀ hγ₀ ≠ P₀) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      Set.range i ≠ Set.univ ∧
      1 ≤ topologicalKrullDim
        ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k))) :=
  GoodReductionJacobian.PartialAction.IsotropyB3.main k f L g p a hu ha W hW hWg hst P₀ hP₀ he γ₀ hγ₀ hne
end S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.exists_isClosedImmersion_range_ne_univ_of_act_ne
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (W : Set ↥P) (hW : IsClosed W) (hWg : topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞))
    (hst : a.Stable W)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hP₀ : P₀.1 (IsLocalRing.closedPoint k) ∈ W)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀)
    (hne : a.act γ₀ P₀ hγ₀ ≠ P₀) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      Set.range i ≠ Set.univ ∧
      1 ≤ topologicalKrullDim
        ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_exists_isClosedImmersion_range_ne_univ_of_act_ne.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {H : Scheme.{u}} (i : H ⟶ G) [IsClosedImmersion i] (LH : RelativeGroupLaw k (i ≫ f))
    (hi : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))))
    (hne : Set.range i ≠ Set.univ)
    (hdim : 1 ≤ topologicalKrullDim
      ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)))) :
    ∃ (H' : Scheme.{u}) (i' : H' ⟶ G) (LH' : RelativeGroupLaw k (i' ≫ f)) (h : ℕ),
      IsClosedImmersion i' ∧ ConnectedSpace H' ∧ SmoothOfRelativeDimension h (i' ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i' ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH'.mul t x y) (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by
  classical
  haveI : PerfectField k := inferInstance
  have hsmf : Smooth f := SmoothOfRelativeDimension.smooth g f
  haveI : LocallyOfFiniteType (i ≫ f) := inferInstance
  haveI : QuasiCompact (i ≫ f) := inferInstance
  obtain ⟨G₀, i₀, L₀, n, hci, hirr, hsm, -, -, hrange, hdimG₀, hhom, -, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
      k LH

  have hdim₀ : topologicalKrullDim ↥(Set.range i₀) = topologicalKrullDim G₀ :=
    (IsHomeomorph.topologicalKrullDim_eq _ (i₀.isClosedEmbedding.isEmbedding.toHomeomorph).isHomeomorph).symm
  have hdim₁ : topologicalKrullDim ↥(Set.range (i₀ ≫ i)) = topologicalKrullDim G₀ :=
    (IsHomeomorph.topologicalKrullDim_eq _ ((i₀ ≫ i).isClosedEmbedding.isEmbedding.toHomeomorph).isHomeomorph).symm
  refine ⟨G₀, i₀ ≫ i, L₀, n, inferInstance, inferInstance, hsm, ?_, ?_, ?_⟩
  ·
    intro T t x y
    have e : ∀ z : SchemeHomOver t (i₀ ≫ i ≫ f),
        NeronModelInfra.schemeHomOverComp z (⟨i₀ ≫ i, rfl⟩ : SchemeHomOver (i₀ ≫ i ≫ f) f) =
          NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ i ≫ f) (i ≫ f)))
            (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) :=
      fun z => Subtype.ext (Category.assoc _ _ _).symm
    change NeronModelInfra.schemeHomOverComp (L₀.mul t x y) (⟨i₀ ≫ i, rfl⟩ : SchemeHomOver (i₀ ≫ i ≫ f) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i₀ ≫ i, rfl⟩ : SchemeHomOver (i₀ ≫ i ≫ f) f))
        (NeronModelInfra.schemeHomOverComp y (⟨i₀ ≫ i, rfl⟩ : SchemeHomOver (i₀ ≫ i ≫ f) f))
    rw [e, e, e, hhom, hi]
  ·
    rw [← hrange, hdim₀, hdimG₀] at hdim
    exact_mod_cast hdim
  ·
    haveI : Nonempty G := ⟨(L.one (𝟙 _)).1 (IsLocalRing.closedPoint k)⟩
    haveI : IsIntegral G := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
    have hY : IsClosed (Set.range (i₀ ≫ i)) := (i₀ ≫ i).isClosedEmbedding.isClosed_range
    have hYne : Set.range (i₀ ≫ i) ≠ Set.univ := by
      intro h
      apply hne
      apply Set.eq_univ_of_univ_subset
      rw [← h]
      rintro _ ⟨z, rfl⟩
      exact ⟨i₀ z, (Scheme.Hom.comp_apply _ _ _).symm⟩
    have h1 := IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
      (IrreducibleSpace.isIrreducible_univ G) hY (Set.subset_univ _) hYne
    have h2 : topologicalKrullDim ↥(Set.univ : Set G) ≤ g :=
      (topologicalKrullDim_subspace_le G _).trans
        (AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le f g)
    rw [hdim₁, hdimG₀] at h1
    have h3 : ((n : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((g : ℕ∞) : WithBot ℕ∞) := h1.trans h2
    have h4 : (n : ℕ∞) + 1 ≤ (g : ℕ∞) := by
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at h3
      exact h3
    have h5 : n + 1 ≤ g := by exact_mod_cast h4
    omega
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {H : Scheme.{u}} (i : H ⟶ G) [IsClosedImmersion i] (LH : RelativeGroupLaw k (i ≫ f))
    (hi : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))))
    (hne : Set.range i ≠ Set.univ)
    (hdim : 1 ≤ topologicalKrullDim
      ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)))) :
    ∃ (H' : Scheme.{u}) (i' : H' ⟶ G) (LH' : RelativeGroupLaw k (i' ≫ f)) (h : ℕ),
      IsClosedImmersion i' ∧ ConnectedSpace H' ∧ SmoothOfRelativeDimension h (i' ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i' ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH'.mul t x y) (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ¬ IsProper f) :
    IsAffine G ∨
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i ∧ ConnectedSpace H ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f
  obtain ⟨V, hVne, P, p, hPs, hPl, hPi, ι, hιo, hι, a, hc, hu, ha, W, hW, hst, hWg, P₀, hP₀, he⟩ :=
    GoodReductionJacobian.PartialAction.exists_compatible_stable_defined_one_of_not_isProper k f L g hG
  haveI := hVne; haveI := hPs; haveI := hPl; haveI := hPi; haveI := hιo
  by_cases hmov : ∃ (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀), a.act γ₀ P₀ hγ₀ ≠ P₀
  · obtain ⟨γ₀, hγ₀, hne⟩ := hmov
    obtain ⟨H, i, LH, hi, hhom, hrange, hdim⟩ :=
      GoodReductionJacobian.PartialAction.exists_isClosedImmersion_range_ne_univ_of_act_ne k f L g p a hu ha W hW hWg hst
        P₀ hP₀ he γ₀ hγ₀ hne
    haveI := hi
    exact Or.inr (GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ
      k f L g i LH hhom hrange hdim)
  · push_neg at hmov
    refine Or.inl (GoodReductionJacobian.PartialAction.isAffine_of_forall_exists_defined_act_eq k f L p V ι hι a hc
      hu ha P₀ (fun t γ => ?_))
    exact GoodReductionJacobian.PartialAction.exists_defined_act_eq_of_forall_act_eq k f L p a ha P₀ he
      (fun γ hd => hmov γ hd) t γ
end S_GoodReductionJacobian_RelativeGroupLaw_isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] GoodReductionJacobian.PartialAction.liftDom_ι GoodReductionJacobian.PartialAction.modelPoint_coe GoodReductionJacobian.PartialAction.act_coe GoodReductionJacobian.PartialAction.mk.injEq GoodReductionJacobian.PartialAction.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ¬ IsProper f) :
    IsAffine G ∨
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i ∧ ConnectedSpace H ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_or_exists_isClosedImmersion_lt_of_not_isProper.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isProper_of_forall_isAffine_isClosedImmersion_eq_zero
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase
attribute [-instance] AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap
attribute [-instance] AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg
attribute [-instance] ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-simp] GoodReductionJacobian.PartialAction.liftDom_ι GoodReductionJacobian.PartialAction.modelPoint_coe GoodReductionJacobian.PartialAction.act_coe GoodReductionJacobian.PartialAction.mk.injEq GoodReductionJacobian.PartialAction.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq GoodReductionJacobian.RelativeGroupLaw.actionSndPoint_coe GoodReductionJacobian.RelativeGroupLaw.actionFstPoint_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
attribute [-simp] AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply
attribute [-simp] TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
attribute [-simp] AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc
attribute [-simp] AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isProper_of_forall_isAffine_isClosedImmersion_eq_zero.GoodReductionJacobian"

universe u

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw RelativeGroupLaw.isAffine_or_exists_isClosedImmersion_lt_of_not_isProper RelativeGroupLaw.exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "IsCommutative mul isAffine_or_exists_isClosedImmersion_lt_of_not_isProper exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative"
namespace ChevalleyCore
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

section Laws

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

def IsHom (L : RelativeGroupLaw k f) {N : Scheme.{u}} (i : N ⟶ G)
    (LN : RelativeGroupLaw k (i ≫ f)) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
    NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
        (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))

def NoAffSub (L : RelativeGroupLaw k f) : Prop :=
  ∀ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
    IsClosedImmersion i → IsAffine N → ConnectedSpace N → SmoothOfRelativeDimension h (i ≫ f) →
    IsHom L i LN → h = 0

theorem eq_of_comp_incl_eq {N : Scheme.{u}} (i : N ⟶ G) [Mono i] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} {x y : SchemeHomOver t (i ≫ f)}
    (hxy : NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) : x = y := by
  have hval := congrArg Subtype.val hxy
  simp only [NeronModelInfra.schemeHomOverComp_coe] at hval
  exact Subtype.ext ((cancel_mono i).1 hval)

theorem isCommutative_of_isHom (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {N : Scheme.{u}} (i : N ⟶ G) [Mono i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : IsHom L i LN) : LN.IsCommutative := by
  intro T t x y
  apply eq_of_comp_incl_eq i
  rw [hi t x y, hi t y x, hc t]

def castLaw {X : Scheme.{u}} {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) : RelativeGroupLaw k f₂ := e ▸ L

theorem castLaw_mul_val {X : Scheme.{u}} {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f₂) :
    ((castLaw e L).mul t x y).1 =
      (L.mul t ⟨x.1, by rw [e]; exact x.2⟩ ⟨y.1, by rw [e]; exact y.2⟩).1 := by
  subst e
  rfl

end Laws

section Subgroups

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

theorem isHom_id (L : RelativeGroupLaw k f) :
    IsHom L (𝟙 G) (castLaw (Category.id_comp f).symm L) := by
  intro T t x y
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, castLaw_mul_val, Category.comp_id]
  congr 2

theorem noAffSub_of_isHom (L : RelativeGroupLaw k f) (hG : NoAffSub L)
    {H : Scheme.{u}} (i : H ⟶ G) [IsClosedImmersion i] (LH : RelativeGroupLaw k (i ≫ f))
    (hi : IsHom L i LH) : NoAffSub LH := by
  intro N i' LN h hci hNa hNc hNs hhom
  have e : i' ≫ i ≫ f = (i' ≫ i) ≫ f := (Category.assoc i' i f).symm
  have hs : SmoothOfRelativeDimension h ((i' ≫ i) ≫ f) := by rw [Category.assoc]; exact hNs
  refine hG N (i' ≫ i) (castLaw e LN) h inferInstance hNa hNc hs ?_
  intro T t x y
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, castLaw_mul_val]
  set x' : SchemeHomOver t (i' ≫ i ≫ f) := ⟨x.1, by rw [e]; exact x.2⟩ with hx'
  set y' : SchemeHomOver t (i' ≫ i ≫ f) := ⟨y.1, by rw [e]; exact y.2⟩ with hy'
  have h1 := congrArg Subtype.val (hhom t x' y')
  simp only [NeronModelInfra.schemeHomOverComp_coe] at h1
  have h2 := congrArg Subtype.val
    (hi t (NeronModelInfra.schemeHomOverComp x' (⟨i', rfl⟩ : SchemeHomOver (i' ≫ i ≫ f) (i ≫ f)))
      (NeronModelInfra.schemeHomOverComp y' (⟨i', rfl⟩ : SchemeHomOver (i' ≫ i ≫ f) (i ≫ f))))
  simp only [NeronModelInfra.schemeHomOverComp_coe] at h2
  rw [← Category.assoc, h1, h2]
  congr 2

end Subgroups

section Induction

theorem isProper_of_noAffSub (k : Type u) [Field k] [IsAlgClosed k] :
    ∀ (g : ℕ) {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
      [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
      (L : RelativeGroupLaw k f) (_ : L.IsCommutative) [SmoothOfRelativeDimension g f]
      (_ : NoAffSub L), IsProper f := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro G f _ _ _ L hc _ hG
    by_contra hnp
    rcases GoodReductionJacobian.RelativeGroupLaw.isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
        k f L g hnp with hAff | ⟨H, i, LH, h, hci, hHc, hHs, hhom, h1, hlt⟩
    ·

      have hs : SmoothOfRelativeDimension g (𝟙 G ≫ f) := by rw [Category.id_comp]; infer_instance
      have hg0 : g = 0 := hG G (𝟙 G) (castLaw (Category.id_comp f).symm L) g inferInstance hAff
        inferInstance hs (isHom_id L)
      subst hg0
      have : IsFinite f :=
        AlgebraicGeometry.IsFinite.of_smoothOfRelativeDimension_zero_of_field f
      exact hnp inferInstance
    ·
      have hHcomm : LH.IsCommutative := isCommutative_of_isHom L hc i LH hhom
      have hHno : NoAffSub LH := noAffSub_of_isHom L hG i LH hhom

      have hHproper : IsProper (i ≫ f) := ih h hlt (i ≫ f) LH hHcomm hHno

      obtain ⟨N, i₂, LN, hci₂, hNc, hNs, -, hhom₂, hsurj⟩ :=
        GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative
          k f L hc g i LH h hhom
      have hNcomm : LN.IsCommutative := isCommutative_of_isHom L hc i₂ LN hhom₂
      have hNno : NoAffSub LN := noAffSub_of_isHom L hG i₂ LN hhom₂

      have hNproper : IsProper (i₂ ≫ f) := ih (g - h) (by omega) (i₂ ≫ f) LN hNcomm hNno

      set m := L.mul (pullback.fst (i ≫ f) (i₂ ≫ f) ≫ i ≫ f)
          ⟨pullback.fst (i ≫ f) (i₂ ≫ f) ≫ i, Category.assoc _ _ _⟩
          ⟨pullback.snd (i ≫ f) (i₂ ≫ f) ≫ i₂,
            (Category.assoc _ _ _).trans pullback.condition.symm⟩ with hm
      haveI : Surjective m.1 := hsurj
      have hmf : m.1 ≫ f = pullback.fst (i ≫ f) (i₂ ≫ f) ≫ i ≫ f := m.2
      have huc : UniversallyClosed (m.1 ≫ f) := by rw [hmf]; infer_instance
      have hucf : UniversallyClosed f := UniversallyClosed.of_comp_surjective m.1 f
      have hsm : Smooth f := SmoothOfRelativeDimension.smooth g f
      exact hnp ((isProper_iff f).mpr ⟨inferInstance, hucf, inferInstance⟩)

end Induction

end GoodReductionJacobian.RelativeGroupLaw.ChevalleyCore

open GoodReductionJacobian.RelativeGroupLaw.ChevalleyCore in
theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ∀ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i → IsAffine N → ConnectedSpace N → SmoothOfRelativeDimension h (i ≫ f) →
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) →
      h = 0) :
    IsProper f :=
  isProper_of_noAffSub k g f L hc hG
end S_GoodReductionJacobian_RelativeGroupLaw_isProper_of_forall_isAffine_isClosedImmersion_eq_zero
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase
attribute [-instance] AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap
attribute [-instance] AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg
attribute [-instance] ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-simp] GoodReductionJacobian.PartialAction.liftDom_ι GoodReductionJacobian.PartialAction.modelPoint_coe GoodReductionJacobian.PartialAction.act_coe GoodReductionJacobian.PartialAction.mk.injEq GoodReductionJacobian.PartialAction.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq GoodReductionJacobian.RelativeGroupLaw.actionSndPoint_coe GoodReductionJacobian.RelativeGroupLaw.actionFstPoint_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
attribute [-simp] AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply
attribute [-simp] TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
attribute [-simp] AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc
attribute [-simp] AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isProper_of_forall_isAffine_isClosedImmersion_eq_zero
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ∀ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i → IsAffine N → ConnectedSpace N → SmoothOfRelativeDimension h (i ≫ f) →
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) →
      h = 0) :
    IsProper f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isProper_of_forall_isAffine_isClosedImmersion_eq_zero.solution
end
