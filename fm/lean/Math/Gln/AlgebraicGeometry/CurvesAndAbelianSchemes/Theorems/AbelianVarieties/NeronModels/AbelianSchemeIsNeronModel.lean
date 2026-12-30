import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.DiscreteSpecialFibreGenericStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.DomainValuationRingStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.GenericFibreRestrictionInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianDiagonalDifferenceOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianExtensionOfDiagonalDifference
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.MappingPropertyQuasiCompact
section
namespace FermatProofs.NeronNeighbourhoodExtension

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

private theorem codim1Local_isLocalizationAway
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ K where
  map_units := by
    rintro ⟨y, n, rfl⟩
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero n hϖ.ne_zero))
  surj := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    refine ⟨(a * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩), ?_⟩
    have hu : algebraMap R K u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr u.ne_zero
    have hϖK : algebraMap R K (ϖ ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero n hϖ.ne_zero)
    have huinv : algebraMap R K ↑u⁻¹ = (algebraMap R K u)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    simp only [map_mul, huinv]
    field_simp
  exists_of_eq := by
    intro x y h
    exact ⟨1, by simpa using IsFractionRing.injective R K h⟩

theorem solution
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgen : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) f),
      (genericFibreRestrict R K f (U.ι ≫ t) g).1 =
        pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by
  classical

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : IsLocalization.Away ϖ K := codim1Local_isLocalizationAway R K hϖ
  haveI hoi : IsOpenImmersion (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq]; exact IsOpenImmersion.of_isLocalization ϖ

  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  haveI : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace t
  haveI : IsNoetherian T := {}
  haveI : IsReduced T := by
    haveI : ∀ x : T, _root_.IsReduced (T.presheaf.stalk x) := fun x =>
      haveI := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
        R t x).1
      inferInstance
    exact isReduced_of_isReduced_stalk T

  obtain ⟨hdom, hdvr⟩ :=
    AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R t η hηs hgen
  let ξ : T := (T.fromSpecStalk η).base ⟨⊥, Ideal.isPrime_bot⟩
  have hξη : ξ ⤳ η := by
    have : ξ ∈ Set.range (T.fromSpecStalk η).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  have hξne : ξ ≠ η := by
    intro h
    have h2 : (T.fromSpecStalk η).base (IsLocalRing.closedPoint (T.presheaf.stalk η)) = η :=
      Scheme.fromSpecStalk_closedPoint
    have h3 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (T.presheaf.stalk η)) =
        IsLocalRing.closedPoint (T.presheaf.stalk η) :=
      (T.fromSpecStalk η).isEmbedding.injective (h.trans h2.symm)
    exact IsDiscreteValuationRing.not_a_field (T.presheaf.stalk η)
      (congrArg PrimeSpectrum.asIdeal h3).symm
  have hξt : t.base ξ ≠ IsLocalRing.closedPoint R := fun h => hξne (hgen ξ hξη h)

  have hcomp : ∀ Z ∈ irreducibleComponents T, η ∈ Z → Z = closure {ξ} := by
    intro Z hZ hηZ
    have hZirr : IsIrreducible Z := hZ.1
    have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hz : IsGenericPoint hZirr.genericPoint Z := hZirr.isGenericPoint_genericPoint hZcl
    have hzmem : hZirr.genericPoint ∈ Set.range (T.fromSpecStalk η).base := by
      rw [Scheme.range_fromSpecStalk]; exact hz.specializes hηZ
    obtain ⟨q, hq⟩ := hzmem
    have hξz : ξ ⤳ hZirr.genericPoint := by
      rw [← hq]
      refine Specializes.map ?_ (T.fromSpecStalk η).base.hom.continuous
      exact (PrimeSpectrum.le_iff_specializes _ q).mp (show (⊥ : Ideal (T.presheaf.stalk η)) ≤ q.asIdeal from bot_le)
    have h1 : Z ⊆ closure {ξ} := by
      rw [← hz.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hξz))
        isClosed_closure
    exact h1.antisymm (hZ.2 isIrreducible_singleton.closure h1)

  have hZ₀ : irreducibleComponent η ∈ irreducibleComponents T :=
    irreducibleComponent_mem_irreducibleComponents η
  have hZ₀eq : irreducibleComponent η = closure {ξ} := hcomp _ hZ₀ mem_irreducibleComponent
  let U₀ : T.Opens := T.irreducibleComponentOpen (irreducibleComponent η)
  have hηU₀ : η ∈ U₀ := by
    show η ∈ (⋃₀ (irreducibleComponents T \ {irreducibleComponent η}))ᶜ
    rintro ⟨Z, ⟨hZ, hZne⟩, hηZ⟩
    exact hZne ((hcomp Z hZ hηZ).trans hZ₀eq.symm)
  have hξU₀ : ξ ∈ U₀ := hξη.mem_open U₀.2 hηU₀
  have hU₀Z₀ : (U₀ : Set T) ⊆ irreducibleComponent η := by
    rw [← closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (irreducibleComponent η) hZ₀]
    exact subset_closure
  have hU₀irr : IsIrreducible (U₀ : Set T) :=
    ⟨⟨η, hηU₀⟩, hZ₀.1.2.open_subset U₀.2 hU₀Z₀⟩
  haveI : IrreducibleSpace U₀.toScheme := Subtype.irreducibleSpace hU₀irr
  haveI : IsIntegral U₀.toScheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, inferInstance⟩

  haveI : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have hY : ValuativeCriterion.Existence f := by
    have h : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1

  let Ugen : T.Opens := (pullback.fst t (specGenericFibreInclusion R K)).opensRange
  have hmemUgen : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ Ugen := by
    intro x hx
    change x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst]
    change t.base x ∈ (specGenericFibreInclusion R K).opensRange
    rw [Scheme.Hom.mem_opensRange]
    refine ⟨IsLocalRing.closedPoint K, ?_⟩
    apply PrimeSpectrum.ext
    have h1 : ((specGenericFibreInclusion R K).base (IsLocalRing.closedPoint K)).asIdeal = ⊥ := by
      change Ideal.comap (algebraMap R K) (IsLocalRing.maximalIdeal K) = ⊥
      rw [IsLocalRing.maximalIdeal_eq_bot (R := K), Ideal.comap_bot_of_injective _
        (IsFractionRing.injective R K)]
    have h2 : (t.base x).asIdeal = ⊥ := by
      by_contra hne
      apply hx
      apply PrimeSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hne (t.base x).isPrime)
    rw [h1, h2]
  let D : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ Ugen
  have hξD : (⟨ξ, hξU₀⟩ : U₀.toScheme) ∈ D := by
    show U₀.ι.base ⟨ξ, hξU₀⟩ ∈ Ugen
    exact hmemUgen ξ hξt
  have hDdense : Dense (D : Set U₀.toScheme) := D.2.dense ⟨⟨ξ, hξU₀⟩, hξD⟩
  have hDrange : Set.range (D.ι ≫ U₀.ι).base ⊆
      Set.range (pullback.fst t (specGenericFibreInclusion R K)).base := by
    rintro _ ⟨z, rfl⟩
    rw [← Scheme.Hom.coe_opensRange]
    exact z.2
  let f₀ : U₀.toScheme.PartialMap X :=
    { domain := D
      dense_domain := hDdense
      hom := IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫ U₀.ι) hDrange ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K) }
  have hf₀ : f₀.hom ≫ f = f₀.domain.ι ≫ (U₀.ι ≫ t) := by
    show (IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫ U₀.ι) hDrange ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) ≫ f = D.ι ≫ U₀.ι ≫ t
    simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% uK.2, ← pullback.condition, IsOpenImmersion.lift_fac_assoc,
      Category.assoc]

  let η' : U₀.toScheme := ⟨η, hηU₀⟩
  have hιη : U₀.ι.base η' = η := rfl
  have hsmU : Smooth (U₀.ι ≫ t) := MorphismProperty.comp_mem @Smooth _ _ inferInstance inferInstance
  have hη's : (U₀.ι ≫ t).base η' = IsLocalRing.closedPoint R := by
    show t.base (U₀.ι.base η') = _
    rw [hιη, hηs]
  have hgen' : ∀ y : U₀.toScheme, y ⤳ η' → (U₀.ι ≫ t).base y = IsLocalRing.closedPoint R → y = η' := by
    intro y hy hys
    apply U₀.ι.isOpenEmbedding.injective
    rw [hιη]
    apply hgen
    · rw [← hιη]; exact hy.map U₀.ι.base.hom.continuous
    · exact hys
  obtain ⟨hd', hdvr'⟩ := @AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes
    R _ _ _ _ (U₀.ι ≫ t) hsmU η' hη's hgen'
  have hx : ValuationRing (U₀.toScheme.presheaf.stalk η') := inferInstance
  have hmem : η' ∈ f₀.toRationalMap.domain :=
    AlgebraicGeometry.Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
      (U₀.ι ≫ t) f hY f₀ hf₀ η' hx

  let g₀ : U₀.toScheme.PartialMap X := f₀.toRationalMap.toPartialMap
  have hle : D ≤ g₀.domain := f₀.le_domain_toRationalMap
  have hres : U₀.toScheme.homOfLE hle ≫ g₀.hom = f₀.hom := by
    have h := f₀.toPartialMap_toRationalMap_restrict
    rw [Scheme.PartialMap.restrict_hom] at h
    exact h
  haveI : IsDominant (U₀.toScheme.homOfLE hle) := AlgebraicGeometry.Opens.isDominant_homOfLE hDdense hle
  have hg₀ : g₀.hom ≫ f = g₀.domain.ι ≫ U₀.ι ≫ t := by
    apply ext_of_isDominant (U₀.toScheme.homOfLE hle)
    rw [reassoc_of% hres, hf₀, Scheme.homOfLE_ι_assoc]

  let U : T.Opens := U₀.ι ''ᵁ g₀.domain
  have hηU : η ∈ U := ⟨η', hmem, rfl⟩
  have hgU : ((U₀.ι.isoImage g₀.domain).inv ≫ g₀.hom) ≫ f = U.ι ≫ t := by
    rw [Category.assoc, hg₀, Scheme.Hom.isoImage_inv_ι_assoc]
  refine ⟨U, hηU, ⟨(U₀.ι.isoImage g₀.domain).inv ≫ g₀.hom, hgU⟩, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]

    have hθrange : Set.range (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ U.ι).base ⊆
        Set.range (D.ι ≫ U₀.ι).base := by
      rintro _ ⟨z, rfl⟩
      have hz : (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).base z ∈
          (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).opensRange := ⟨z, rfl⟩
      rw [Scheme.Hom.opensRange_pullbackFst] at hz
      obtain ⟨x, hx, hxe⟩ := ((pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).base z).2
      have hxD : x ∈ D := by
        change U₀.ι.base x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
        rw [Scheme.Hom.opensRange_pullbackFst]
        exact (congrArg (fun y : T => y ∈ t ⁻¹ᵁ (specGenericFibreInclusion R K).opensRange) hxe).mpr hz
      exact ⟨⟨x, hxD⟩, hxe⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : pullback (U.ι ≫ t) (specGenericFibreInclusion R K) ⟶ D.toScheme,
        θ ≫ D.ι ≫ U₀.ι = pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ U.ι :=
      ⟨IsOpenImmersion.lift (D.ι ≫ U₀.ι) _ hθrange, IsOpenImmersion.lift_fac _ _ _⟩
    have hA : pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ (U₀.ι.isoImage g₀.domain).inv =
        θ ≫ U₀.toScheme.homOfLE hle := by
      rw [← cancel_mono (g₀.domain.ι ≫ U₀.ι), Category.assoc, Scheme.Hom.isoImage_inv_ι,
        Category.assoc, Scheme.homOfLE_ι_assoc, hθ]
    rw [reassoc_of% hA, hres]
    show θ ≫ (IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫ U₀.ι) hDrange ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) =
      pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)
    rw [← Category.assoc θ]
    congr 1
    rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K)), Category.assoc,
      IsOpenImmersion.lift_fac, hθ]
    simp only [pullback.map, pullback.lift_fst]
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
    rw [uK.2, pullback.lift_snd, Category.comp_id]
end NeronNeighbourhoodExtension
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem NeronModelInfra.exists_nhds_extension_of_isProper_of_smooth
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgen : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) f),
      (genericFibreRestrict R K f (U.ι ≫ t) g).1 =
        pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by p2m_exact_reverting @_root_.FermatProofs.NeronNeighbourhoodExtension.solution
end
section
namespace FermatProofs.NeronOpenExtension

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem isLocalizationAway_of_isFractionRing_of_irreducible
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ K where
  map_units := by
    rintro ⟨y, n, rfl⟩
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero n hϖ.ne_zero))
  surj := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    refine ⟨(a * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩), ?_⟩
    have hu : algebraMap R K u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr u.ne_zero
    have hϖK : algebraMap R K (ϖ ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero n hϖ.ne_zero)
    have huinv : algebraMap R K ↑u⁻¹ = (algebraMap R K u)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    simp only [map_mul, huinv]
    field_simp
  exists_of_eq := by
    intro x y h
    exact ⟨1, by simpa using IsFractionRing.injective R K h⟩

theorem solution
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z, x.1 ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).1 =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by
  classical

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : IsLocalization.Away ϖ K := isLocalizationAway_of_isFractionRing_of_irreducible R K hϖ
  haveI hoi : IsOpenImmersion (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq]; exact IsOpenImmersion.of_isLocalization ϖ

  let Ts := {x : T // t.base x = IsLocalRing.closedPoint R}
  have hS : IsClosed {y : T | t.base y = IsLocalRing.closedPoint R} :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (IsLocalRing.maximalIdeal.isMaximal R)).preimage t.base.hom.continuous
  haveI : QuasiSober Ts := hS.isClosedEmbedding_subtypeVal.quasiSober

  let ι := Option (irreducibleComponents Ts)

  have hZirr : ∀ Z : irreducibleComponents Ts, IsIrreducible (Z.1 : Set Ts) := fun Z => Z.2.1
  have hZcl : ∀ Z : irreducibleComponents Ts, IsClosed (Z.1 : Set Ts) := fun Z =>
    isClosed_of_mem_irreducibleComponents _ Z.2
  let ηZ : irreducibleComponents Ts → Ts := fun Z => (hZirr Z).genericPoint
  have hηZ : ∀ Z, IsGenericPoint (ηZ Z) (Z.1 : Set Ts) := fun Z =>
    (hZirr Z).isGenericPoint_genericPoint (hZcl Z)
  have hgenZ : ∀ Z : irreducibleComponents Ts, ∀ y : T, y ⤳ (ηZ Z).1 →
      t.base y = IsLocalRing.closedPoint R → y = (ηZ Z).1 := by
    intro Z y hy hys
    let y' : Ts := ⟨y, hys⟩
    have hy' : y' ⤳ ηZ Z := Topology.IsInducing.subtypeVal.specializes_iff.mp hy
    have h1 : (Z.1 : Set Ts) ⊆ closure {y'} := by
      rw [← (hηZ Z).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy'))
        isClosed_closure
    have h2 : closure {y'} ⊆ (Z.1 : Set Ts) := Z.2.2 isIrreducible_singleton.closure h1
    have h3 : IsGenericPoint y' (Z.1 : Set Ts) := isGenericPoint_def.mpr (h2.antisymm h1)
    exact congrArg Subtype.val (h3.eq (hηZ Z))
  choose U_ hηU g_ hg_ using fun Z : irreducibleComponents Ts =>
    NeronModelInfra.exists_nhds_extension_of_isProper_of_smooth R K f t uK (ηZ Z).1 (ηZ Z).2 (hgenZ Z)

  let Ugen : T.Opens := (pullback.fst t (specGenericFibreInclusion R K)).opensRange
  let ggen : SchemeHomOver (Ugen.ι ≫ t) f :=
    ⟨(Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫ uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K), by
      simp only [Category.assoc]
      rw [pullback.condition, reassoc_of% uK.2, ← pullback.condition,
        Scheme.Hom.isoOpensRange_inv_comp_assoc]⟩

  let U : ι → T.Opens := fun i => i.elim Ugen U_
  let g : ∀ i : ι, SchemeHomOver ((U i).ι ≫ t) f := fun i =>
    match i with
    | none => ggen
    | some Z => g_ Z
  let V : T.Opens := ⨆ i, U i

  have hgU : ∀ i, pullback.fst ((U i).ι ≫ t) (specGenericFibreInclusion R K) ≫ (g i).1 =
      pullback.map ((U i).ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) (U i).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K) := by
    intro i
    cases i with
    | none =>
      have hnone : pullback.fst (Ugen.ι ≫ t) (specGenericFibreInclusion R K) ≫ (Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv =
          pullback.map (Ugen.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) Ugen.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K))]
        simp only [Category.assoc, pullback.map, pullback.lift_fst]
        rw [Scheme.Hom.isoOpensRange_inv_comp]
      show pullback.fst (Ugen.ι ≫ t) (specGenericFibreInclusion R K) ≫
          ((Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫ uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) = _
      rw [reassoc_of% hnone]
      rfl
    | some Z =>
      show pullback.fst ((U_ Z).ι ≫ t) (specGenericFibreInclusion R K) ≫ (g_ Z).1 =
        pullback.map ((U_ Z).ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) (U_ Z).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)
      rw [← genericFibreRestrict_coe_comp_fst (R := R) (K := K) f ((U_ Z).ι ≫ t) (g_ Z), hg_ Z,
        Category.assoc]

  let 𝒰 := Scheme.Opens.iSupOpenCover U
  have hUι : ∀ k, 𝒰.f k ≫ (⨆ i, U i).ι = (U k).ι := fun k => Scheme.homOfLE_ι T (le_iSup U k)
  have hcompat : ∀ i j : ι, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).1 =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).1 := by
    intro i j
    let p : pullback (𝒰.f i) (𝒰.f j) ⟶ Spec (CommRingCat.of R) :=
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ (U i).ι ≫ t
    have h12 : pullback.fst (𝒰.f i) (𝒰.f j) ≫ (U i).ι = pullback.snd (𝒰.f i) (𝒰.f j) ≫ (U j).ι := by
      rw [← hUι i, ← hUι j, pullback.condition_assoc]
    have hp₂ : pullback.snd (𝒰.f i) (𝒰.f j) ≫ (U j).ι ≫ t = p := by
      rw [← reassoc_of% h12]
    have hoi1 : IsOpenImmersion (pullback.fst (𝒰.f i) (𝒰.f j)) := inferInstance
    have hsm1 : Smooth (pullback.fst (𝒰.f i) (𝒰.f j)) := inferInstance
    have hsm0 : Smooth (U i).ι := inferInstance
    have hsm2 : Smooth ((U i).ι ≫ t) := MorphismProperty.comp_mem @Smooth _ _ hsm0 inferInstance
    haveI : Smooth p := MorphismProperty.comp_mem @Smooth _ _ hsm1 hsm2
    haveI : Flat p := inferInstance
    let a : SchemeHomOver p f := ⟨pullback.fst _ _ ≫ (g i).1, by
      rw [Category.assoc]; exact congrArg (fun h => pullback.fst (𝒰.f i) (𝒰.f j) ≫ h) (g i).2⟩
    let b : SchemeHomOver p f := ⟨pullback.snd _ _ ≫ (g j).1, by
      rw [Category.assoc]; exact (congrArg (fun h => pullback.snd (𝒰.f i) (𝒰.f j) ≫ h) (g j).2).trans hp₂⟩
    suffices hab : a = b from congrArg Subtype.val hab
    apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K f p
    apply Subtype.ext
    apply pullback.hom_ext
    · simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]
      have key : ∀ (k : ι) (q : pullback (𝒰.f i) (𝒰.f j) ⟶ (U k).toScheme) (hq : q ≫ (U k).ι ≫ t = p),
          pullback.fst p (specGenericFibreInclusion R K) ≫ q ≫ (g k).1 =
            pullback.lift (pullback.fst p (specGenericFibreInclusion R K) ≫ q ≫ (U k).ι) (pullback.snd p (specGenericFibreInclusion R K))
              (by rw [Category.assoc, Category.assoc, hq, pullback.condition]) ≫ uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K) := by
        intro k q hq
        have hm : pullback.fst p (specGenericFibreInclusion R K) ≫ q = pullback.map p (specGenericFibreInclusion R K) ((U k).ι ≫ t) (specGenericFibreInclusion R K) q (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id, hq]) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              pullback.fst ((U k).ι ≫ t) (specGenericFibreInclusion R K) := by
          simp only [pullback.map, pullback.lift_fst]
        rw [← Category.assoc (pullback.fst p (specGenericFibreInclusion R K)), hm, Category.assoc, hgU k]
        simp only [← Category.assoc]
        congr 2
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
        · simp only [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.comp_id]
      change pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).1 =
        pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).1
      refine (key i (pullback.fst _ _) rfl).trans ?_
      refine Eq.trans ?_ (key j (pullback.snd _ _) hp₂).symm
      have h12' : pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ (U i).ι =
          pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ (U j).ι := by rw [h12]
      congr 2
    · simp only [genericFibreRestrict_coe_comp_snd]
  let v : V.toScheme ⟶ X := 𝒰.glueMorphisms (fun i => (g i).1) hcompat
  have hv : ∀ i, 𝒰.f i ≫ v = (g i).1 := fun i => 𝒰.ι_glueMorphisms _ _ i
  have hvf : v ≫ f = V.ι ≫ t := by
    apply 𝒰.hom_ext
    intro i
    rw [reassoc_of% (hv i)]
    refine ((g i).2).trans ?_
    change (U i).ι ≫ t = T.homOfLE (le_iSup U i) ≫ (⨆ i, U i).ι ≫ t
    rw [Scheme.homOfLE_ι_assoc]
  refine ⟨V, ⟨v, hvf⟩, ?_, ?_, ?_⟩
  · intro x hx
    have : x ∈ U none := by
      change x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
      rw [Scheme.Hom.opensRange_pullbackFst]
      change t.base x ∈ (specGenericFibreInclusion R K).opensRange
      rw [Scheme.Hom.mem_opensRange]

      refine ⟨IsLocalRing.closedPoint K, ?_⟩
      apply PrimeSpectrum.ext
      have h1 : ((specGenericFibreInclusion R K).base (IsLocalRing.closedPoint K)).asIdeal = ⊥ := by
        change Ideal.comap (algebraMap R K) (IsLocalRing.maximalIdeal K) = ⊥
        rw [IsLocalRing.maximalIdeal_eq_bot (R := K), Ideal.comap_bot_of_injective _
          (IsFractionRing.injective R K)]
      have h2 : (t.base x).asIdeal = ⊥ := by
        by_contra hne
        apply hx
        apply PrimeSpectrum.ext
        exact IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hne (t.base x).isPrime)
      rw [h1, h2]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨none, this⟩
  · intro Z hZ
    exact ⟨ηZ ⟨Z, hZ⟩, (hηZ ⟨Z, hZ⟩).mem, TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨Z, hZ⟩, hηU ⟨Z, hZ⟩⟩⟩
  · apply pullback.hom_ext
    ·
      simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]
      have hrange : Set.range (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base ⊆ Set.range (𝒰.f none).base := by
        rintro _ ⟨z, rfl⟩
        have hz : (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base z ∈ Set.range (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base :=
          ⟨z, rfl⟩
        rw [IsOpenImmersion.range_pullbackFst] at hz
        have h1 : Set.range (𝒰.f none).base = ((V.ι ⁻¹ᵁ (U none) : V.toScheme.Opens) : Set V) := by
          change Set.range (T.homOfLE (le_iSup U none)).base = _
          rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
        rw [h1]
        change V.ι.base ((pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base z) ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
        rw [Scheme.Hom.opensRange_pullbackFst]
        exact hz
      let l := IsOpenImmersion.lift (𝒰.f none) (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)) hrange
      have hl : l ≫ 𝒰.f none = pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K) := IsOpenImmersion.lift_fac _ _ _
      have hkey : l ≫ (Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv =
          pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K))]
        simp only [Category.assoc, pullback.map, pullback.lift_fst]
        rw [← hl, Category.assoc]
        congr 1
        simp only [𝒰, Scheme.Opens.iSupOpenCover, V, Scheme.homOfLE_ι]
        exact Scheme.Hom.isoOpensRange_inv_comp _
      rw [← hl, Category.assoc, hv none]
      change l ≫ ((Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫ uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) = _
      rw [reassoc_of% hkey]
    · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
      rw [uK.2, pullback.lift_snd, Category.comp_id]
end NeronOpenExtension
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem NeronModelInfra.exists_opens_extension_of_isProper_of_smooth
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z, x.1 ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).1 =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by p2m_exact_reverting @_root_.FermatProofs.NeronOpenExtension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_extension_of_subset_opens
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z, x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by
  obtain ⟨G⟩ := hA.hasGroupLaw
  haveI : Smooth f := hA.smooth
  haveI : IsSeparated f := hA.proper.toIsSeparated
  obtain ⟨W, d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension R G t V hVη hVs v
  exact GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension R G t V hVη hVs v W d hd
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_extension_of_subset_opens
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_extension_of_subset_opens
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z, x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_extension_of_subset_opens.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace NGlue

theorem specGenericFibreInclusion_base_ne_closedPoint
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (p : Spec (CommRingCat.of K)) :
    (specGenericFibreInclusion R K).base p ≠ IsLocalRing.closedPoint R := by
  intro h
  have hid : ((specGenericFibreInclusion R K).base p).asIdeal = ⊥ := by
    change (PrimeSpectrum.comap (algebraMap R K) p).asIdeal = ⊥
    rw [PrimeSpectrum.comap_asIdeal]
    have hp : p.asIdeal = ⊥ := by
      haveI := p.isPrime
      exact Ideal.eq_bot_of_prime p.asIdeal
    rw [hp, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)
  rw [h] at hid
  have hmax : IsLocalRing.maximalIdeal R = ⊥ := hid
  exact IsDiscreteValuationRing.not_isField R ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hmax)

end NGlue

theorem solution
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t] :
    Function.Surjective (genericFibreRestrict R K f t) := by
  intro uK
  haveI : IsProper f := hA.proper

  obtain ⟨V, v, hVη, hVs, hcompat⟩ :=
    NeronModelInfra.exists_opens_extension_of_isProper_of_smooth R K f t uK

  obtain ⟨φ, hφ⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_extension_of_subset_opens R hA t V hVη hVs v
  refine ⟨φ, ?_⟩

  have hrange : Set.range (pullback.fst t (specGenericFibreInclusion R K)).base ⊆ Set.range V.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hVη
    have hc : (pullback.fst t (specGenericFibreInclusion R K) ≫ t).base p =
        (pullback.snd t (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K).base p := by
      rw [pullback.condition]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at hc
    rw [hc]
    exact NGlue.specGenericFibreInclusion_base_ne_closedPoint R K _

  let l : pullback t (specGenericFibreInclusion R K) ⟶ (V : Scheme.{u}) :=
    IsOpenImmersion.lift V.ι (pullback.fst t (specGenericFibreInclusion R K)) hrange
  have hl : l ≫ V.ι = pullback.fst t (specGenericFibreInclusion R K) := IsOpenImmersion.lift_fac _ _ _
  let n : pullback t (specGenericFibreInclusion R K) ⟶ pullback (V.ι ≫ t) (specGenericFibreInclusion R K) :=
    pullback.lift l (pullback.snd t (specGenericFibreInclusion R K)) (by rw [← Category.assoc, hl, pullback.condition])
  let m : pullback (V.ι ≫ t) (specGenericFibreInclusion R K) ⟶ pullback t (specGenericFibreInclusion R K) :=
    pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hnm : n ≫ m = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [m, n, Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst_assoc, hl]
    · simp only [m, n, Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

  have hmφ : m ≫ (genericFibreRestrict R K f t φ).1 = (genericFibreRestrict R K f (V.ι ≫ t) v).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst, ← hφ]
      simp only [m, pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]
      simp only [m, pullback.lift_snd, Category.comp_id]
  apply Subtype.ext
  calc (genericFibreRestrict R K f t φ).1
      = (n ≫ m) ≫ (genericFibreRestrict R K f t φ).1 := by rw [hnm, Category.id_comp]
    _ = n ≫ (genericFibreRestrict R K f (V.ι ≫ t) v).1 := by rw [Category.assoc, hmφ]
    _ = (n ≫ m) ≫ uK.1 := by rw [hcompat, Category.assoc]
    _ = uK.1 := by rw [hnm, Category.id_comp]
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.genericFibreRestrict_surjective_of_quasiCompact
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t] :
    Function.Surjective (genericFibreRestrict R K f t) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact.solution
end
section
namespace FermatProofs.AbelianSchemeNeronProperty
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : GoodReductionJacobian.AbelianSchemePropertyBundle R f) :
    NeronModelInfra.NeronModelPropertyBundle R K f := by
  haveI : IsProper f := hA.proper
  have hsep : IsSeparated f := inferInstance
  refine ⟨hA.smooth, hsep, inferInstance, inferInstance, ?_⟩
  refine neronUniqueExtension_of_forall_quasiCompact R K f fun T t ht hqc => ?_
  haveI := ht
  haveI := hqc
  haveI : Flat t := inferInstance
  exact ⟨genericFibreRestrict_injective_of_flat_of_isSeparated R K f t,
    hA.genericFibreRestrict_surjective_of_quasiCompact R K t⟩
end AbelianSchemeNeronProperty
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.NeronModelPropertyBundle.of_abelianSchemePropertyBundle
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : GoodReductionJacobian.AbelianSchemePropertyBundle R f) :
    NeronModelInfra.NeronModelPropertyBundle R K f := by p2m_exact_reverting @_root_.FermatProofs.AbelianSchemeNeronProperty.solution
end
