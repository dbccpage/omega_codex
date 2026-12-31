import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.MinimalComponentReadings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OpenImmersions.DiscreteOfFormallySmoothStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.UniformizerPrimeInStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.DiscreteSpecialFibreGenericStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Z X Y : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) [Smooth z] [Smooth f] [Smooth g] [LocallyOfFiniteType g]
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (yT : ↑Y) (hyT : g.base yT = IsLocalRing.closedPoint R)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z g) (hv₁ : v ≫ pullback.fst z g = U₀.ι ≫ pullback.fst z f)
    (hgen : yT ⤳ (v ≫ pullback.snd z g).base ⟨η, hηU⟩)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (hdom' : IsDomain ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : letI : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : letI : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    (v ≫ pullback.snd z g).base ⟨η, hηU⟩ = yT ∧
      ∃ (U₁ : (pullback z f).Opens) (_ : η ∈ U₁) (h₁ : U₁ ≤ U₀),
        IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v) := by
  classical

  set x : ↥(U₀ : Scheme.{u}) := ⟨η, hηU⟩ with hx
  have hU₀ι : ∀ u : ↥(U₀ : Scheme.{u}), U₀.ι.base u = u.1 := fun u => rfl

  have hQ : v ≫ pullback.fst z g ≫ z = U₀.ι ≫ pullback.fst z f ≫ z := by rw [← Category.assoc, hv₁, Category.assoc]

  have hxs : (U₀.ι ≫ pullback.fst z f ≫ z).base x = IsLocalRing.closedPoint R := by
    rw [Scheme.Hom.comp_apply]; exact hη
  have hxmax : ∀ y : ↥(U₀ : Scheme.{u}), y ⤳ x → (U₀.ι ≫ pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R →
      y = x := by
    intro y hy hys
    apply U₀.ι.isOpenEmbedding.injective
    rw [Scheme.Hom.comp_apply] at hys
    exact hmax _ (hy.map U₀.ι.continuous) hys
  obtain ⟨_, hdvr⟩ :=
    AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R (U₀.ι ≫ pullback.fst z f ≫ z)
      x hxs hxmax
  haveI := hdom
  haveI := hdvr

  obtain ⟨ϖ, hϖirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖirr
  have hvxs : (pullback.fst z g ≫ z).base (v.base x) = IsLocalRing.closedPoint R := by
    rw [← Scheme.Hom.comp_apply, hQ]; exact hxs
  letI algQ : Algebra R ((pullback z g).presheaf.stalk (v.base x)) := NeronModelInfra.stalkAlgebra (pullback.fst z g ≫ z) (v.base x)
  obtain ⟨hπ0, hπ⟩ :=
    AlgebraicGeometry.Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint ϖ hϖ
      (pullback.fst z g ≫ z) (v.base x) hvxs
      (NeronModelInfra.fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (pullback.fst z g ≫ z) (v.base x))

  haveI : LocallyOfFiniteType (v ≫ pullback.fst z g ≫ z) := by rw [hQ]; infer_instance
  haveI : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v (pullback.fst z g ≫ z)
  haveI : IsLocallyNoetherian (pullback z g) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst z g ≫ z)
  haveI := hdom'
  obtain ⟨V₁, hxV₁, hV₁⟩ :=
    AlgebraicGeometry.exists_isOpenImmersion_of_formallySmooth_stalk_of_isFractionRing_of_isDiscreteValuationRing
      v x (algebraMap R _ ϖ) hπ0 hπ hfrac hfs

  let U₁ : (pullback z f).Opens := U₀.ι ''ᵁ V₁
  have h₁ : U₁ ≤ U₀ := by simpa using U₀.ι.image_le_opensRange V₁
  have hηU₁ : η ∈ U₁ := ⟨x, hxV₁, rfl⟩
  have hhom : (pullback z f).homOfLE h₁ = (U₀.ι.isoImage V₁).inv ≫ V₁.ι := by
    rw [← cancel_mono U₀.ι, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoImage_inv_ι]
  haveI hv : IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v) := by
    rw [hhom, Category.assoc]; infer_instance
  refine ⟨?_, U₁, hηU₁, h₁, hv⟩

  have hgen₁ : GeneralizingMap ((pullback z f).homOfLE h₁ ≫ v).base :=
    Topology.IsOpenEmbedding.generalizingMap ((pullback z f).homOfLE h₁ ≫ v).isOpenEmbedding
  have hgen₂ : GeneralizingMap (pullback.snd z g).base := Flat.generalizingMap _
  have hgenq := hgen₁.comp hgen₂
  set x₁ : ↥(U₁ : Scheme.{u}) := ⟨η, hηU₁⟩ with hx₁
  have hx₁x : ((pullback z f).homOfLE h₁).base x₁ = x := by
    apply U₀.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rfl
  have hstr : U₁.ι ≫ pullback.fst z f ≫ z = ((pullback z f).homOfLE h₁ ≫ v) ≫ pullback.snd z g ≫ g := by
    rw [← Scheme.homOfLE_ι (pullback z f) h₁, Category.assoc, ← hQ, pullback.condition, Category.assoc]
  have key : ∀ y' : ↥Y, y' ⤳ (pullback.snd z g).base (v.base x) → g.base y' = IsLocalRing.closedPoint R →
      y' = (pullback.snd z g).base (v.base x) := by
    intro y' hy' hy's
    have hy'' : y' ⤳ ((pullback.snd z g).base ∘ ((pullback z f).homOfLE h₁ ≫ v).base) x₁ := by
      rwa [Function.comp_apply, Scheme.Hom.comp_apply, hx₁x]
    obtain ⟨x', hx'x₁, hx'y⟩ := hgenq hy''
    have hsp : U₁.ι.base x' ⤳ η := hx'x₁.map U₁.ι.continuous
    have hx's : (pullback.fst z f ≫ z).base (U₁.ι.base x') = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, hstr, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Function.comp_apply
        (f := ⇑(ConcreteCategory.hom (pullback.snd z g).base)), hx'y]
      exact hy's
    have hx'η : U₁.ι.base x' = η := hmax _ hsp hx's
    have hx'eq : x' = x₁ := U₁.ι.isOpenEmbedding.injective hx'η
    rw [← hx'y, hx'eq, Function.comp_apply, Scheme.Hom.comp_apply, hx₁x]
  rw [Scheme.Hom.comp_apply] at hgen ⊢
  exact (key yT hgen hyT).symm
end S_AlgebraicGeometry_Smooth_snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.ComponentReading.isDomain NeronModelInfra.MinimalComponentData.finite NeronModelInfra.ComponentReading.isDiscreteValuationRing NeronModelInfra.ComponentReading.locallyOfFiniteType NeronModelInfra.ComponentReading.smooth NeronModelInfra.MinimalComponentData.nonempty NeronModelInfra.ComponentReading.isOpenImmersion NeronModelInfra.ModelFamily.isOpenImmersion_chart PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] NeronModelInfra.MinimalComponentData.mk.injEq NeronModelInfra.ComponentReading.mk.injEq NeronModelInfra.ComponentReading.mk.sizeOf_spec NeronModelInfra.MinimalComponentData.mk.sizeOf_spec NeronModelInfra.pointGenericFibre_coe_comp_fst NeronModelInfra.pointGenericFibre_coe_comp_snd NeronModelInfra.ModelFamily.mk.injEq NeronModelInfra.ModelFamily.mk.sizeOf_spec NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Smooth.snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Z X Y : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) [Smooth z] [Smooth f] [Smooth g] [LocallyOfFiniteType g]
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (yT : ↑Y) (hyT : g.base yT = IsLocalRing.closedPoint R)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z g) (hv₁ : v ≫ pullback.fst z g = U₀.ι ≫ pullback.fst z f)
    (hgen : yT ⤳ (v ≫ pullback.snd z g).base ⟨η, hηU⟩)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (hdom' : IsDomain ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : letI : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : letI : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    (v ≫ pullback.snd z g).base ⟨η, hηU⟩ = yT ∧
      ∃ (U₁ : (pullback z f).Opens) (_ : η ∈ U₁) (h₁ : U₁ ≤ U₀),
        IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk.solution
end
section
namespace FermatProofs.TranslationExtensionMinimalRep

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)
    (U₁ : (pullback z f).Opens) (hηU₁ : η ∈ U₁) (h₁ : U₁ ≤ U₀)
    (hv : IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v))
    (hyτ : τ₀.1.base ⟨η, hηU⟩ = T.y)
    (c : D.ι) (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (D.C c).f)
    (hε : IsOpenImmersion ε.1) (hεy : ε.1.base ⟨T.y, hyW⟩ = (D.C c).y)
    (hεchart : (genericFibreRestrict R K (D.C c).f (W.ι ≫ T.f) ε).1 ≫ (D.C c).e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1) :
    ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1 := by
  classical

  let W₁ : T.Y.Opens := W.ι ''ᵁ (ε.1 ⁻¹ᵁ (V c))
  have hW₁W : W₁ ≤ W := by simpa using W.ι.image_le_opensRange (ε.1 ⁻¹ᵁ (V c))
  let U : (pullback z f).Opens := U₁ ⊓ U₀.ι ''ᵁ (τ₀.1 ⁻¹ᵁ W₁)
  have hUU₁ : U ≤ U₁ := inf_le_left
  have hUU₀ : U ≤ U₀ := hUU₁.trans h₁
  have hηU' : η ∈ U := by
    refine ⟨hηU₁, ?_⟩
    show η ∈ (U₀.ι ''ᵁ (τ₀.1 ⁻¹ᵁ W₁) : Set _)
    rw [Scheme.Hom.coe_image]
    refine ⟨⟨η, hηU⟩, ?_, rfl⟩
    show τ₀.1.base ⟨η, hηU⟩ ∈ (W₁ : Set _)
    rw [hyτ, Scheme.Hom.coe_image]
    exact ⟨⟨T.y, hyW⟩, show ε.1.base ⟨T.y, hyW⟩ ∈ V c by rw [hεy]; exact hyV c, rfl⟩

  let t₁ : (U : Scheme.{u}) ⟶ T.Y := (pullback z f).homOfLE hUU₀ ≫ τ₀.1
  have hι_homOfLE : ∀ u : (U : Scheme.{u}), U₀.ι.base (((pullback z f).homOfLE hUU₀).base u) = u.1 := by
    intro u
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rfl
  have ht₁W₁ : ∀ u : (U : Scheme.{u}), t₁.base u ∈ W₁ := by
    intro u
    obtain ⟨w, hw, hwu⟩ := (show u.1 ∈ (U₀.ι ''ᵁ (τ₀.1 ⁻¹ᵁ W₁) : Set _) from u.2.2)
    have hw' : w = ((pullback z f).homOfLE hUU₀).base u :=
      U₀.ι.isOpenEmbedding.injective (hwu.trans (hι_homOfLE u).symm)
    show τ₀.1.base (((pullback z f).homOfLE hUU₀).base u) ∈ W₁
    rw [← hw']; exact hw
  have hrange₁ : Set.range t₁.base ⊆ Set.range W.ι.base := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hW₁W (ht₁W₁ u)
  let t₂ : (U : Scheme.{u}) ⟶ (W : Scheme.{u}) := IsOpenImmersion.lift W.ι t₁ hrange₁
  have ht₂ : t₂ ≫ W.ι = t₁ := IsOpenImmersion.lift_fac _ _ _

  have ht₂V : ∀ u : (U : Scheme.{u}), (t₂ ≫ ε.1).base u ∈ V c := by
    intro u
    obtain ⟨w, hw, hwu⟩ := (show t₁.base u ∈ (W₁ : Set _) from ht₁W₁ u)
    have hw' : w = t₂.base u :=
      W.ι.isOpenEmbedding.injective (hwu.trans (by rw [← Scheme.Hom.comp_apply, ht₂]))
    rw [Scheme.Hom.comp_apply, ← hw']
    exact hw
  have hrange₂ : Set.range (t₂ ≫ ε.1).base ⊆ Set.range (V c).ι.base := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ht₂V u
  let t₄ : (U : Scheme.{u}) ⟶ (V c : Scheme.{u}) := IsOpenImmersion.lift (V c).ι (t₂ ≫ ε.1) hrange₂
  have ht₄ : t₄ ≫ (V c).ι = t₂ ≫ ε.1 := IsOpenImmersion.lift_fac _ _ _

  have hUover : U.ι ≫ pullback.fst z f ≫ z = (pullback z f).homOfLE hUU₀ ≫ U₀.ι ≫ pullback.fst z f ≫ z := by
    rw [Scheme.homOfLE_ι_assoc]
  let a : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) (U₀.ι ≫ pullback.fst z f ≫ z) :=
    ⟨(pullback z f).homOfLE hUU₀, hUover.symm⟩
  let b : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) (W.ι ≫ T.f) :=
    ⟨t₂, by rw [← Category.assoc, ht₂, Category.assoc, τ₀.2, hUover]⟩
  let dd : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) ((V c).ι ≫ (D.C c).f) :=
    ⟨t₄, by rw [← Category.assoc, ht₄, Category.assoc, ε.2, ← Category.assoc, ht₂, Category.assoc, τ₀.2, hUover]⟩
  let τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f := NeronModelInfra.schemeHomOverComp dd (j c)
  have hba : NeronModelInfra.schemeHomOverComp b ⟨W.ι, rfl⟩ = NeronModelInfra.schemeHomOverComp a τ₀ :=
    Subtype.ext ht₂
  have hdb : NeronModelInfra.schemeHomOverComp dd ⟨(V c).ι, rfl⟩ = NeronModelInfra.schemeHomOverComp b ε :=
    Subtype.ext ht₄
  refine ⟨U, hηU', τ, ?_, ?_⟩
  ·
    haveI := hjopen c
    haveI := hε
    haveI := hv
    have ht₁def : t₁ = (pullback z f).homOfLE hUU₀ ≫ τ₀.1 := rfl
    obtain ⟨mW, hmW⟩ : ∃ m : pullback z (W.ι ≫ T.f) ⟶ pullback z T.f,
        m = pullback.map z (W.ι ≫ T.f) z T.f (𝟙 Z) W.ι (𝟙 _) (by simp) (by simp) := ⟨_, rfl⟩
    obtain ⟨mε, hmε⟩ : ∃ m : pullback z (W.ι ≫ T.f) ⟶ pullback z (D.C c).f,
        m = pullback.map z (W.ι ≫ T.f) z (D.C c).f (𝟙 Z) ε.1 (𝟙 _) (by simp)
          (by rw [Category.comp_id, ε.2]) := ⟨_, rfl⟩
    obtain ⟨mV, hmV⟩ : ∃ m : pullback z ((V c).ι ≫ (D.C c).f) ⟶ pullback z (D.C c).f,
        m = pullback.map z ((V c).ι ≫ (D.C c).f) z (D.C c).f (𝟙 Z) (V c).ι (𝟙 _) (by simp) (by simp) := ⟨_, rfl⟩
    obtain ⟨mj, hmj⟩ : ∃ m : pullback z ((V c).ι ≫ (D.C c).f) ⟶ pullback z f,
        m = pullback.map z ((V c).ι ≫ (D.C c).f) z f (𝟙 Z) (j c).1 (𝟙 _) (by simp)
          (by rw [Category.comp_id, (j c).2]) := ⟨_, rfl⟩
    haveI : IsOpenImmersion mW := by rw [hmW]; infer_instance
    haveI : IsOpenImmersion mε := by rw [hmε]; infer_instance
    haveI : IsOpenImmersion mV := by rw [hmV]; infer_instance
    haveI : IsOpenImmersion mj := by rw [hmj]; infer_instance

    obtain ⟨M₁, hM₁⟩ : ∃ m : (U : Scheme.{u}) ⟶ pullback z (W.ι ≫ T.f),
        m = pullback.lift (U.ι ≫ pullback.fst z f) t₂ (by rw [Category.assoc]; exact b.2.symm) := ⟨_, rfl⟩
    have hM₁v : M₁ ≫ mW = (pullback z f).homOfLE hUU₁ ≫ ((pullback z f).homOfLE h₁ ≫ v) := by
      rw [hM₁, hmW]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, hv₁, Scheme.homOfLE_ι_assoc]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hv₂, Scheme.homOfLE_homOfLE_assoc,
          ht₂, ht₁def]
    haveI : IsOpenImmersion (M₁ ≫ mW) := by rw [hM₁v]; infer_instance
    haveI : IsOpenImmersion M₁ := IsOpenImmersion.of_comp M₁ mW

    obtain ⟨M₃, hM₃⟩ : ∃ m : (U : Scheme.{u}) ⟶ pullback z ((V c).ι ≫ (D.C c).f),
        m = pullback.lift (U.ι ≫ pullback.fst z f) t₄ (by rw [Category.assoc]; exact dd.2.symm) := ⟨_, rfl⟩
    have hM₃M₁ : M₃ ≫ mV = M₁ ≫ mε := by
      rw [hM₃, hmV, hM₁, hmε]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, ht₄]
    haveI : IsOpenImmersion (M₃ ≫ mV) := by rw [hM₃M₁]; infer_instance
    haveI : IsOpenImmersion M₃ := IsOpenImmersion.of_comp M₃ mV

    have hL : pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
        ((Category.assoc _ _ _).trans τ.2.symm) = M₃ ≫ mj := by
      rw [hM₃, hmj]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        rfl
    rw [hL]
    infer_instance
  ·
    have hF := fun {A B C : Scheme.{u}} (fa : A ⟶ Spec (CommRingCat.of R)) (fb : B ⟶ Spec (CommRingCat.of R))
        (fc : C ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver fb fa) (ψ : SchemeHomOver fa fc) =>
      congrArg Subtype.val (NeronModelInfra.genericFibreRestrict_schemeHomOverComp R K fa fb fc φ ψ)
    simp only [NeronModelInfra.schemeHomOverComp_coe] at hF
    have S6 := hτ₀
    rw [NeronModelInfra.schemeHomOverComp_coe] at S6
    have ha1 : a.1 = (pullback z f).homOfLE hUU₀ := rfl
    have S7 : (genericFibreRestrict R K (U₀.ι ≫ pullback.fst z f ≫ z) (U.ι ≫ pullback.fst z f ≫ z) a).1 ≫
        pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
          (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
          (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) := by
      apply pullback.hom_ext
      · simp only [NeronModelInfra.genericFibreRestrict, ha1, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc, Scheme.homOfLE_ι]
      · simp only [NeronModelInfra.genericFibreRestrict, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.comp_id]
    rw [NeronModelInfra.schemeHomOverComp_coe]
    change (genericFibreRestrict R K f _ (NeronModelInfra.schemeHomOverComp dd (j c))).1 ≫ e.1 = _
    rw [reassoc_of% (hF _ _ _ dd (j c)), hjchart c, ← reassoc_of% (hF _ _ _ dd ⟨(V c).ι, rfl⟩), hdb,
      reassoc_of% (hF _ _ _ b ε), hεchart, ← reassoc_of% (hF _ _ _ b ⟨W.ι, rfl⟩), hba,
      reassoc_of% (hF _ _ _ a τ₀), S6, reassoc_of% S7]
end TranslationExtensionMinimalRep
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_nhds_translation_extension_isOpenImmersion_of_isOpenImmersion_homOfLE_comp_of_isOmegaMinimalRep
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)
    (U₁ : (pullback z f).Opens) (hηU₁ : η ∈ U₁) (h₁ : U₁ ≤ U₀)
    (hv : IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v))
    (hyτ : τ₀.1.base ⟨η, hηU⟩ = T.y)
    (c : D.ι) (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (D.C c).f)
    (hε : IsOpenImmersion ε.1) (hεy : ε.1.base ⟨T.y, hyW⟩ = (D.C c).y)
    (hεchart : (genericFibreRestrict R K (D.C c).f (W.ι ≫ T.f) ε).1 ≫ (D.C c).e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1) :
    ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1 := by p2m_exact_reverting @_root_.FermatProofs.TranslationExtensionMinimalRep.solution
end
section
namespace FermatProofs.TranslationExtensionFormallySmooth
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)
    (hgen : T.y ⤳ τ₀.1.base ⟨η, hηU⟩)
    (hn : ∃ c : D.ι, T.n = (D.C c).n)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (hdom' : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1 := by

  obtain ⟨hyτ, U₁, hηU₁, h₁, hv⟩ :=
    AlgebraicGeometry.Smooth.snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk z f T.f η hη hmax T.y T.hy U₀ hηU v hv₁ (by rw [hv₂]; exact hgen)
      hdom hdom' hfrac hfs

  obtain ⟨c, W, hyW, ε, hε, hεy, hεchart⟩ := hD.2 T hn

  exact NeronModelInfra.exists_nhds_translation_extension_isOpenImmersion_of_isOpenImmersion_homOfLE_comp_of_isOmegaMinimalRep K LXK d ω D hD X f e V j hyV hVK hjopen hjchart hcover Z z uK η hη hmax T U₀ hηU τ₀ hτ₀ v hv₁ hv₂
    U₁ hηU₁ h₁ hv (by rw [← hv₂]; exact hyτ) c W hyW ε hε hεy hεchart
end TranslationExtensionFormallySmooth
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_nhds_translation_extension_isOpenImmersion_of_formallySmooth_stalk_of_isOmegaMinimal
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)
    (hgen : T.y ⤳ τ₀.1.base ⟨η, hηU⟩)
    (hn : ∃ c : D.ι, T.n = (D.C c).n)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (hdom' : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1 := by p2m_exact_reverting @_root_.FermatProofs.TranslationExtensionFormallySmooth.solution
end
