import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.GenericFibreOpenImmersion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.DiscreteSpecialFibreGenericStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OpenImmersions.OfStalkIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IrreducibleComponentOpen
section
namespace FermatProofs.S_Topology_IsConstructible_mem_of_mem_closure_of_forall_specializes

set_option autoImplicit false

open Topology

universe u

theorem solution
    {X : Type u} [TopologicalSpace X] {s : Set X} (hs : Topology.IsConstructible s)
    {x : X} (hx : x ∈ closure s) (hgen : ∀ y ∈ s, x ⤳ y) : x ∈ s := by
  revert hx hgen
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    intro hx hgen
    have hxV : x ∉ V := fun h =>
      (closure_minimal (fun z hz => hz.2) hV.1.isClosed_compl hx) h
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hx⟩
    exact ⟨(hgen y hy).mem_open hU.1 hy.1, hxV⟩
  | sup s _ t _ hs' ht' =>
    intro hx hgen
    change x ∈ closure (s ∪ t) at hx
    rw [closure_union] at hx
    rcases hx with hx | hx
    · exact Or.inl (hs' hx fun y hy => hgen y (Or.inl hy))
    · exact Or.inr (ht' hx fun y hy => hgen y (Or.inr hy))
end S_Topology_IsConstructible_mem_of_mem_closure_of_forall_specializes
end FermatProofs
end
section

set_option autoImplicit false

open Topology

universe u

theorem Topology.IsConstructible.mem_of_mem_closure_of_forall_specializes
    {X : Type u} [TopologicalSpace X] {s : Set X} (hs : Topology.IsConstructible s)
    {x : X} (hx : x ∈ closure s) (hgen : ∀ y ∈ s, x ⤳ y) : x ∈ s := by p2m_exact_reverting @_root_.FermatProofs.S_Topology_IsConstructible_mem_of_mem_closure_of_forall_specializes.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_mem_image_of_mem_closure_image_of_forall_specializes

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Topology

universe u

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {C : Set X} (hC : Topology.IsConstructible C)
    {y : Y} (hy : y ∈ closure (f.base '' C)) (hgen : ∀ c ∈ C, y ⤳ f.base c) :
    y ∈ f.base '' C :=
  (f.isConstructible_image hC).mem_of_mem_closure_of_forall_specializes hy
    (by rintro _ ⟨c, hc, rfl⟩; exact hgen c hc)
end S_AlgebraicGeometry_mem_image_of_mem_closure_image_of_forall_specializes
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Topology

universe u

theorem AlgebraicGeometry.mem_image_of_mem_closure_image_of_forall_specializes
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {C : Set X} (hC : Topology.IsConstructible C)
    {y : Y} (hy : y ∈ closure (f.base '' C)) (hgen : ∀ c ∈ C, y ⤳ f.base c) :
    y ∈ f.base '' C := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_mem_image_of_mem_closure_image_of_forall_specializes.solution
end
section
namespace FermatProofs.GenericFibreImageImmersion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) :
    IsOpenImmersion δ.toImage ∧
      Set.range δ.toImage.base =
        {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R} ∧
      Set.range δ.imageι.base = closure (Set.range δ.base) := by
  classical
  obtain ⟨_, hsep₁, _, hqc₁⟩ := hf₁
  obtain ⟨_, hsep₂, _, hqc₂⟩ := hf₂
  haveI := he₁; haveI := he₂

  have hc : pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K) =
      δ ≫ pullback.fst f₁ f₂ := hδ₁.symm
  let c : pullback e₁.1 e₂.1 ⟶ pullback (pullback.fst f₁ (specGenericFibreInclusion R K)) (pullback.fst f₁ f₂) :=
    pullback.lift (pullback.fst e₁.1 e₂.1) δ hc
  have hc₁ : c ≫ pullback.fst _ _ = pullback.fst e₁.1 e₂.1 := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd _ _ = δ := pullback.lift_snd _ _ _

  have : IsClosedImmersion (c ≫ pullback.fst (pullback.fst f₁ (specGenericFibreInclusion R K))
      (pullback.fst f₁ f₂)) := by rw [hc₁]; infer_instance
  have hcci : IsClosedImmersion c := IsClosedImmersion.of_comp c (pullback.fst _ _)

  have hδimm : IsImmersion δ := by rw [← hc₂]; infer_instance
  have hδqc : QuasiCompact δ := by rw [← hc₂]; infer_instance
  refine ⟨inferInstance, ?_, ?_⟩
  swap
  ·
    change Set.range δ.ker.subschemeι = closure (Set.range δ)
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  ·
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hrange := NeronModelInfra.range_specGenericFibreInclusion_eq_basicOpen R K hϖ

    have hgen : ∀ q : PrimeSpectrum R, q ≠ IsLocalRing.closedPoint R ↔
        q ∈ Set.range (specGenericFibreInclusion R K).base := by
      intro q
      rw [hrange]
      change q ≠ IsLocalRing.closedPoint R ↔ q ∈ PrimeSpectrum.basicOpen ϖ
      rw [PrimeSpectrum.mem_basicOpen]
      constructor
      · intro hq hmem
        apply hq
        apply PrimeSpectrum.ext
        change q.asIdeal = IsLocalRing.maximalIdeal R
        refine ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le q.isPrime.ne_top ?_).symm
        rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
        exact hmem
      · rintro hq rfl
        apply hq
        change ϖ ∈ IsLocalRing.maximalIdeal R
        rw [hϖ.maximalIdeal_eq]
        exact Ideal.mem_span_singleton_self ϖ
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      show f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base (δ.toImage.base x))) ≠ _
      have e1 : δ.imageι.base (δ.toImage.base x) = δ.base x := by
        rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
      have hm : δ ≫ pullback.fst f₁ f₂ ≫ f₁ = pullback.fst e₁.1 e₂.1 ≫
          pullback.snd f₁ (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K := by
        rw [← Category.assoc, hδ₁, Category.assoc, pullback.condition]
      have e2 : f₁.base ((pullback.fst f₁ f₂).base (δ.base x)) =
          (specGenericFibreInclusion R K).base ((pullback.snd f₁ (specGenericFibreInclusion R K)).base
            ((pullback.fst e₁.1 e₂.1).base x)) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply,
          Scheme.Hom.comp_apply]
      rw [e1, e2]
      exact (hgen _).mpr ⟨_, rfl⟩
    · intro d hd
      change f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ _ at hd

      have h1 : (pullback.fst f₁ f₂).base (δ.imageι.base d) ∈
          Set.range (pullback.fst f₁ (specGenericFibreInclusion R K)).base := by
        rw [Scheme.Pullback.range_fst]
        exact (hgen _).mp hd
      have h2 : δ.imageι.base d ∈ Set.range (pullback.snd (pullback.fst f₁ (specGenericFibreInclusion R K))
          (pullback.fst f₁ f₂)).base := by
        rw [Scheme.Pullback.range_snd]
        exact h1

      have h3 : δ.imageι.base d ∈ closure (Set.range δ.base) := by
        rw [← Scheme.Hom.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨d, rfl⟩

      have h4 : δ.imageι.base d ∈ Set.range δ.base := by
        obtain ⟨u, hu⟩ := h2
        have hq₂ := (pullback.snd (pullback.fst f₁ (specGenericFibreInclusion R K))
          (pullback.fst f₁ f₂)).isOpenEmbedding
        have hcl : IsClosed (Set.range c.base) := c.isClosedEmbedding.isClosed_range
        have : Set.range δ.base = (pullback.snd (pullback.fst f₁ (specGenericFibreInclusion R K))
            (pullback.fst f₁ f₂)).base '' Set.range c.base := by
          rw [← Set.range_comp, ← hc₂]
          rfl
        rw [this] at h3 ⊢
        have hu' : u ∈ closure (Set.range c.base) := by
          rw [hq₂.isEmbedding.closure_eq_preimage_closure_image, Set.mem_preimage, hu]
          exact h3
        rw [hcl.closure_eq] at hu'
        exact ⟨u, hu', hu⟩
      obtain ⟨x, hx⟩ := h4
      refine ⟨x, δ.imageι.isClosedEmbedding.injective ?_⟩
      rw [← hx, ← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
end GenericFibreImageImmersion
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.isOpenImmersion_toImage_and_range_toImage_and_range_imageInc_of_genericFibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) :
    IsOpenImmersion δ.toImage ∧
      Set.range δ.toImage.base =
        {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R} ∧
      Set.range δ.imageι.base = closure (Set.range δ.base) := by p2m_exact_reverting @_root_.FermatProofs.GenericFibreImageImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isIso_stalkMap_of_isIso_stalkMap_genericPoint

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

namespace BirationalStalkIso

theorem stalkSpecializes_injective {X : Scheme.{u}} [IsIntegral X] {x y : X} (h : x ⤳ y) :
    Function.Injective (X.presheaf.stalkSpecializes h) := by

  have hgx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hcomp : X.presheaf.stalkSpecializes h ≫ X.presheaf.stalkSpecializes hgx
      = X.presheaf.stalkSpecializes (hgx.trans h) := TopCat.Presheaf.stalkSpecializes_comp _ _ _
  have hinj : Function.Injective (X.presheaf.stalkSpecializes (hgx.trans h)) := by
    have : (X.presheaf.stalkSpecializes (hgx.trans h)).hom
        = algebraMap (X.presheaf.stalk y) X.functionField := rfl
    rw [show (X.presheaf.stalkSpecializes (hgx.trans h) : _ → _) = algebraMap (X.presheaf.stalk y) X.functionField
      from rfl]
    exact IsFractionRing.injective _ _
  have hinj' : Function.Injective ((X.presheaf.stalkSpecializes hgx) ∘ (X.presheaf.stalkSpecializes h)) := by
    intro a b hab
    apply hinj
    show (X.presheaf.stalkSpecializes (hgx.trans h)) a = (X.presheaf.stalkSpecializes (hgx.trans h)) b
    rw [← hcomp]
    exact hab
  exact hinj'.of_comp

theorem exists_frac {G : Scheme.{u}} [IsIntegral G] (y z : G) (hy : y = genericPoint G) (h : y ⤳ z)
    (k : G.presheaf.stalk y) :
    ∃ r s : G.presheaf.stalk z, s ≠ 0 ∧ k * G.presheaf.stalkSpecializes h s = G.presheaf.stalkSpecializes h r := by
  subst hy
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (G.presheaf.stalk z)) (S := G.functionField) k
  refine ⟨r, s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
  exact hrs

theorem main {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ) [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) := by

  set R := G.presheaf.stalk (π.base γ) with hR
  set A := Γ.presheaf.stalk γ with hA
  let φ : R →+* A := (π.stalkMap γ).hom
  have hξγ : genericPoint Γ ⤳ γ := (genericPoint_spec Γ).specializes trivial

  let ι : A →+* Γ.functionField := (Γ.presheaf.stalkSpecializes hξγ).hom
  have hι : Function.Injective ι := stalkSpecializes_injective hξγ
  let sp : R →+* G.presheaf.stalk (π.base (genericPoint Γ)) :=
    (G.presheaf.stalkSpecializes (π.base.hom.map_specializes hξγ)).hom
  let ψ : G.presheaf.stalk (π.base (genericPoint Γ)) →+* Γ.functionField := (π.stalkMap (genericPoint Γ)).hom
  have hsq : ∀ r : R, ψ (sp r) = ι (φ r) := fun r =>
    Scheme.Hom.stalkSpecializes_stalkMap_apply π (genericPoint Γ) γ hξγ r
  have hψ : Function.Bijective ψ := ConcreteCategory.bijective_of_isIso (π.stalkMap (genericPoint Γ))
  have hsp : Function.Injective sp := stalkSpecializes_injective _

  have hinj : Function.Injective φ := by
    intro a b hab
    apply hsp; apply hψ.1
    rw [hsq, hsq, hab]

  have hfrac : ∀ a : A, ∃ r s : R, s ≠ 0 ∧ a * φ s = φ r := by
    intro a
    obtain ⟨k, hk⟩ := hψ.2 (ι a)
    obtain ⟨r, s, hs, hrs⟩ := exists_frac (π.base (genericPoint Γ)) (π.base γ) hgen
      (π.base.hom.map_specializes hξγ) k
    refine ⟨r, s, hs, hι ?_⟩
    rw [map_mul, ← hsq, ← hsq, ← hk]
    show ψ k * ψ (sp s) = ψ (sp r)
    rw [← map_mul]
    exact congrArg ψ hrs

  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨r, s, hs, hrs⟩ := hfrac a
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hϖ
    by_cases hr : r = 0
    · subst hr
      rw [map_zero] at hrs
      have hφs : φ ((u : R) * ϖ ^ n) ≠ 0 := fun h0 => hs (hinj (h0.trans (map_zero φ).symm))
      exact ⟨0, by rw [map_zero]; exact (mul_eq_zero.mp hrs).resolve_right hφs |>.symm⟩
    obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
    have hϖA : φ ϖ ≠ 0 := fun h0 => hϖ.ne_zero (hinj (h0.trans (map_zero φ).symm))
    rcases Nat.lt_or_ge m n with hmn | hnm
    ·
      exfalso
      have h1 : (a * φ u * φ ϖ ^ (n - m - 1)) * φ ϖ * φ ϖ ^ m = φ v * φ ϖ ^ m := by
        have : n = (n - m - 1) + 1 + m := by omega
        rw [this] at hrs
        simp only [map_mul, map_pow, pow_add, pow_one] at hrs
        simpa only [mul_assoc] using hrs
      have h2 : (a * φ u * φ ϖ ^ (n - m - 1)) * φ ϖ = φ v := mul_right_cancel₀ (pow_ne_zero m hϖA) h1
      have hunit : IsUnit (φ ϖ) := by
        have hv : IsUnit (φ v) := (Units.isUnit v).map φ
        rw [← h2] at hv
        exact isUnit_of_mul_isUnit_right hv
      exact hϖ.not_isUnit ((isUnit_map_iff φ ϖ).mp hunit)
    ·
      refine ⟨((u⁻¹ : Rˣ) : R) * v * ϖ ^ (m - n), ?_⟩
      have h1 : a * φ u * φ ϖ ^ n = φ v * φ ϖ ^ (m - n) * φ ϖ ^ n := by
        rw [mul_assoc (φ v), ← pow_add, Nat.sub_add_cancel hnm]
        simpa only [map_mul, map_pow, mul_assoc] using hrs
      have h2 : a * φ u = φ v * φ ϖ ^ (m - n) :=
        mul_right_cancel₀ (pow_ne_zero n hϖA) h1
      have hu : φ ((u⁻¹ : Rˣ) : R) * φ u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      calc φ (((u⁻¹ : Rˣ) : R) * v * ϖ ^ (m - n))
          = φ ((u⁻¹ : Rˣ) : R) * (φ v * φ ϖ ^ (m - n)) := by rw [map_mul, map_mul, map_pow, mul_assoc]
        _ = φ ((u⁻¹ : Rˣ) : R) * (a * φ u) := by rw [h2]
        _ = a * (φ ((u⁻¹ : Rˣ) : R) * φ u) := by ring
        _ = a := by rw [hu, mul_one]
  exact (ConcreteCategory.isIso_iff_bijective (π.stalkMap γ)).mpr ⟨hinj, hsurj⟩

end BirationalStalkIso

theorem solution
    {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ) (hγ : γ ≠ genericPoint Γ)
    [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) :=
  BirationalStalkIso.main π hgen hbir γ
end S_AlgebraicGeometry_Scheme_Hom_isIso_stalkMap_of_isIso_stalkMap_genericPoint
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

theorem AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_isIso_stalkMap_genericPoint
    {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ) (hγ : γ ≠ genericPoint Γ)
    [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isIso_stalkMap_of_isIso_stalkMap_genericPoint.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isIntegral_image_and_isIso_stalkMap_toImage_genericPoint

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

theorem solution
    {X P : Scheme.{u}} [IsIntegral X] (f : X ⟶ P) [IsImmersion f] [QuasiCompact f] :
    ∃ (_ : IsIntegral f.image),
      f.toImage.base (genericPoint X) = genericPoint f.image ∧
      IsIso (f.toImage.stalkMap (genericPoint X)) := by
  have hirr : IrreducibleSpace ↥f.image := by
    rw [irreducibleSpace_def]
    have h1 : IsIrreducible (Set.range ⇑f.toImage) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn
    have h2 := h1.closure
    rwa [f.toImage.denseRange.closure_range] at h2
  have hcov : ∀ U : P.affineOpens, IsReduced (f.ker.subschemeCover.openCover.X U) := by
    intro U
    have hq : _root_.IsReduced (Γ(P, (U : P.Opens)) ⧸ f.ker.ideal U) := by
      haveI : _root_.IsReduced (Γ(P, (U : P.Opens)) ⧸ RingHom.ker (f.app U).hom) :=
        isReduced_of_injective (RingHom.kerLift (f.app U).hom) (RingHom.kerLift_injective _)
      exact isReduced_of_injective (Ideal.quotEquivOfEq (f.ker_apply U))
        (Ideal.quotEquivOfEq (f.ker_apply U)).injective
    show IsReduced (Spec (.of (Γ(P, (U : P.Opens)) ⧸ f.ker.ideal U)))
    infer_instance
  have hred : IsReduced f.image :=
    @IsReduced.of_openCover f.image f.ker.subschemeCover.openCover hcov
  haveI : IsIntegral f.image := isIntegral_of_irreducibleSpace_of_isReduced f.image
  exact ⟨this, genericPoint_eq_of_isOpenImmersion f.toImage, inferInstance⟩
end S_AlgebraicGeometry_Scheme_Hom_isIntegral_image_and_isIso_stalkMap_toImage_genericPoint
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

theorem AlgebraicGeometry.Scheme.Hom.isIntegral_image_and_isIso_stalkMap_toImage_genericPoint
    {X P : Scheme.{u}} [IsIntegral X] (f : X ⟶ P) [IsImmersion f] [QuasiCompact f] :
    ∃ (_ : IsIntegral f.image),
      f.toImage.base (genericPoint X) = genericPoint f.image ∧
      IsIso (f.toImage.stalkMap (genericPoint X)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isIntegral_image_and_isIso_stalkMap_toImage_genericPoint.solution
end
section
namespace FermatProofs.ImageStalkMapIso

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GenericFibreInclusionRange

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem isOpenImmersion_sι : IsOpenImmersion (specGenericFibreInclusion R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : IsLocalization.Away ϖ K := by
    refine (isLocalization_iff (Submonoid.powers ϖ) K).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      exact isUnit_iff_ne_zero.mpr
        ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (pow_ne_zero n hϖ.ne_zero))
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨⟨a * ↑v⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
      have hbK : algebraMap R K b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb0
      rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hv]
      congr 1
      rw [mul_assoc, ← mul_assoc (↑v⁻¹ : R), Units.inv_mul, one_mul]
    · intro x y h
      exact ⟨1, by rw [IsFractionRing.injective R K h]⟩
  rw [specGenericFibreInclusion_eq]
  exact IsOpenImmersion.of_isLocalization ϖ

theorem mem_range_sι_of_ne_closedPoint (t : ↥(Spec (CommRingCat.of R)))
    (ht : t ≠ IsLocalRing.closedPoint R) : t ∈ Set.range (specGenericFibreInclusion R K).base := by
  have hbot : t.asIdeal = ⊥ := by
    by_contra hne
    apply ht
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hne)
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R K) ⊥ = t.asIdeal
  rw [hbot, Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)]

end GenericFibreInclusionRange

open GenericFibreInclusionRange in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    [IsIntegral Y₁]
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K))
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁) :
    IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η) := by
  obtain ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ := hf₁
  obtain ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ := hf₂
  haveI := he₁
  haveI := he₂
  haveI hI : IsOpenImmersion (specGenericFibreInclusion R K) := isOpenImmersion_sι K

  let p₁ := pullback.fst f₁ (specGenericFibreInclusion R K)
  let π := δ.imageι ≫ pullback.fst f₁ f₂

  have hgenpt : f₁.base (genericPoint Y₁) ≠ IsLocalRing.closedPoint R := by
    intro h

    obtain ⟨θ, hθξ, hθ⟩ := Flat.generalizingMap f₁
      (show (⟨⊥, Ideal.isPrime_bot⟩ : ↥(Spec (CommRingCat.of R))) ⤳ f₁.base ξ₁ from by
        rw [hξ₁, ← PrimeSpectrum.le_iff_specializes]; exact bot_le)
    have h1 : f₁.base (genericPoint Y₁) ⤳ f₁.base θ := (genericPoint_specializes θ).map f₁.continuous
    rw [h, hθ] at h1
    have h2 := ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).closure_eq ▸
      (specializes_iff_mem_closure.mp h1) : (⟨⊥, Ideal.isPrime_bot⟩ : ↥(Spec (CommRingCat.of R))) ∈
        ({IsLocalRing.closedPoint R} : Set _))
    have h3 := congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp h2)
    exact IsDiscreteValuationRing.not_a_field R h3.symm
  haveI : Nonempty ↥(pullback f₁ (specGenericFibreInclusion R K)) := by
    have : genericPoint Y₁ ∈ Set.range p₁.base := by
      rw [Scheme.Pullback.range_fst]
      exact mem_range_sι_of_ne_closedPoint K _ hgenpt
    obtain ⟨z, -⟩ := this
    exact ⟨z⟩
  haveI : IsIntegral (pullback f₁ (specGenericFibreInclusion R K)) := isIntegral_of_isOpenImmersion p₁
  haveI : Nonempty ↥(pullback e₁.1 e₂.1) :=
    ⟨(inv (pullback.fst e₁.1 e₂.1)).base (Classical.arbitrary _)⟩
  haveI hEint : IsIntegral (pullback e₁.1 e₂.1) := isIntegral_of_isOpenImmersion (pullback.fst e₁.1 e₂.1)

  haveI : IsLocallyNoetherian (pullback f₁ (specGenericFibreInclusion R K)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f₁ (specGenericFibreInclusion R K))
  haveI : CompactSpace ↥(pullback f₁ (specGenericFibreInclusion R K)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f₁ (specGenericFibreInclusion R K))
  haveI : IsLocallyNoetherian (pullback e₁.1 e₂.1) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst e₁.1 e₂.1)
  haveI : CompactSpace ↥(pullback e₁.1 e₂.1) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst e₁.1 e₂.1)
  haveI : IsNoetherian (pullback e₁.1 e₂.1) := {}
  haveI : IsLocallyNoetherian (pullback f₁ f₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f₁ f₂ ≫ f₁)
  haveI : QuasiCompact δ := inferInstance

  have hcond : pullback.fst e₁.1 e₂.1 ≫ (p₁ ≫ f₁) =
      (pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) ≫ f₂ := by
    rw [← Category.assoc, ← hδ₁, ← hδ₂, Category.assoc, Category.assoc, pullback.condition]
  let δK : pullback e₁.1 e₂.1 ⟶ pullback (p₁ ≫ f₁) f₂ :=
    pullback.lift (pullback.fst e₁.1 e₂.1) (pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ _) hcond
  let u : pullback (p₁ ≫ f₁) f₂ ⟶ pullback f₁ f₂ :=
    pullback.map _ _ _ _ p₁ (𝟙 _) (𝟙 _) (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])
  have hδKu : δK ≫ u = δ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hδ₁]
      change δK ≫ pullback.map _ _ _ _ p₁ (𝟙 _) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂ = _
      rw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, hδ₂]
      change δK ≫ pullback.map _ _ _ _ p₁ (𝟙 _) (𝟙 _) _ _ ≫ pullback.snd f₁ f₂ = _
      rw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.comp_id]
  haveI : IsClosedImmersion δK := by
    haveI : IsClosedImmersion (δK ≫ pullback.fst (p₁ ≫ f₁) f₂) := by
      rw [pullback.lift_fst]; infer_instance
    exact IsClosedImmersion.of_comp δK (pullback.fst (p₁ ≫ f₁) f₂)
  haveI : IsOpenImmersion u := by dsimp only [u]; infer_instance
  haveI : IsImmersion δ := by rw [← hδKu]; infer_instance

  obtain ⟨hDint, hτgen, hτiso⟩ :=
    AlgebraicGeometry.Scheme.Hom.isIntegral_image_and_isIso_stalkMap_toImage_genericPoint δ
  haveI := hDint

  have hj : δ.toImage ≫ π = pullback.fst e₁.1 e₂.1 ≫ p₁ := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hδ₁]
  haveI hjo : IsOpenImmersion (δ.toImage ≫ π) := by rw [hj]; infer_instance
  have hgen : π.base (genericPoint δ.image) = genericPoint Y₁ := by
    rw [← hτgen, ← Scheme.Hom.comp_apply]

    have himg := (genericPoint_spec ↥(pullback e₁.1 e₂.1)).image (δ.toImage ≫ π).continuous
    rw [Set.image_univ] at himg
    have hdense : closure (Set.range (δ.toImage ≫ π).base) = Set.univ :=
      ((δ.toImage ≫ π).isOpenEmbedding.isOpen_range.dense
        (Set.range_nonempty _)).closure_eq
    rw [hdense] at himg
    exact himg.eq (genericPoint_spec Y₁)
  have hbir : IsIso (π.stalkMap (genericPoint δ.image)) := by
    rw [← hτgen]
    have hso : IsIso ((δ.toImage ≫ π).stalkMap (genericPoint ↥(pullback e₁.1 e₂.1))) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp hjo).2 (genericPoint ↥(pullback e₁.1 e₂.1))
    haveI := hτiso
    have hc := Scheme.Hom.stalkMap_comp δ.toImage π (genericPoint ↥(pullback e₁.1 e₂.1))
    haveI : IsIso (π.stalkMap (δ.toImage.base (genericPoint ↥(pullback e₁.1 e₂.1))) ≫
        δ.toImage.stalkMap (genericPoint ↥(pullback e₁.1 e₂.1))) := by
      rw [← hc]; exact hso
    exact IsIso.of_isIso_comp_right (π.stalkMap (δ.toImage.base (genericPoint ↥(pullback e₁.1 e₂.1))))
      (δ.toImage.stalkMap (genericPoint ↥(pullback e₁.1 e₂.1)))

  have hηne : η ≠ genericPoint δ.image := by
    intro h
    apply hgenpt
    rw [← hgen, ← h]
    change f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base η)) = _
    rw [hη₁, hξ₁]
  have hπη : π.base η = ξ₁ := by
    change (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁; exact hη₁
  obtain ⟨_, hdvr⟩ := AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R f₁ (π.base η)
    (by rw [hπη]; exact hξ₁)
    (by
      intro y hy hyk
      rw [hπη] at hy ⊢
      exact (hy.antisymm (hξ₁gen y hyk)).eq)
  haveI := hdvr
  exact AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_isIso_stalkMap_genericPoint π hgen hbir η hηne
end ImageStalkMapIso
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.isIso_stalkMap_imageInc_fst_of_fst_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    [IsIntegral Y₁]
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K))
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁) :
    IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η) := by p2m_exact_reverting @_root_.FermatProofs.ImageStalkMapIso.solution
end
section
namespace FermatProofs.ExtensionOfStalkIso

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace Ext29

theorem isLocalizationAway_of_irreducible {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ K := by
  have h := IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers ϖ) (S := K) (nonZeroDivisors R)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)) (by
      intro n hn
      obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero hn) hϖ
      exact ⟨ϖ ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩, ↑u⁻¹,
        (by rw [mul_comm (↑u : R), mul_assoc, Units.mul_inv, mul_one] : ↑u * ϖ ^ k * ↑u⁻¹ = ϖ ^ k).symm⟩)
  exact h.mpr inferInstance

theorem isOpenImmersion_specGenericFibreInclusion {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsOpenImmersion (specGenericFibreInclusion R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI := isLocalizationAway_of_irreducible K hϖ
  rw [specGenericFibreInclusion_eq]
  exact IsOpenImmersion.of_isLocalization ϖ

theorem specGenericFibreInclusion_apply_ne_closedPoint {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (s : ↥(Spec (CommRingCat.of K))) :
    (specGenericFibreInclusion R K).base s ≠ IsLocalRing.closedPoint R := by
  intro h
  have h' := congrArg PrimeSpectrum.asIdeal h
  have hs : s.asIdeal = ⊥ := @Ideal.eq_bot_of_prime K _ s.asIdeal s.isPrime
  refine IsDiscreteValuationRing.not_a_field R ?_
  change (IsLocalRing.closedPoint R).asIdeal = ⊥
  rw [← h']
  change Ideal.comap (algebraMap R K) s.asIdeal = ⊥
  rw [hs, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]

end Ext29

open Ext29

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K))
    (hopen : IsOpenImmersion δ.toImage)
    (hlocus : Set.range δ.toImage.base =
      {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R})
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁)
    (hiso : IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η)) :
    ∃ (U : Y₁.Opens) (_ : ξ₁ ∈ U) (u : SchemeHomOver (U.ι ≫ f₁) f₂),
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 =
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1 := by
  obtain ⟨_, _, hlft₁, _⟩ := hf₁
  obtain ⟨_, _, hlft₂, _⟩ := hf₂
  haveI := hlft₁; haveI := hlft₂; haveI := hiso
  haveI : IsOpenImmersion (specGenericFibreInclusion R K) := isOpenImmersion_specGenericFibreInclusion K
  set p₁ := pullback.fst f₁ f₂ with hp₁
  set p₂ := pullback.snd f₁ f₂ with hp₂
  set F := δ.imageι ≫ p₁ with hF
  haveI : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  haveI : LocallyOfFiniteType F := by rw [hF]; infer_instance

  obtain ⟨W, hηW, hWimm⟩ :=
    AlgebraicGeometry.exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType F η
  haveI := hWimm
  set j := W.ι ≫ F with hj

  have hover : (j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂) ≫ f₂ = j.opensRange.ι ≫ f₁ := by
    rw [Category.assoc, Category.assoc, Category.assoc, hp₂, ← pullback.condition, ← hp₁,
      ← Category.assoc δ.imageι, ← hF, ← Category.assoc W.ι, ← hj, ← Category.assoc,
      Scheme.Hom.isoOpensRange_inv_comp]
  have hover' : j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂ ≫ f₂ = j.opensRange.ι ≫ f₁ := by
    simpa only [Category.assoc] using hover
  have hjU : j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₁ = j.opensRange.ι := by
    rw [← hF, ← hj, Scheme.Hom.isoOpensRange_inv_comp]
  refine ⟨j.opensRange, ⟨⟨η, hηW⟩, ?_⟩, ⟨j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂, hover⟩, ?_⟩
  · show (W.ι ≫ δ.imageι ≫ p₁).base ⟨η, hηW⟩ = ξ₁
    exact hη₁

  set θ : pullback (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ⟶ δ.image :=
    pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ j.isoOpensRange.inv ≫ W.ι with hθ
  have hθF : θ ≫ δ.imageι ≫ p₁ = pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ j.opensRange.ι := by
    rw [hθ]; simp only [Category.assoc]; rw [hjU]
  have hθrange : Set.range θ.base ⊆ Set.range δ.toImage.base := by
    rintro _ ⟨q, rfl⟩
    rw [hlocus]
    show f₁.base (p₁.base (δ.imageι.base (θ.base q))) ≠ IsLocalRing.closedPoint R
    have hq : f₁.base (p₁.base (δ.imageι.base (θ.base q))) =
        (specGenericFibreInclusion R K).base ((pullback.snd (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K)).base q) := by
      change (θ ≫ δ.imageι ≫ p₁ ≫ f₁).base q = (pullback.snd (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ (specGenericFibreInclusion R K)).base q
      rw [reassoc_of% hθF, pullback.condition]
    rw [hq]
    exact specGenericFibreInclusion_apply_ne_closedPoint K _
  set θ' := IsOpenImmersion.lift δ.toImage θ hθrange with hθ'
  have hθ'τ : θ' ≫ δ.toImage = θ := IsOpenImmersion.lift_fac _ _ _
  have hθ'δ : θ' ≫ δ = θ ≫ δ.imageι := by
    rw [← hθ'τ, Category.assoc, Scheme.Hom.toImage_imageι]
  have hA : θ' ≫ pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K) =
      pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ j.opensRange.ι := by
    rw [← hδ₁, ← Category.assoc, hθ'δ, Category.assoc, hθF]
  have hB : θ' ≫ pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K) =
      pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ (j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂) := by
    rw [← hδ₂, ← Category.assoc, hθ'δ, hθ]; simp only [Category.assoc]
  have E1 : (genericFibreRestrict R K f₁ (j.opensRange.ι ≫ f₁) ⟨j.opensRange.ι, rfl⟩).1 =
      θ' ≫ pullback.fst e₁.1 e₂.1 := by
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, hA]
    · rw [genericFibreRestrict_coe_comp_snd, ← cancel_mono (specGenericFibreInclusion R K)]
      simp only [Category.assoc]
      rw [← pullback.condition, ← pullback.condition, reassoc_of% hA]
  have E2 : (genericFibreRestrict R K f₂ (j.opensRange.ι ≫ f₁)
      ⟨j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂, hover⟩).1 = θ' ≫ pullback.snd e₁.1 e₂.1 := by
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, hB]
    · rw [genericFibreRestrict_coe_comp_snd, ← cancel_mono (specGenericFibreInclusion R K)]
      simp only [Category.assoc]
      rw [← pullback.condition, ← pullback.condition, reassoc_of% hB, hover']
  rw [E1, E2, Category.assoc, Category.assoc, pullback.condition]
end ExtensionOfStalkIso
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType NeronModelInfra"

universe u

theorem NeronModelInfra.exists_nhds_extension_of_isIso_stalkMap_imageInc_fst
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K))
    (hopen : IsOpenImmersion δ.toImage)
    (hlocus : Set.range δ.toImage.base =
      {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R})
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁)
    (hiso : IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η)) :
    ∃ (U : Y₁.Opens) (_ : ξ₁ ∈ U) (u : SchemeHomOver (U.ι ≫ f₁) f₂),
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 =
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1 := by p2m_exact_reverting @_root_.FermatProofs.ExtensionOfStalkIso.solution
end
section
namespace FermatProofs.ClosureAvoidanceOfIntegral
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    [IsIntegral Y₁]
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by
  intro hmem
  obtain ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ := hf₁
  obtain ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ := hf₂

  haveI : IsLocallyNoetherian (pullback f₁ f₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f₁ f₂ ≫ f₁)
  haveI : CompactSpace ↥(pullback f₁ f₂) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₁ f₂ ≫ f₁)
  haveI : IsNoetherian (pullback f₁ f₂) := {}
  haveI : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  haveI : CompactSpace ↥Y₁ := QuasiCompact.compactSpace_of_compactSpace f₁

  set Z : Set ↥(pullback f₁ f₂) := closure (Set.range δ.base) ∩
    {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R} with hZdef
  have hZclosed : IsClosed Z := isClosed_closure.inter
    ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage
      (f₁.continuous.comp (pullback.fst f₁ f₂).continuous))
  have hZc : IsConstructible Z :=
    isConstructible_compl.mp
      ((TopologicalSpace.NoetherianSpace.isCompact Zᶜ).isConstructible hZclosed.isOpen_compl)

  obtain ⟨η₀, ⟨hη₀, hη₀k⟩, hη₀₁⟩ :=
    AlgebraicGeometry.mem_image_of_mem_closure_image_of_forall_specializes (pullback.fst f₁ f₂) hZc hmem
      (fun q hq => hξ₁gen _ hq.2)

  obtain ⟨hopen, hlocus, hsupp⟩ :=
    NeronModelInfra.isOpenImmersion_toImage_and_range_toImage_and_range_imageInc_of_genericFibre
      K gK f₁ f₂ ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ e₁ he₁ e₂ he₂ δ hδ₁ hδ₂
  have hη₀' : η₀ ∈ Set.range δ.imageι.base := by rw [hsupp]; exact hη₀
  obtain ⟨η, rfl⟩ := hη₀'

  have hiso := NeronModelInfra.isIso_stalkMap_imageInc_fst_of_fst_eq K gK f₁ f₂ ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩
    ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ e₁ he₁ e₂ he₂ ξ₁ hξ₁ hξ₁gen δ hδ₁ hδ₂ η hη₀₁

  obtain ⟨U, hU, u, hu⟩ :=
    NeronModelInfra.exists_nhds_extension_of_isIso_stalkMap_imageInc_fst K gK f₁ f₂ ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩
      ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ e₁ he₁ e₂ he₂ ξ₁ hξ₁ δ hδ₁ hδ₂ hopen hlocus η hη₀₁ hiso
  exact hne U hU u hu
end ClosureAvoidanceOfIntegral
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType NeronModelInfra"

universe u

theorem NeronModelInfra.not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension_of_isIntegral
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    [IsIntegral Y₁]
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by p2m_exact_reverting @_root_.FermatProofs.ClosureAvoidanceOfIntegral.solution
end
section
namespace FermatProofs.ClosureAvoidanceOfNoExtension
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology

universe u

namespace GenericFibreRestrictComp

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))

theorem genericFibreRestrict_comp {A B C : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of R)}
    {b : B ⟶ Spec (CommRingCat.of R)} {c : C ⟶ Spec (CommRingCat.of R)}
    (φ : SchemeHomOver a b) (ψ : SchemeHomOver b c) :
    (genericFibreRestrict R K c a (schemeHomOverComp φ ψ)).1 =
      (genericFibreRestrict R K b a φ).1 ≫ (genericFibreRestrict R K c b ψ).1 := by
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, genericFibreRestrict_coe_comp_fst,
      ← Category.assoc, genericFibreRestrict_coe_comp_fst, Category.assoc]
    rfl
  · rw [genericFibreRestrict_coe_comp_snd, Category.assoc, genericFibreRestrict_coe_comp_snd,
      genericFibreRestrict_coe_comp_snd]

theorem genericFibreRestrict_congr {A B : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of R)}
    {b : B ⟶ Spec (CommRingCat.of R)} (φ ψ : SchemeHomOver a b) (h : φ.1 = ψ.1) :
    (genericFibreRestrict R K b a φ).1 = (genericFibreRestrict R K b a ψ).1 := by
  have : φ = ψ := Subtype.ext h
  subst this
  rfl

end GenericFibreRestrictComp

open GenericFibreRestrictComp in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsIso e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by
  intro hmem
  obtain ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ := hf₁
  haveI := he₁
  haveI := he₂

  haveI : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  haveI : CompactSpace ↥Y₁ := QuasiCompact.compactSpace_of_compactSpace f₁
  haveI : IsNoetherian Y₁ := {}
  have hdom : ∀ x : ↥Y₁, IsDomain (Y₁.presheaf.stalk x) := fun x =>
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R f₁ x).1
  obtain ⟨hUopen, -⟩ := AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk hdom ξ₁
  let U₁ : Y₁.Opens := ⟨irreducibleComponent ξ₁, hUopen⟩
  have hξU : ξ₁ ∈ U₁ := mem_irreducibleComponent
  haveI : IsReduced Y₁ := by
    haveI : ∀ x : ↥Y₁, _root_.IsReduced (Y₁.presheaf.stalk x) := fun x => inferInstance
    exact isReduced_of_isReduced_stalk Y₁
  haveI : IrreducibleSpace ↥(U₁ : Scheme.{u}) :=
    Subtype.irreducibleSpace (isIrreducible_irreducibleComponent (x := ξ₁))
  haveI : IsIntegral (U₁ : Scheme.{u}) := isIntegral_of_irreducibleSpace_of_isReduced _

  let f₁' : (U₁ : Scheme.{u}) ⟶ Spec (CommRingCat.of R) := U₁.ι ≫ f₁
  have hf₁' : Smooth f₁' ∧ IsSeparated f₁' ∧ LocallyOfFiniteType f₁' ∧ QuasiCompact f₁' := by
    haveI : TopologicalSpace.NoetherianSpace ↥(U₁ : Scheme.{u}) :=
      (inferInstance : TopologicalSpace.NoetherianSpace (U₁ : Set ↥Y₁))
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  let ρ : SchemeHomOver f₁' f₁ := ⟨U₁.ι, rfl⟩
  let r := (genericFibreRestrict R K f₁ f₁' ρ).1
  have hr : r ≫ pullback.fst f₁ (specGenericFibreInclusion R K) =
      pullback.fst f₁' (specGenericFibreInclusion R K) ≫ U₁.ι :=
    genericFibreRestrict_coe_comp_fst f₁ f₁' ρ
  haveI hI : IsOpenImmersion (specGenericFibreInclusion R K) := by

    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    haveI : IsLocalization.Away ϖ K := by
      refine (isLocalization_iff (Submonoid.powers ϖ) K).mpr ⟨?_, ?_, ?_⟩
      · rintro ⟨y, n, rfl⟩
        exact isUnit_iff_ne_zero.mpr
          ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (pow_ne_zero n hϖ.ne_zero))
      · intro z
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
        have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
        refine ⟨⟨a * ↑v⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
        have hbK : algebraMap R K b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb0
        rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hv]
        congr 1
        rw [mul_assoc, ← mul_assoc (↑v⁻¹ : R), Units.inv_mul, one_mul]
      · intro x y h
        exact ⟨1, by rw [IsFractionRing.injective R K h]⟩
    rw [specGenericFibreInclusion_eq]
    exact IsOpenImmersion.of_isLocalization ϖ
  haveI hro : IsOpenImmersion r := by
    haveI : IsOpenImmersion (r ≫ pullback.fst f₁ (specGenericFibreInclusion R K)) := by
      rw [hr]; infer_instance
    exact IsOpenImmersion.of_comp _ (pullback.fst f₁ (specGenericFibreInclusion R K))
  let e₁' : SchemeHomOver (pullback.snd f₁' (specGenericFibreInclusion R K)) gK :=
    schemeHomOverComp (genericFibreRestrict R K f₁ f₁' ρ) e₁
  have he₁' : IsOpenImmersion e₁'.1 := by
    change IsOpenImmersion (r ≫ e₁.1); infer_instance
  let ξ₁' : ↥(U₁ : Scheme.{u}) := ⟨ξ₁, hξU⟩
  have hξ₁' : f₁'.base ξ₁' = IsLocalRing.closedPoint R := by
    change f₁.base (U₁.ι.base ξ₁') = _
    rw [Scheme.Opens.ι_apply]; exact hξ₁
  have hξ₁gen' : ∀ y : ↥(U₁ : Scheme.{u}), f₁'.base y = IsLocalRing.closedPoint R → ξ₁' ⤳ y := by
    intro y hy
    exact (U₁.ι.isOpenEmbedding.isEmbedding.toIsInducing.specializes_iff).mp (hξ₁gen y.1 hy)

  have hcond : (pullback.fst e₁'.1 e₂.1 ≫ pullback.fst f₁' (specGenericFibreInclusion R K)) ≫ f₁' =
      (pullback.snd e₁'.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) ≫ f₂ := by
    have hi : pullback.fst e₁'.1 e₂.1 ≫ pullback.snd f₁' (specGenericFibreInclusion R K) =
        (pullback.fst e₁'.1 e₂.1 ≫ e₁'.1) ≫ gK := by rw [Category.assoc, e₁'.2]
    have hj : pullback.snd e₁'.1 e₂.1 ≫ pullback.snd f₂ (specGenericFibreInclusion R K) =
        (pullback.snd e₁'.1 e₂.1 ≫ e₂.1) ≫ gK := by rw [Category.assoc, e₂.2]
    rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, ← Category.assoc,
      ← Category.assoc, hi, hj, pullback.condition]
  let δ' : pullback e₁'.1 e₂.1 ⟶ pullback f₁' f₂ :=
    pullback.lift (pullback.fst e₁'.1 e₂.1 ≫ pullback.fst f₁' (specGenericFibreInclusion R K))
      (pullback.snd e₁'.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) hcond
  have hδ'₁ : δ' ≫ pullback.fst f₁' f₂ = pullback.fst e₁'.1 e₂.1 ≫ pullback.fst f₁' _ := pullback.lift_fst _ _ _
  have hδ'₂ : δ' ≫ pullback.snd f₁' f₂ = pullback.snd e₁'.1 e₂.1 ≫ pullback.fst f₂ _ := pullback.lift_snd _ _ _

  let m : pullback f₁' f₂ ⟶ pullback f₁ f₂ :=
    pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) rfl (by rw [Category.comp_id, Category.id_comp])
  let s : pullback e₁'.1 e₂.1 ⟶ pullback e₁.1 e₂.1 :=
    pullback.map _ _ _ _ r (𝟙 _) (𝟙 XK) (by rw [Category.comp_id]; rfl) (by rw [Category.comp_id, Category.id_comp])
  have hsm : δ' ≫ m = s ≫ δ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hδ₁]
      change δ' ≫ pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂ =
        pullback.map _ _ _ _ r (𝟙 _) (𝟙 XK) _ _ ≫ pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ _
      rw [pullback.lift_fst, ← Category.assoc, hδ'₁, ← Category.assoc, pullback.lift_fst, Category.assoc,
        Category.assoc, hr]
    · rw [Category.assoc, Category.assoc, hδ₂]
      change δ' ≫ pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.snd f₁ f₂ =
        pullback.map _ _ _ _ r (𝟙 _) (𝟙 XK) _ _ ≫ pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ _
      rw [pullback.lift_snd, ← Category.assoc, hδ'₂, ← Category.assoc, pullback.lift_snd]
      simp only [Category.comp_id]

  have hne' : ∀ (U' : (U₁ : Scheme.{u}).Opens), ξ₁' ∈ U' → ∀ u' : SchemeHomOver (U'.ι ≫ f₁') f₂,
      (genericFibreRestrict R K f₂ (U'.ι ≫ f₁') u').1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁' (U'.ι ≫ f₁') ⟨U'.ι, rfl⟩).1 ≫ e₁'.1 := by
    intro U' hU' u' heq'
    let U : Y₁.Opens := U₁.ι ''ᵁ U'
    have hU : ξ₁ ∈ U := ⟨ξ₁', hU', rfl⟩
    let ε := U₁.ι.isoImage U'
    let u : SchemeHomOver (U.ι ≫ f₁) f₂ := ⟨ε.inv ≫ u'.1, by
      rw [Category.assoc, u'.2, ← Category.assoc, ← Category.assoc]
      change (ε.inv ≫ U'.ι ≫ U₁.ι) ≫ f₁ = _
      rw [Scheme.Hom.isoImage_inv_ι]⟩
    let κ : SchemeHomOver (U.ι ≫ f₁) (U'.ι ≫ f₁') := ⟨ε.inv, by
      change ε.inv ≫ U'.ι ≫ U₁.ι ≫ f₁ = _
      rw [← Category.assoc U'.ι, ← Category.assoc, Scheme.Hom.isoImage_inv_ι]⟩
    apply hne U hU u
    have h1 : (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 =
        (genericFibreRestrict R K (U'.ι ≫ f₁') (U.ι ≫ f₁) κ).1 ≫
          (genericFibreRestrict R K f₂ (U'.ι ≫ f₁') u').1 := by
      rw [← genericFibreRestrict_comp]
      rfl
    have h2 : (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 =
        (genericFibreRestrict R K (U'.ι ≫ f₁') (U.ι ≫ f₁) κ).1 ≫
          (genericFibreRestrict R K f₁' (U'.ι ≫ f₁') ⟨U'.ι, rfl⟩).1 ≫
            (genericFibreRestrict R K f₁ f₁' ρ).1 := by
      have h2' : (genericFibreRestrict R K (U'.ι ≫ f₁') (U.ι ≫ f₁) κ).1 ≫
          (genericFibreRestrict R K f₁' (U'.ι ≫ f₁') ⟨U'.ι, rfl⟩).1 ≫
            (genericFibreRestrict R K f₁ f₁' ρ).1 =
          (genericFibreRestrict R K f₁ (U.ι ≫ f₁)
            (schemeHomOverComp κ (schemeHomOverComp (⟨U'.ι, rfl⟩ : SchemeHomOver (U'.ι ≫ f₁') f₁') ρ))).1 := by
        rw [genericFibreRestrict_comp, genericFibreRestrict_comp]
      rw [h2']
      exact genericFibreRestrict_congr K _ _ (Scheme.Hom.isoImage_inv_ι U₁.ι U').symm
    rw [h1, h2, Category.assoc, heq', Category.assoc, Category.assoc]
    rfl

  have key := NeronModelInfra.not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension_of_isIntegral
    K gK f₁' f₂ hf₁' hf₂ e₁' he₁' e₂ he₂ ξ₁' hξ₁' hξ₁gen' hne' δ' hδ'₁ hδ'₂
  apply key

  haveI : IsOpenImmersion m := by dsimp only [m]; infer_instance
  have hrm : Set.range m.base = (pullback.fst f₁ f₂).base ⁻¹' (U₁ : Set ↥Y₁) := by
    have := Scheme.Pullback.range_map f₁' f₂ f₁ f₂ U₁.ι (𝟙 Y₂) (𝟙 _) rfl
      (by rw [Category.comp_id, Category.id_comp])
    rw [Scheme.Opens.range_ι] at this
    change Set.range m.base = _ at this
    rw [this]
    ext q; constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, ⟨(pullback.snd f₁ f₂).base q, rfl⟩⟩
  have hrr : Set.range r.base =
      (pullback.fst f₁ (specGenericFibreInclusion R K)).base ⁻¹' (U₁ : Set ↥Y₁) := by
    apply le_antisymm
    · rintro _ ⟨z', rfl⟩
      show (pullback.fst f₁ (specGenericFibreInclusion R K)).base (r.base z') ∈ (U₁ : Set ↥Y₁)
      rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply]
      exact (pullback.fst f₁' (specGenericFibreInclusion R K) z').2
    · intro z hz
      obtain ⟨v, hv⟩ : (pullback.fst f₁ (specGenericFibreInclusion R K)).base z ∈ Set.range U₁.ι.base := by
        rw [Scheme.Opens.range_ι]; exact hz
      have hv' : v ∈ Set.range (pullback.fst f₁' (specGenericFibreInclusion R K)).base := by
        rw [Scheme.Pullback.range_fst]
        refine ⟨(pullback.snd f₁ (specGenericFibreInclusion R K)).base z, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
        show f₁.base ((pullback.fst f₁ (specGenericFibreInclusion R K)).base z) = (U₁.ι ≫ f₁).base v
        rw [Scheme.Hom.comp_apply, hv]
      obtain ⟨z', hz'⟩ := hv'
      refine ⟨z', (pullback.fst f₁ (specGenericFibreInclusion R K)).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply, hz', hv]
  have hmδ : m.base ⁻¹' Set.range δ.base = Set.range δ'.base := by
    apply le_antisymm
    · rintro q' ⟨x, hx⟩
      have hxs : x ∈ Set.range s.base := by
        have := Scheme.Pullback.range_map e₁'.1 e₂.1 e₁.1 e₂.1 r (𝟙 _) (𝟙 XK)
          (by rw [Category.comp_id]; rfl) (by rw [Category.comp_id, Category.id_comp])
        change Set.range s.base = _ at this
        rw [this]
        refine ⟨?_, ⟨(pullback.snd e₁.1 e₂.1).base x, rfl⟩⟩
        show (pullback.fst e₁.1 e₂.1).base x ∈ Set.range r.base
        rw [hrr]
        show (pullback.fst f₁ (specGenericFibreInclusion R K)).base ((pullback.fst e₁.1 e₂.1).base x) ∈ (U₁ : Set ↥Y₁)
        rw [← Scheme.Hom.comp_apply, ← hδ₁, Scheme.Hom.comp_apply, hx]
        exact (show m.base q' ∈ Set.range m.base from ⟨q', rfl⟩) |> fun h => by rw [hrm] at h; exact h
      obtain ⟨x', rfl⟩ := hxs
      refine ⟨x', m.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hsm, Scheme.Hom.comp_apply, hx]
    · rintro _ ⟨x', rfl⟩
      refine ⟨s.base x', ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hsm, Scheme.Hom.comp_apply]
  have hmcl : m.base ⁻¹' closure (Set.range δ.base) = closure (Set.range δ'.base) := by
    rw [m.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage m.continuous, hmδ]

  set A : Set ↥Y₁ := (pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩ {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})
    with hA
  set A' : Set ↥(U₁ : Scheme.{u}) := (pullback.fst f₁' f₂).base ''
      (closure (Set.range δ'.base) ∩ {q | f₁'.base ((pullback.fst f₁' f₂).base q) = IsLocalRing.closedPoint R})
    with hA'
  have hAA' : (U₁ : Set ↥Y₁) ∩ A ⊆ U₁.ι.base '' A' := by
    rintro y ⟨hyU, ⟨q, ⟨hq, hqk⟩, rfl⟩⟩
    have hqm : q ∈ Set.range m.base := by rw [hrm]; exact hyU
    obtain ⟨q', rfl⟩ := hqm
    refine ⟨(pullback.fst f₁' f₂).base q', ⟨q', ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [← hmcl]; exact hq
    · change f₁.base (U₁.ι.base ((pullback.fst f₁' f₂).base q')) = _
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      change ((pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂) ≫ f₁) q' = _ at hqk
      rwa [pullback.lift_fst, Category.assoc] at hqk
    · symm
      rw [← Scheme.Hom.comp_apply]
      change (pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂) q' = _
      rw [pullback.lift_fst, Scheme.Hom.comp_apply]
  have h1 : ξ₁ ∈ closure ((U₁ : Set ↥Y₁) ∩ A) := U₁.2.inter_closure ⟨hξU, hmem⟩
  have h2 : ξ₁ ∈ closure (U₁.ι.base '' A') := closure_mono hAA' h1
  have h3 : ξ₁' ∈ U₁.ι.base ⁻¹' closure (U₁.ι.base '' A') := h2
  rwa [← U₁.ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image] at h3
end ClosureAvoidanceOfNoExtension
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType open NeronModelInfra

universe u

theorem NeronModelInfra.not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsIso e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by p2m_exact_reverting @_root_.FermatProofs.ClosureAvoidanceOfNoExtension.solution
end
section
namespace FermatProofs.ClosedImmersionOfInequivalent
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace ShrinkClosedImmersion

section DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem isOpenImmersion_sι : IsOpenImmersion (specGenericFibreInclusion R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : IsLocalization.Away ϖ K := by
    refine (isLocalization_iff (Submonoid.powers ϖ) K).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      exact isUnit_iff_ne_zero.mpr
        ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (pow_ne_zero n hϖ.ne_zero))
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨⟨a * ↑v⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
      have hbK : algebraMap R K b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb0
      rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hv]
      congr 1
      rw [mul_assoc, ← mul_assoc (↑v⁻¹ : R), Units.inv_mul, one_mul]
    · intro x y h
      exact ⟨1, by rw [IsFractionRing.injective R K h]⟩
  rw [specGenericFibreInclusion_eq]
  exact IsOpenImmersion.of_isLocalization ϖ

theorem sι_ne_closedPoint (t : ↥(Spec (CommRingCat.of K))) :
    (specGenericFibreInclusion R K).base t ≠ IsLocalRing.closedPoint R := by
  intro h
  have h1 : (IsLocalRing.closedPoint R).asIdeal = Ideal.comap (algebraMap R K) t.asIdeal := by
    rw [← h]; rfl
  have ht : t.asIdeal = ⊥ := Ideal.eq_bot_of_prime t.asIdeal
  rw [ht, Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)] at h1
  exact IsDiscreteValuationRing.not_a_field R h1

theorem mem_range_sι_of_ne_closedPoint (t : ↥(Spec (CommRingCat.of R)))
    (ht : t ≠ IsLocalRing.closedPoint R) : t ∈ Set.range (specGenericFibreInclusion R K).base := by
  have hbot : t.asIdeal = ⊥ := by
    by_contra hne
    apply ht
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hne)
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R K) ⊥ = t.asIdeal
  rw [hbot, Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)]

end DVR

section Pair

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {ι : Type u} (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
  (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK)

theorem cond (i j : ι) :
    (pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K)) ≫ f i =
      (pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K)) ≫ f j := by
  have hi : pullback.fst (e i).1 (e j).1 ≫ pullback.snd (f i) (specGenericFibreInclusion R K) =
      (pullback.fst (e i).1 (e j).1 ≫ (e i).1) ≫ gK := by rw [Category.assoc, (e i).2]
  have hj : pullback.snd (e i).1 (e j).1 ≫ pullback.snd (f j) (specGenericFibreInclusion R K) =
      (pullback.snd (e i).1 (e j).1 ≫ (e j).1) ≫ gK := by rw [Category.assoc, (e j).2]
  rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, ← Category.assoc,
    ← Category.assoc, hi, hj, pullback.condition]

noncomputable def δ₀ (i j : ι) : pullback (e i).1 (e j).1 ⟶ pullback (f i) (f j) :=
  pullback.lift (pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K))
    (pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K)) (cond K gK Y f e i j)

@[scoped simp] theorem δ₀_fst (i j : ι) : δ₀ K gK Y f e i j ≫ pullback.fst (f i) (f j) =
    pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K) := pullback.lift_fst _ _ _

@[scoped simp] theorem δ₀_snd (i j : ι) : δ₀ K gK Y f e i j ≫ pullback.snd (f i) (f j) =
    pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K) := pullback.lift_snd _ _ _

noncomputable def u (i j : ι) :
    pullback (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j) ⟶ pullback (f i) (f j) :=
  pullback.map _ _ _ _ (pullback.fst (f i) (specGenericFibreInclusion R K)) (𝟙 _) (𝟙 _)
    (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])

noncomputable def δK (i j : ι) :
    pullback (e i).1 (e j).1 ⟶ pullback (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j) :=
  pullback.lift (pullback.fst (e i).1 (e j).1)
    (pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K))
    (by rw [← Category.assoc]; exact cond K gK Y f e i j)

theorem δK_u (i j : ι) : δK K gK Y f e i j ≫ u K Y f i j = δ₀ K gK Y f e i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, u, pullback.lift_fst, ← Category.assoc, δK, pullback.lift_fst, δ₀_fst]
  · rw [Category.assoc, u, pullback.lift_snd, ← Category.assoc, δK, pullback.lift_snd, δ₀_snd,
      Category.comp_id]

end Pair

end ShrinkClosedImmersion
p2m_reactivate "FermatProofs.ClosedImmersionOfInequivalent.ShrinkClosedImmersion"

open ShrinkClosedImmersion in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).1 ≫ (e j).1 ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).1 ≫ (e i).1) :
    ∃ V : ∀ i, (Y i).Opens,
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1) ∧
      ∀ i j, i ≠ j →
        ∀ δ : pullback
              (schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i)).1
              (schemeHomOverComp (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩) (e j)).1 ⟶
            pullback ((V i).ι ≫ f i) ((V j).ι ≫ f j),
          δ ≫ pullback.fst ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.fst _ _ ≫ pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K) →
          δ ≫ pullback.snd ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.snd _ _ ≫ pullback.fst ((V j).ι ≫ f j) (specGenericFibreInclusion R K) →
          IsClosedImmersion δ := by
  classical
  haveI hI : IsOpenImmersion (specGenericFibreInclusion R K) := isOpenImmersion_sι K

  let B : ∀ i j : ι, Set ↥(Y i) := fun i j =>
    closure ((pullback.fst (f i) (f j)).base ''
      (closure (Set.range (δ₀ K gK Y f e i j).base) ∩
        {q | (f i).base ((pullback.fst (f i) (f j)).base q) = IsLocalRing.closedPoint R}))
  have hBspec : ∀ i j, B i j ⊆ {y | (f i).base y = IsLocalRing.closedPoint R} := by
    intro i j
    refine closure_minimal ?_ ?_
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩; exact hq
    · exact (IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage (f i).continuous
  have hBξ : ∀ i j, i ≠ j → ξ i ∉ B i j := fun i j hij =>
    NeronModelInfra.not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension
      K gK (f i) (f j) (hf i) (hf j) (e i) (he i) (e j) (he j) (ξ i) (hξ i) (hξgen i) (hne i j hij)
      (δ₀ K gK Y f e i j) (δ₀_fst K gK Y f e i j) (δ₀_snd K gK Y f e i j)
  let S : ∀ i, Set ↥(Y i) := fun i => ⋃ j : {j // j ≠ i}, B i j.1
  have hS : ∀ i, IsClosed (S i) := fun i => isClosed_iUnion_of_finite fun _ => isClosed_closure
  let V : ∀ i, (Y i).Opens := fun i => ⟨(S i)ᶜ, (hS i).isOpen_compl⟩
  have hVmem : ∀ i (y : ↥(Y i)), y ∈ V i ↔ ∀ j : {j // j ≠ i}, y ∉ B i j.1 := fun i y => by
    change y ∈ (S i)ᶜ ↔ _
    simp only [S, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  have hξV : ∀ i, ξ i ∈ V i := fun i => (hVmem i _).mpr fun j => hBξ i j.1 (Ne.symm j.2)
  have hgen : ∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i :=
    fun i y hy => (hVmem i y).mpr fun j hB => hy (hBspec i j.1 hB)

  have hiso : ∀ i, IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 := by
    intro i
    have hr : (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫
        pullback.fst (f i) (specGenericFibreInclusion R K) =
        pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K) ≫ (V i).ι :=
      genericFibreRestrict_coe_comp_fst (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩
    haveI : IsOpenImmersion ((genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫
        pullback.fst (f i) (specGenericFibreInclusion R K)) := by rw [hr]; infer_instance
    haveI : IsOpenImmersion (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 :=
      IsOpenImmersion.of_comp _ (pullback.fst (f i) (specGenericFibreInclusion R K))
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    refine eq_top_iff.mpr fun z _ => ?_
    show z ∈ Set.range _

    have hz : (f i).base ((pullback.fst (f i) (specGenericFibreInclusion R K)).base z) ≠
        IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact sι_ne_closedPoint K _
    have hzV : (pullback.fst (f i) (specGenericFibreInclusion R K)).base z ∈ Set.range (V i).ι.base := by
      rw [Scheme.Opens.range_ι]; exact hgen i _ hz
    obtain ⟨v, hv⟩ := hzV
    have hv' : v ∈ Set.range (pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K)).base := by
      rw [Scheme.Pullback.range_fst]
      refine ⟨(pullback.snd (f i) (specGenericFibreInclusion R K)).base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv]
    obtain ⟨z', hz'⟩ := hv'
    refine ⟨z', (pullback.fst (f i) (specGenericFibreInclusion R K)).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply, hz', hv]
  refine ⟨V, hξV, hgen, hiso, ?_⟩
  intro i j hij δ' h1 h2
  haveI := hiso i
  haveI := hiso j
  haveI := he i
  haveI := he j
  haveI : IsSeparated (f j) := (hf j).2.1

  let s : pullback (schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i)).1
      (schemeHomOverComp (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩) (e j)).1 ⟶
      pullback (e i).1 (e j).1 :=
    pullback.map _ _ _ _ (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1
      (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩).1 (𝟙 XK)
      (by rw [Category.comp_id]; rfl) (by rw [Category.comp_id]; rfl)
  let m : pullback ((V i).ι ≫ f i) ((V j).ι ≫ f j) ⟶ pullback (f i) (f j) :=
    pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have hA : δ' ≫ m = s ≫ δ₀ K gK Y f e i j := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, δ₀_fst]
      change δ' ≫ pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) _ _ ≫ pullback.fst (f i) (f j) =
        pullback.map _ _ _ _ _ _ (𝟙 XK) _ _ ≫ pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) _
      rw [pullback.lift_fst, ← Category.assoc, h1, ← Category.assoc, pullback.lift_fst, Category.assoc,
        Category.assoc, genericFibreRestrict_coe_comp_fst]
    · rw [Category.assoc, Category.assoc, δ₀_snd]
      change δ' ≫ pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) _ _ ≫ pullback.snd (f i) (f j) =
        pullback.map _ _ _ _ _ _ (𝟙 XK) _ _ ≫ pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) _
      rw [pullback.lift_snd, ← Category.assoc, h2, ← Category.assoc, pullback.lift_snd, Category.assoc,
        Category.assoc, genericFibreRestrict_coe_comp_fst]

  haveI hδK : IsClosedImmersion (δK K gK Y f e i j) := by
    haveI : IsClosedImmersion (δK K gK Y f e i j ≫
        pullback.fst (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j)) := by
      rw [δK, pullback.lift_fst]; infer_instance
    exact IsClosedImmersion.of_comp (δK K gK Y f e i j)
      (pullback.fst (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j))
  haveI hu : IsOpenImmersion (u K Y f i j) := by dsimp only [u]; infer_instance
  have hpre : IsPreimmersion δ' := by
    haveI : IsPreimmersion (δ' ≫ m) := by rw [hA, ← δK_u]; infer_instance
    exact IsPreimmersion.of_comp δ' m

  have hrange : Set.range δ'.base = m.base ⁻¹' Set.range (δ₀ K gK Y f e i j).base := by
    have h := congrArg (fun φ => Set.range φ.base) hA
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] at h
    have hs : Function.Surjective s := fun y =>
      ⟨(inv s) y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
    rw [hs.range_eq, Set.image_univ] at h
    rw [← h, m.isOpenEmbedding.injective.preimage_image]
  have hclosed : IsClosed (Set.range δ'.base) := by
    rw [hrange]
    suffices heq : m.base ⁻¹' Set.range (δ₀ K gK Y f e i j).base =
        m.base ⁻¹' closure (Set.range (δ₀ K gK Y f e i j).base) by
      rw [heq]; exact isClosed_closure.preimage m.continuous
    ext q'
    refine ⟨fun hq => subset_closure hq, fun hq => ?_⟩
    change m.base q' ∈ closure (Set.range (δ₀ K gK Y f e i j).base) at hq
    show m.base q' ∈ Set.range (δ₀ K gK Y f e i j).base
    have hfst : (pullback.fst (f i) (f j)).base (m.base q') ∈ (V i : Set ↥(Y i)) := by
      rw [← Scheme.Opens.range_ι, ← Scheme.Hom.comp_apply]
      change (pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) _ _ ≫ pullback.fst (f i) (f j)) q' ∈ _
      rw [pullback.lift_fst, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    by_cases hsp : (f i).base ((pullback.fst (f i) (f j)).base (m.base q')) = IsLocalRing.closedPoint R
    · have hB : (pullback.fst (f i) (f j)).base (m.base q') ∈ B i j :=
        subset_closure ⟨m.base q', ⟨hq, hsp⟩, rfl⟩
      exact absurd hB ((hVmem i _).mp hfst ⟨j, Ne.symm hij⟩)
    · have hq_u : m.base q' ∈ Set.range (u K Y f i j).base := by
        have hru : Set.range (u K Y f i j).base =
            (pullback.fst (f i) (f j)).base ⁻¹' Set.range (pullback.fst (f i) (specGenericFibreInclusion R K)).base ∩
              (pullback.snd (f i) (f j)).base ⁻¹' Set.range (𝟙 (Y j) : Y j ⟶ Y j).base :=
          Scheme.Pullback.range_map (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j) (f i) (f j)
            (pullback.fst (f i) (specGenericFibreInclusion R K)) (𝟙 _) (𝟙 _)
            (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])
        rw [hru]
        refine ⟨?_, ?_⟩
        · show (pullback.fst (f i) (f j)).base (m.base q') ∈ Set.range _
          rw [Scheme.Pullback.range_fst]
          exact mem_range_sι_of_ne_closedPoint K _ hsp
        · exact ⟨(pullback.snd (f i) (f j)).base (m.base q'), rfl⟩
      obtain ⟨q'', hq''⟩ := hq_u
      have hpre' : (u K Y f i j).base ⁻¹' Set.range (δ₀ K gK Y f e i j).base =
          Set.range (δK K gK Y f e i j).base := by
        rw [← δK_u, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          (u K Y f i j).isOpenEmbedding.injective.preimage_image]
      have hcl : (u K Y f i j).base ⁻¹' closure (Set.range (δ₀ K gK Y f e i j).base) =
          Set.range (δK K gK Y f e i j).base := by
        rw [(u K Y f i j).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
          (u K Y f i j).continuous, hpre']
        exact (δK K gK Y f e i j).isClosedEmbedding.isClosed_range.closure_eq
      have hx : q'' ∈ Set.range (δK K gK Y f e i j).base := by
        rw [← hcl, Set.mem_preimage, hq'']; exact hq
      obtain ⟨x, rfl⟩ := hx
      refine ⟨x, ?_⟩
      rw [← hq'', ← Scheme.Hom.comp_apply, δK_u]
  exact IsClosedImmersion.iff_isPreimmersion.mpr ⟨hpre, hclosed⟩
end ClosedImmersionOfInequivalent
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType open NeronModelInfra

universe u

theorem NeronModelInfra.exists_opens_forall_isClosedImmersion_of_forall_ne_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).1 ≫ (e j).1 ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).1 ≫ (e i).1) :
    ∃ V : ∀ i, (Y i).Opens,
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1) ∧
      ∀ i j, i ≠ j →
        ∀ δ : pullback
              (schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i)).1
              (schemeHomOverComp (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩) (e j)).1 ⟶
            pullback ((V i).ι ≫ f i) ((V j).ι ≫ f j),
          δ ≫ pullback.fst ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.fst _ _ ≫ pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K) →
          δ ≫ pullback.snd ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.snd _ _ ≫ pullback.fst ((V j).ι ≫ f j) (specGenericFibreInclusion R K) →
          IsClosedImmersion δ := by p2m_exact_reverting @_root_.FermatProofs.ClosedImmersionOfInequivalent.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WidePushoutShapeHom

theorem some_hom_eq {J : Type u} {k i : J} (a : WidePushoutShape.Hom (some k) (some i)) : k = i := by
  match a with
  | .id _ => rfl

end WidePushoutShapeHom

theorem solution
    (W : Scheme.{u}) {ι : Type u} [Nonempty ι] (U : ι → Scheme.{u}) (f : ∀ i, W ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    ∃ (Y : Scheme.{u}) (g : ∀ i, U i ⟶ Y),
      (∀ i, IsOpenImmersion (g i)) ∧
      (∀ i j, f i ≫ g i = f j ≫ g j) ∧
      (⋃ i, Set.range (g i).base = Set.univ) ∧
      (∀ i j, i ≠ j → Set.range (g i).base ∩ Set.range (g j).base = Set.range (f i ≫ g i).base) ∧
      (∀ (Z : Scheme.{u}) (h : ∀ i, U i ⟶ Z), (∀ i j, f i ≫ h i = f j ≫ h j) →
        ∃! k : Y ⟶ Z, ∀ i, g i ≫ k = h i) := by
  classical

  let F : WidePushoutShape ι ⥤ Scheme.{u} := WidePushoutShape.wideSpan W U f
  haveI hF : ∀ {i j : WidePushoutShape ι} (a : i ⟶ j), IsOpenImmersion (F.map a) := by
    rintro i j ⟨⟩
    · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
    · exact inferInstanceAs (IsOpenImmersion (f _))
  let Y : Scheme.{u} := colimit F
  let g : ∀ i, U i ⟶ Y := fun i => colimit.ι F (some i)
  have hgW : ∀ i, f i ≫ g i = colimit.ι F none := fun i => colimit.w F (WidePushoutShape.Hom.init i)
  refine ⟨Y, g, fun i => inferInstanceAs (IsOpenImmersion (colimit.ι F (some i))), ?_, ?_, ?_, ?_⟩
  ·
    intro i j; rw [hgW, hgW]
  ·
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨(_ | i), x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    · obtain ⟨i⟩ := ‹Nonempty ι›
      refine Set.mem_iUnion.mpr ⟨i, (f i).base x, ?_⟩
      rw [← Scheme.Hom.comp_apply, hgW]; exact hx
    · exact Set.mem_iUnion.mpr ⟨i, x, hx⟩
  ·
    intro i j hij
    ext y; constructor
    · rintro ⟨⟨xi, rfl⟩, ⟨xj, hxj⟩⟩
      obtain ⟨k, fi, fj, x, hfi, hfj⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hxj.symm

      rcases k with (_ | k)
      · obtain rfl : fi = WidePushoutShape.Hom.init i := Subsingleton.elim _ _
        refine ⟨x, ?_⟩
        rw [Scheme.Hom.comp_apply]
        exact congrArg (g i).base hfi
      ·
        exact absurd ((WidePushoutShapeHom.some_hom_eq fi).symm.trans (WidePushoutShapeHom.some_hom_eq fj)) hij
    · rintro ⟨w, rfl⟩
      refine ⟨⟨(f i).base w, by rw [← Scheme.Hom.comp_apply]⟩, ⟨(f j).base w, ?_⟩⟩
      rw [← Scheme.Hom.comp_apply, hgW, hgW]
  ·
    intro Z h hh
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let c : Cocone F := WidePushoutShape.mkCocone (f i₀ ≫ h i₀) h (fun i => hh i i₀)
    refine ⟨colimit.desc F c, fun i => colimit.ι_desc c (some i), ?_⟩
    intro k hk
    apply colimit.hom_ext
    intro j
    erw [colimit.ι_desc]
    rcases j with (_ | i)
    · show colimit.ι F none ≫ k = f i₀ ≫ h i₀
      rw [← hgW i₀]
      exact (Category.assoc _ _ _).trans (congrArg (fun t => f i₀ ≫ t) (hk i₀))
    · exact hk i
end S_AlgebraicGeometry_Scheme_exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion
    (W : Scheme.{u}) {ι : Type u} [Nonempty ι] (U : ι → Scheme.{u}) (f : ∀ i, W ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    ∃ (Y : Scheme.{u}) (g : ∀ i, U i ⟶ Y),
      (∀ i, IsOpenImmersion (g i)) ∧
      (∀ i j, f i ≫ g i = f j ≫ g j) ∧
      (⋃ i, Set.range (g i).base = Set.univ) ∧
      (∀ i j, i ≠ j → Set.range (g i).base ∩ Set.range (g j).base = Set.range (f i ≫ g i).base) ∧
      (∀ (Z : Scheme.{u}) (h : ∀ i, U i ⟶ Z), (∀ i j, f i ≫ h i = f j ≫ h j) →
        ∃! k : Y ⟶ Z, ∀ i, g i ≫ k = h i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion.solution
end
section
namespace FermatProofs.ModelGluingOfClosedImmersion

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace ModelGluing

section OpenGenericFibre

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem isOpenImmersion_specGenericFibreInclusion : IsOpenImmersion (specGenericFibreInclusion R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : IsLocalization.Away ϖ K := by
    refine (isLocalization_iff (Submonoid.powers ϖ) K).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      exact isUnit_iff_ne_zero.mpr
        ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (pow_ne_zero n hϖ.ne_zero))
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨⟨a * ↑v⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
      have hbK : algebraMap R K b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb0
      rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hv]
      congr 1
      rw [mul_assoc, ← mul_assoc (↑v⁻¹ : R), Units.inv_mul, one_mul]
    · intro x y h
      exact ⟨1, by rw [IsFractionRing.injective R K h]⟩
  rw [specGenericFibreInclusion_eq]
  exact IsOpenImmersion.of_isLocalization ϖ

end OpenGenericFibre

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {ι : Type u} [Finite ι] [Nonempty ι]
  (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
  (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)

noncomputable def w (i : ι) : XK ⟶ Y i :=
  haveI := he i
  inv (e i).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite ι] [Nonempty ι] in
include he in
theorem e_w (i : ι) : (e i).1 ≫ w K gK Y f e he i = pullback.fst (f i) (specGenericFibreInclusion R K) := by
  haveI := he i
  rw [w, IsIso.hom_inv_id_assoc]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite ι] [Nonempty ι] in
theorem w_f (i : ι) : w K gK Y f e he i ≫ f i = gK ≫ specGenericFibreInclusion R K := by
  haveI := he i
  rw [w, Category.assoc, pullback.condition, ← Category.assoc]
  congr 1
  rw [IsIso.inv_comp_eq]
  exact (e i).2.symm

scoped instance isOpenImmersion_w (i : ι) : IsOpenImmersion (w K gK Y f e he i) := by
  haveI := he i
  haveI := isOpenImmersion_specGenericFibreInclusion (R := R) K
  dsimp only [w]
  infer_instance

end Main

end ModelGluing
p2m_reactivate "FermatProofs.ModelGluingOfClosedImmersion.ModelGluing"

open ModelGluing in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)
    (hdiag : ∀ i j, i ≠ j → ∀ δ : pullback (e i).1 (e j).1 ⟶ pullback (f i) (f j),
      δ ≫ pullback.fst (f i) (f j) = pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K) →
      δ ≫ pullback.snd (f i) (f j) = pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K) →
      IsClosedImmersion δ) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (j : ∀ i, SchemeHomOver (f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.1 ∧
      (∀ i, IsOpenImmersion (j i).1) ∧
      (∀ i, (genericFibreRestrict R K g (f i) (j i)).1 ≫ eX.1 = (e i).1) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).1.base) := by
  classical
  haveI hI : IsOpenImmersion (specGenericFibreInclusion R K) := isOpenImmersion_specGenericFibreInclusion K

  obtain ⟨X, g', hopen, hglue, hcov, hinter, huniv⟩ :=
    AlgebraicGeometry.Scheme.exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion XK Y (w K gK Y f e he)
  haveI := hopen

  obtain ⟨g, hg, -⟩ := huniv (Spec (CommRingCat.of R)) f (fun i i' => by rw [w_f, w_f])

  obtain ⟨a₀⟩ := (inferInstance : Nonempty ι)
  let h : XK ⟶ X := w K gK Y f e he a₀ ≫ g' a₀
  have hh : ∀ i, w K gK Y f e he i ≫ g' i = h := fun i => hglue i a₀
  have hhg : h ≫ g = gK ≫ specGenericFibreInclusion R K := by
    simp only [h, Category.assoc, hg, w_f]

  have hrange : Set.range h = Set.range (pullback.fst g (specGenericFibreInclusion R K)) := by
    rw [Scheme.Pullback.range_fst]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨gK z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hhg]
    · rintro x ⟨t, ht⟩
      have hx : x ∈ ⋃ i, Set.range (g' i).base := by rw [hcov]; trivial
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      have hy : y ∈ Set.range (pullback.fst (f i) (specGenericFibreInclusion R K)) := by
        rw [Scheme.Pullback.range_fst]
        refine ⟨t, ?_⟩
        rw [ht, ← Scheme.Hom.comp_apply, hg]
      obtain ⟨z, rfl⟩ := hy
      refine ⟨(e i).1 z, ?_⟩
      rw [← hh i]
      change (g' i) (w K gK Y f e he i ((e i).1 z)) = (g' i) _
      rw [← Scheme.Hom.comp_apply _ (w K gK Y f e he i), e_w]
  let θ := IsOpenImmersion.isoOfRangeEq h (pullback.fst g (specGenericFibreInclusion R K)) hrange
  have hθ : θ.hom ≫ pullback.fst g (specGenericFibreInclusion R K) = h :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hθ2 : θ.hom ≫ pullback.snd g (specGenericFibreInclusion R K) = gK := by
    rw [← cancel_mono (specGenericFibreInclusion R K), Category.assoc, ← pullback.condition,
      ← Category.assoc, hθ, hhg]
  let eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK :=
    ⟨θ.inv, by rw [← hθ2, Iso.inv_hom_id_assoc]⟩

  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers ι Y g' (fun x => by
    have hx : x ∈ ⋃ i, Set.range (g' i).base := by rw [hcov]; trivial
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, y, rfl⟩)

  have hsm : Smooth g :=
    IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 fun i => by
      change Smooth (g' i ≫ g); rw [hg]; exact (hf i).1
  have hlft : LocallyOfFiniteType g :=
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 fun i => by
      change LocallyOfFiniteType (g' i ≫ g); rw [hg]; exact (hf i).2.2.1
  have hqc : QuasiCompact g := by
    haveI : CompactSpace ↥X := by
      constructor
      rw [← hcov]
      haveI := Fintype.ofFinite ι
      refine isCompact_iUnion fun i => ?_
      haveI := (hf i).2.2.2
      haveI : CompactSpace ↥(Y i) := QuasiCompact.compactSpace_of_compactSpace (f i)
      exact isCompact_range (g' i).continuous
    exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  have hsep : IsSeparated g := by
    refine ⟨?_⟩
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
      (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 g g)
    rintro ⟨a, b⟩
    change IsClosedImmersion (pullback.snd (pullback.diagonal g)
      (pullback.map (g' a ≫ g) (g' b ≫ g) g g (g' a) (g' b) (𝟙 _) (Category.comp_id _) (Category.comp_id _)))

    have hw' : pullback.fst (g' a) (g' b) ≫ (g' a ≫ g) = pullback.snd (g' a) (g' b) ≫ (g' b ≫ g) := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    let n : pullback (g' a) (g' b) ⟶ pullback (g' a ≫ g) (g' b ≫ g) :=
      pullback.lift (pullback.fst (g' a) (g' b)) (pullback.snd (g' a) (g' b)) hw'
    have hn : pullback.snd (pullback.diagonal g)
        (pullback.map (g' a ≫ g) (g' b ≫ g) g g (g' a) (g' b) (𝟙 _) (Category.comp_id _) (Category.comp_id _)) =
        (pullbackDiagonalMapIdIso (g' a) (g' b) g).hom ≫ n := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullbackDiagonalMapIdIso_hom_fst]
      · rw [Category.assoc, pullback.lift_snd, pullbackDiagonalMapIdIso_hom_snd]
    rw [hn]
    suffices hn' : IsClosedImmersion n by infer_instance
    by_cases hab : a = b
    · subst hab
      have hsepa : IsSeparated (g' a ≫ g) := by rw [hg]; exact (hf a).2.1
      have hn2 : n = pullback.fst (g' a) (g' a) ≫ pullback.diagonal (g' a ≫ g) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id,
            fst_eq_snd_of_mono_eq]
      rw [hn2]
      infer_instance
    ·
      have hP : IsPullback (w K gK Y f e he a) (w K gK Y f e he b) (g' a) (g' b) := by
        refine (IsOpenImmersion.isPullback (w K gK Y f e he b) (w K gK Y f e he a) (g' b) (g' a)
          (hglue a b) ?_).flip
        ext y
        constructor
        · intro hy
          have hy' : (g' a) y ∈ Set.range (g' a) ∩ Set.range (g' b) := ⟨⟨y, rfl⟩, hy⟩
          rw [hinter a b hab] at hy'
          obtain ⟨z, hz⟩ := hy'
          exact ⟨z, (g' a).isOpenEmbedding.injective (by rwa [← Scheme.Hom.comp_apply])⟩
        · rintro ⟨z, rfl⟩
          show (g' a) ((w K gK Y f e he a) z) ∈ Set.range (g' b)
          have : (g' a) ((w K gK Y f e he a) z) ∈ Set.range (w K gK Y f e he a ≫ g' a) :=
            ⟨z, by rw [Scheme.Hom.comp_apply]⟩
          rw [← hinter a b hab] at this
          exact this.2

      have key : ∀ {fa : Y a ⟶ Spec (CommRingCat.of R)} {fb : Y b ⟶ Spec (CommRingCat.of R)}
          (ha : fa = f a) (hb : fb = f b)
          (hw : w K gK Y f e he a ≫ fa = w K gK Y f e he b ≫ fb),
          IsClosedImmersion (pullback.lift (w K gK Y f e he a) (w K gK Y f e he b) hw : XK ⟶ pullback fa fb) := by
        intro fa fb ha hb hw
        subst ha hb
        haveI := he a
        haveI := he b
        let δ : pullback (e a).1 (e b).1 ⟶ pullback (f a) (f b) :=
          (pullback.fst (e a).1 (e b).1 ≫ (e a).1) ≫ pullback.lift (w K gK Y f e he a) (w K gK Y f e he b) hw
        have hδ : IsClosedImmersion δ := by
          refine hdiag a b hab δ ?_ ?_
          · simp only [δ, Category.assoc, pullback.lift_fst]
            exact congrArg (pullback.fst (e a).1 (e b).1 ≫ ·) (e_w K gK Y f e he a)
          · simp only [δ, Category.assoc, pullback.lift_snd]
            rw [← Category.assoc, pullback.condition, Category.assoc]
            exact congrArg (pullback.snd (e a).1 (e b).1 ≫ ·) (e_w K gK Y f e he b)
        have : pullback.lift (w K gK Y f e he a) (w K gK Y f e he b) hw =
            inv (pullback.fst (e a).1 (e b).1 ≫ (e a).1) ≫ δ := by
          rw [IsIso.eq_inv_comp]
        rw [this]
        infer_instance
      have hm := key (hg a) (hg b)
        (by rw [← Category.assoc, hglue a b, Category.assoc])
      have hn3 : n = hP.isoPullback.inv ≫
          pullback.lift (w K gK Y f e he a) (w K gK Y f e he b)
            (by rw [← Category.assoc, hglue a b, Category.assoc]) := by
        rw [Iso.eq_inv_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, IsPullback.isoPullback_hom_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, IsPullback.isoPullback_hom_snd]
      rw [hn3]
      infer_instance
  refine ⟨X, g, eX, fun i => ⟨g' i, hg i⟩, hsm, hsep, hlft, hqc, inferInstance, fun i => hopen i, fun i => ?_,
    fun x => ?_⟩
  ·
    change (genericFibreRestrict R K g (f i) ⟨g' i, hg i⟩).1 ≫ θ.inv = (e i).1
    rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, hθ, ← hh i, ← Category.assoc, e_w]
    · rw [genericFibreRestrict_coe_comp_snd, Category.assoc, hθ2, (e i).2]
  · have hx : x ∈ ⋃ i, Set.range (g' i).base := by rw [hcov]; trivial
    exact Set.mem_iUnion.mp hx
end ModelGluingOfClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.exists_model_openCover_of_forall_isClosedImmersion_pullback_lift
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)
    (hdiag : ∀ i j, i ≠ j → ∀ δ : pullback (e i).1 (e j).1 ⟶ pullback (f i) (f j),
      δ ≫ pullback.fst (f i) (f j) = pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K) →
      δ ≫ pullback.snd (f i) (f j) = pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K) →
      IsClosedImmersion δ) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (j : ∀ i, SchemeHomOver (f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.1 ∧
      (∀ i, IsOpenImmersion (j i).1) ∧
      (∀ i, (genericFibreRestrict R K g (f i) (j i)).1 ≫ eX.1 = (e i).1) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).1.base) := by p2m_exact_reverting @_root_.FermatProofs.ModelGluingOfClosedImmersion.solution
end
section
namespace FermatProofs.InequivalentModelGluing
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).1 ≫ (e j).1 ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).1 ≫ (e i).1) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (V : ∀ i, (Y i).Opens) (j : ∀ i, SchemeHomOver ((V i).ι ≫ f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.1 ∧
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsOpenImmersion (j i).1) ∧
      (∀ i, (genericFibreRestrict R K g ((V i).ι ≫ f i) (j i)).1 ≫ eX.1 =
        (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫ (e i).1) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).1.base) := by
  obtain ⟨V, hξV, hgen, hiso, hdiag⟩ :=
    NeronModelInfra.exists_opens_forall_isClosedImmersion_of_forall_ne_not_exists_extension
      K gK Y f hf e he ξ hξ hξgen hne

  have hf' : ∀ i, Smooth ((V i).ι ≫ f i) ∧ IsSeparated ((V i).ι ≫ f i) ∧
      LocallyOfFiniteType ((V i).ι ≫ f i) ∧ QuasiCompact ((V i).ι ≫ f i) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hf i
    haveI : IsLocallyNoetherian (Y i) := LocallyOfFiniteType.isLocallyNoetherian (f i)
    haveI : CompactSpace ↥(Y i) := QuasiCompact.compactSpace_of_compactSpace (f i)
    haveI : IsNoetherian (Y i) := {}
    haveI : TopologicalSpace.NoetherianSpace ↥(V i : Scheme.{u}) :=
      (inferInstance : TopologicalSpace.NoetherianSpace (V i : Set ↥(Y i)))
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have he' : ∀ i, IsIso (schemeHomOverComp
      (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i)).1 := by
    intro i
    haveI := hiso i
    haveI := he i
    show IsIso ((genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫ (e i).1)
    infer_instance
  obtain ⟨X, g, eX, j, hsm, hsep, hlft, hqc, hiX, hopen, hcomp, hcov⟩ :=
    NeronModelInfra.exists_model_openCover_of_forall_isClosedImmersion_pullback_lift
      K gK (fun i => (V i : Scheme.{u})) (fun i => (V i).ι ≫ f i) hf'
      (fun i => schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i))
      he' hdiag
  exact ⟨X, g, eX, V, j, hsm, hsep, hlft, hqc, hiX, hξV, hgen, hopen, hcomp, hcov⟩
end InequivalentModelGluing
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits NeronModelInfra open AlgebraicGeometry hiding exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType

universe u

theorem NeronModelInfra.exists_model_openCover_of_forall_ne_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i, IsIso (e i).1)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).1 ≫ (e j).1 ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).1 ≫ (e i).1) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (V : ∀ i, (Y i).Opens) (j : ∀ i, SchemeHomOver ((V i).ι ≫ f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.1 ∧
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsOpenImmersion (j i).1) ∧
      (∀ i, (genericFibreRestrict R K g ((V i).ι ≫ f i) (j i)).1 ≫ eX.1 =
        (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫ (e i).1) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).1.base) := by p2m_exact_reverting @_root_.FermatProofs.InequivalentModelGluing.solution
end
