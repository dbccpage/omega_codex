import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SquareZeroDeformation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Cotangent.LinearMapOfSquareZeroLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Cotangent.SquareZeroLiftUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TrivSqZeroExt

namespace TangentPointsCotangentDual

noncomputable section

variable {K : Type u} [Field K] {X : Scheme.{u}} {x : X ⟶ Spec (CommRingCat.of K)}
  {pt : Spec (CommRingCat.of K) ⟶ X}

abbrev pt0 (pt : Spec (CommRingCat.of K) ⟶ X) : X := pt.base (closedPoint K)

variable [inst : Algebra K (X.presheaf.stalk (pt0 pt))]
  (halg : ∀ a : K, algebraMap K (X.presheaf.stalk (pt0 pt)) a =
    (X.presheaf.germ ⊤ (pt0 pt) trivial).hom (x.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a)))

abbrev π (pt : Spec (CommRingCat.of K) ⟶ X) : X.presheaf.stalk (pt0 pt) →+* K := (Scheme.stalkClosedPointTo pt).hom

section
include halg

theorem π_algebraMap (hpt : pt ≫ x = 𝟙 _) (a : K) : π pt (algebraMap K _ a) = a := by
  rw [halg]
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ x.appTop ≫ X.presheaf.germ ⊤ (pt0 pt) trivial ≫
    Scheme.stalkClosedPointTo pt).hom a = a
  have h1 : X.presheaf.germ ⊤ (pt0 pt) trivial ≫ Scheme.stalkClosedPointTo pt =
      pt.appTop ≫ (Spec (CommRingCat.of K)).presheaf.germ ⊤ (closedPoint K) trivial ≫
        (stalkClosedPointIso (CommRingCat.of K)).hom := by
    rw [Scheme.stalkClosedPointTo, Scheme.Hom.germ_stalkMap_assoc]
    rfl
  have h2 : x.appTop ≫ pt.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hpt, Scheme.Hom.id_appTop]
  rw [h1, ← Category.assoc x.appTop, h2, Category.id_comp, germ_stalkClosedPointIso_hom, Iso.inv_hom_id]
  rfl

end

def πₐ (hπ : ∀ a : K, π pt (algebraMap K _ a) = a) : X.presheaf.stalk (pt0 pt) →ₐ[K] K :=
  { π pt with commutes' := hπ }

@[scoped simp] theorem πₐ_apply (hπ : ∀ a : K, π pt (algebraMap K _ a) = a) (r : X.presheaf.stalk (pt0 pt)) :
    πₐ hπ r = π pt r := rfl

theorem ker_πₐ (hπ : ∀ a : K, π pt (algebraMap K _ a) = a) :
    RingHom.ker (πₐ hπ) = maximalIdeal (X.presheaf.stalk (pt0 pt)) := by
  ext r
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  change π pt r = 0 ↔ _
  rw [← isUnit_map_iff (π pt) r, isUnit_iff_ne_zero, not_not]

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

abbrev Λ₀ (pt : Spec (CommRingCat.of K) ⟶ X) (f : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of A) :
    Spec (CommRingCat.of A) ⟶ X :=
  Spec.map f ≫ X.fromSpecStalk (pt0 pt)

omit inst in
theorem Λ₀_injective {f f' : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of A} [IsLocalHom f.hom]
    [IsLocalHom f'.hom] (h : Λ₀ pt f = Λ₀ pt f') : f = f' := by
  have h1 : (SpecToEquivOfLocalRing X (CommRingCat.of A)).symm ⟨pt0 pt, f, inferInstance⟩ =
      (SpecToEquivOfLocalRing X (CommRingCat.of A)).symm ⟨pt0 pt, f', inferInstance⟩ := h
  have h2 := (SpecToEquivOfLocalRing X (CommRingCat.of A)).symm.injective h1
  simp only [Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq, true_and] at h2
  exact h2

omit inst [IsLocalRing A] in

theorem appTop_Λ₀_comp (f : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of A) :
    (Λ₀ pt f ≫ x).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom =
      x.appTop ≫ X.presheaf.germ ⊤ (pt0 pt) trivial ≫ f := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  simp only [Category.assoc]
  congr 1
  have hle : (homOfLE (le_top : (⊤ : (Spec (X.presheaf.stalk (pt0 pt))).Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [hle, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

omit [IsLocalRing A] in
include halg in

theorem Λ₀_comp_eq_Spec_map (f : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of A) (g : K →+* A)
    (hfg : ∀ a : K, f.hom (algebraMap K _ a) = g a) :
    Λ₀ pt f ≫ x = Spec.map (CommRingCat.ofHom g) := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of A)).hom, appTop_Λ₀_comp, Scheme.ΓSpecIso_naturality,
    ← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of K)).inv, Iso.inv_hom_id_assoc]
  ext a
  change f.hom ((X.presheaf.germ ⊤ (pt0 pt) trivial).hom (x.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a)))
    = g a
  rw [← halg]
  exact hfg a

omit [IsLocalRing A] in
include halg in

theorem apply_algebraMap_of_Λ₀_comp_eq (f : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of A) (g : K →+* A)
    (h : Λ₀ pt f ≫ x = Spec.map (CommRingCat.ofHom g)) (a : K) :
    f.hom (algebraMap K _ a) = g a := by
  have h1 := appTop_Λ₀_comp (x := x) f
  rw [h, Scheme.ΓSpecIso_naturality, ← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of K)).inv,
    Iso.inv_hom_id_assoc] at h1
  rw [halg]
  exact (congrArg (fun φ : CommRingCat.of K ⟶ CommRingCat.of A => φ.hom a) h1).symm

end Local

section Tangent

variable (hπ : ∀ a : K, π pt (algebraMap K (X.presheaf.stalk (pt0 pt)) a) = a)
variable {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
variable {W : Type u} [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]

def liftHom (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) :
    X.presheaf.stalk (pt0 pt) →ₐ[K] TrivSqZeroExt K V :=
  (AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap (πₐ hπ) f).choose

theorem fst_liftHom (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) (r : X.presheaf.stalk (pt0 pt)) :
    (liftHom hπ f r).fst = π pt r :=
  (AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap (πₐ hπ) f).choose_spec.1.1 r

theorem snd_liftHom (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) (a : RingHom.ker (πₐ hπ)) :
    (liftHom hπ f (a : X.presheaf.stalk (pt0 pt))).snd = f ((RingHom.ker (πₐ hπ)).toCotangent a) :=
  (AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap (πₐ hπ) f).choose_spec.1.2 a

theorem liftHom_unique (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V)
    (ψ : X.presheaf.stalk (pt0 pt) →ₐ[K] TrivSqZeroExt K V) (h1 : ∀ r, (ψ r).fst = π pt r)
    (h2 : ∀ a : RingHom.ker (πₐ hπ), (ψ (a : X.presheaf.stalk (pt0 pt))).snd =
      f ((RingHom.ker (πₐ hπ)).toCotangent a)) :
    ψ = liftHom hπ f :=
  (AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap (πₐ hπ) f).unique ⟨h1, h2⟩
    (AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap (πₐ hπ) f).choose_spec.1

theorem exists_eq_liftHom (ψ : X.presheaf.stalk (pt0 pt) →ₐ[K] TrivSqZeroExt K V)
    (h1 : ∀ r, (ψ r).fst = π pt r) : ∃ f, ψ = liftHom hπ f := by
  obtain ⟨f, hf⟩ := AlgHom.exists_cotangent_linearMap_of_fst_eq (πₐ hπ) ψ h1
  exact ⟨f, liftHom_unique hπ f ψ h1 hf⟩

theorem liftHom_injective : Function.Injective (liftHom hπ (V := V)) := by
  intro f f' hff'
  apply LinearMap.ext
  intro c
  obtain ⟨a, rfl⟩ := (RingHom.ker (πₐ hπ)).toCotangent_surjective c
  rw [← snd_liftHom, ← snd_liftHom, hff']

theorem map_comp_liftHom (φ : V →ₗ[K] W) (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) :
    (TrivSqZeroExt.map φ).comp (liftHom hπ f) = liftHom hπ (φ ∘ₗ f) := by
  refine liftHom_unique hπ _ _ (fun r => ?_) (fun a => ?_)
  · rw [AlgHom.comp_apply, TrivSqZeroExt.fst_map, fst_liftHom]
  · rw [AlgHom.comp_apply, TrivSqZeroExt.snd_map, snd_liftHom, LinearMap.comp_apply]

omit inst in

theorem isLocalHom_of_fst_eq (ψ : X.presheaf.stalk (pt0 pt) →+* TrivSqZeroExt K V)
    (h1 : ∀ r, (ψ r).fst = π pt r) : IsLocalHom ψ := by
  constructor
  intro r hr
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, h1] at hr
  exact (isUnit_map_iff (π pt) r).mp hr

scoped instance isLocalHom_liftHom (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) :
    IsLocalHom (CommRingCat.ofHom (liftHom hπ f).toRingHom).hom :=
  isLocalHom_of_fst_eq (liftHom hπ f).toRingHom (fst_liftHom hπ f)

omit inst in
theorem isLocalHom_fstHom : IsLocalHom (TrivSqZeroExt.fstHom K K V).toRingHom :=
  ⟨fun _ ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha⟩

scoped instance isLocalHom_fstHom' : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K V).toRingHom).hom :=
  isLocalHom_fstHom

include halg

def pointOf (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) : TangentPoints x pt V :=
  ⟨Λ₀ pt (CommRingCat.ofHom (liftHom hπ f).toRingHom),
    Λ₀_comp_eq_Spec_map halg _ _ (fun a => (liftHom hπ f).commutes a), by
      rw [SquareZero.basePoint, ← Spec.map_comp_assoc]
      convert Scheme.Spec_stalkClosedPointTo_fromSpecStalk pt using 3
      exact CommRingCat.hom_ext (RingHom.ext fun r => fst_liftHom hπ f r)⟩

@[scoped simp] theorem pointOf_coe (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) :
    (pointOf halg hπ f).1 = Λ₀ pt (CommRingCat.ofHom (liftHom hπ f).toRingHom) := rfl

theorem pointOf_injective : Function.Injective (pointOf halg hπ (V := V)) := by
  intro f f' hff'
  have h := congrArg Subtype.val hff'
  rw [pointOf_coe, pointOf_coe] at h
  have h2 := Λ₀_injective h
  apply liftHom_injective hπ
  apply AlgHom.ext
  intro r
  exact congrArg (fun φ : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of (TrivSqZeroExt K V) => φ.hom r) h2

theorem pointOf_map (φ : V →ₗ[K] W) (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) :
    pointOf halg hπ (φ ∘ₗ f) = (pointOf halg hπ f).map φ := by
  apply TangentPoints.ext
  rw [pointOf_coe, TangentPoints.map_coe, pointOf_coe, SquareZero.specMap, ← Spec.map_comp_assoc,
    ← map_comp_liftHom]
  rfl

theorem pointOf_surjective : Function.Surjective (pointOf halg hπ (V := V)) := by
  intro v

  obtain ⟨⟨q, f₀, hf₀⟩, hv⟩ : ∃ z, (SpecToEquivOfLocalRing X (CommRingCat.of (TrivSqZeroExt K V))).symm z = v.1 :=
    (SpecToEquivOfLocalRing X (CommRingCat.of (TrivSqZeroExt K V))).symm.surjective v.1
  have hq : q = pt0 pt := by
    have h1 : ((SpecToEquivOfLocalRing X (CommRingCat.of (TrivSqZeroExt K V))).symm ⟨q, f₀, hf₀⟩).base
        (closedPoint (TrivSqZeroExt K V)) = q := by
      rw [SpecToEquivOfLocalRing_symm_apply, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply,
        Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    rw [← h1, hv]
    have h2 : (SquareZero.basePoint K V).base (closedPoint K) = closedPoint (TrivSqZeroExt K V) := by
      rw [SquareZero.basePoint]
      exact Spec_closedPoint
    rw [← h2, ← Scheme.Hom.comp_apply, v.2.2]
  subst hq

  have hv' : v.1 = Λ₀ pt f₀ := hv.symm

  have hcomm : ∀ a : K, f₀.hom (algebraMap K _ a) = algebraMap K (TrivSqZeroExt K V) a :=
    apply_algebraMap_of_Λ₀_comp_eq halg f₀ _ (by rw [← hv']; exact v.2.1)
  let ψ : X.presheaf.stalk (pt0 pt) →ₐ[K] TrivSqZeroExt K V := { f₀.hom with commutes' := hcomm }
  have hfst : ∀ r, (ψ r).fst = π pt r := by

    haveI := hf₀
    haveI : IsLocalHom (f₀ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K V).toRingHom).hom := by
      change IsLocalHom ((TrivSqZeroExt.fstHom K K V).toRingHom.comp f₀.hom)
      haveI := isLocalHom_fstHom (K := K) (V := V)
      exact RingHom.isLocalHom_comp _ _
    have h1 : Λ₀ pt (f₀ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K V).toRingHom) =
        Λ₀ pt (Scheme.stalkClosedPointTo pt) := by
      rw [Λ₀, Λ₀, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Spec.map_comp, Category.assoc]
      change SquareZero.basePoint K V ≫ Λ₀ pt f₀ = pt
      rw [← hv', v.2.2]
    have h2 := Λ₀_injective h1
    intro r
    exact congrArg (fun φ : X.presheaf.stalk (pt0 pt) ⟶ CommRingCat.of K => φ.hom r) h2
  obtain ⟨f, hf⟩ := exists_eq_liftHom hπ ψ hfst
  refine ⟨f, TangentPoints.ext ?_⟩
  rw [pointOf_coe, hv', ← hf]
  rfl

def pointEquiv : ((RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) ≃ TangentPoints x pt V :=
  Equiv.ofBijective (pointOf halg hπ) ⟨pointOf_injective halg hπ, pointOf_surjective halg hπ⟩

theorem pointEquiv_apply (f : (RingHom.ker (πₐ hπ)).Cotangent →ₗ[K] V) :
    pointEquiv halg hπ f = pointOf halg hπ f := rfl

end Tangent

end

noncomputable def cotangentCast {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] {I J : Ideal S}
    (h : I = J) : I.Cotangent ≃ₗ[K] J.Cotangent := by
  subst h
  exact LinearEquiv.refl K _

end TangentPointsCotangentDual
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace.TangentPointsCotangentDual"

open TangentPointsCotangentDual IsLocalRing in
theorem solution
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    (pt : Spec (CommRingCat.of K) ⟶ X) (hpt : pt ≫ x = 𝟙 (Spec (CommRingCat.of K))) :
    letI : Algebra K (X.presheaf.stalk (pt.base (IsLocalRing.closedPoint K))) :=
      ((X.presheaf.germ ⊤ (pt.base (IsLocalRing.closedPoint K)) trivial).hom.comp
        (x.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    ∃ γ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
        TangentPoints x pt V ≃
          (IsLocalRing.CotangentSpace (X.presheaf.stalk (pt.base (IsLocalRing.closedPoint K))) →ₗ[K] V),
      ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
        (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
        (φ : V →ₗ[K] W) (v : TangentPoints x pt V),
        γ W (v.map φ) = φ ∘ₗ γ V v := by
  letI alg : Algebra K (X.presheaf.stalk (pt0 pt)) :=
    ((X.presheaf.germ ⊤ (pt0 pt) trivial).hom.comp
      (x.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
  have halg : ∀ a : K, algebraMap K (X.presheaf.stalk (pt0 pt)) a =
      (X.presheaf.germ ⊤ (pt0 pt) trivial).hom (x.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a)) :=
    fun a => rfl
  have hπ : ∀ a : K, π pt (algebraMap K (X.presheaf.stalk (pt0 pt)) a) = a := π_algebraMap halg hpt

  let c : IsLocalRing.CotangentSpace (X.presheaf.stalk (pt0 pt)) ≃ₗ[K] (RingHom.ker (πₐ hπ)).Cotangent :=
    cotangentCast (ker_πₐ hπ).symm
  refine ⟨fun V _ _ _ _ =>
    { toFun := fun v => ((pointEquiv halg hπ).symm v) ∘ₗ c.toLinearMap
      invFun := fun g => pointEquiv halg hπ (g ∘ₗ c.symm.toLinearMap)
      left_inv := fun v => by
        change pointEquiv halg hπ ((((pointEquiv halg hπ).symm v) ∘ₗ c.toLinearMap) ∘ₗ c.symm.toLinearMap) = v
        have : (((pointEquiv halg hπ).symm v) ∘ₗ c.toLinearMap) ∘ₗ c.symm.toLinearMap =
            (pointEquiv halg hπ).symm v := by
          ext y; simp
        rw [this, Equiv.apply_symm_apply]
      right_inv := fun g => by
        change ((pointEquiv halg hπ).symm (pointEquiv halg hπ (g ∘ₗ c.symm.toLinearMap))) ∘ₗ c.toLinearMap = g
        rw [Equiv.symm_apply_apply]
        ext y; simp }, ?_⟩
  intro V _ _ _ _ W _ _ _ _ φ v
  obtain ⟨f, rfl⟩ := (pointEquiv halg hπ (V := V)).surjective v
  have hmap : (pointEquiv halg hπ f).map φ = pointEquiv halg hπ (φ ∘ₗ f) := (pointOf_map halg hπ φ f).symm
  rw [hmap]
  change ((pointEquiv halg hπ).symm (pointEquiv halg hπ (φ ∘ₗ f))) ∘ₗ c.toLinearMap =
    φ ∘ₗ (((pointEquiv halg hπ).symm (pointEquiv halg hπ f)) ∘ₗ c.toLinearMap)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, LinearMap.comp_assoc]
end S_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    (pt : Spec (CommRingCat.of K) ⟶ X) (hpt : pt ≫ x = 𝟙 (Spec (CommRingCat.of K))) :
    letI : Algebra K (X.presheaf.stalk (pt.base (IsLocalRing.closedPoint K))) :=
      ((X.presheaf.germ ⊤ (pt.base (IsLocalRing.closedPoint K)) trivial).hom.comp
        (x.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    ∃ γ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
        TangentPoints x pt V ≃
          (IsLocalRing.CotangentSpace (X.presheaf.stalk (pt.base (IsLocalRing.closedPoint K))) →ₗ[K] V),
      ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
        (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
        (φ : V →ₗ[K] W) (v : TangentPoints x pt V),
        γ W (v.map φ) = φ ∘ₗ γ V v := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace.solution
end
section
namespace FermatProofs.CerednikDrinfeldTangentVectors

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

noncomputable section

namespace TanExistsBody

variable {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)}

section Bases

variable (k : Type) [Field k] (sk : B →+* k)

theorem toBase_comp_geomPoint (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V] :
    SquareZero.toBase k V ≫ geomPoint k sk =
      Spec.map (CommRingCat.ofHom ((algebraMap k (TrivSqZeroExt k V)).comp sk)) := by
  rw [SquareZero.toBase, geomPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem toBase_comp_geomPoint_eq_tangentBase :
    SquareZero.toBase k k ≫ geomPoint k sk = tangentBase k sk :=
  toBase_comp_geomPoint k sk k

theorem tangentZero_eq_basePoint : tangentZero k = SquareZero.basePoint k k := rfl

theorem tangentScale_eq_specMap (c : k) :
    tangentScale k c = SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k)) := rfl

theorem specMap_zero (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    (W : Type) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W] :
    SquareZero.specMap k (0 : V →ₗ[k] W) = SquareZero.toBase k W ≫ SquareZero.basePoint k V := by
  rw [SquareZero.specMap, SquareZero.toBase, SquareZero.basePoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun x => ?_
  change TrivSqZeroExt.map (0 : V →ₗ[k] W) x = algebraMap k (TrivSqZeroExt k W) (TrivSqZeroExt.fstHom k k V x)
  rw [TrivSqZeroExt.algebraMap_eq_inl]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_inl]; rfl
  · rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_inl, LinearMap.zero_apply]

end Bases

section Fibre

variable (L : RelativeGroupLaw B f) (k : Type) [Field k] (sk : B →+* k)

abbrev unitPt : SchemeHomOver (geomPoint k sk) f := L.one (geomPoint k sk)

abbrev Xk (f : A ⟶ Spec (CommRingCat.of B)) (k : Type) [Field k] (sk : B →+* k) : Scheme.{0} :=
  pullback f (geomPoint k sk)

abbrev xk (f : A ⟶ Spec (CommRingCat.of B)) (k : Type) [Field k] (sk : B →+* k) :
    Xk f k sk ⟶ Spec (CommRingCat.of k) :=
  pullback.snd f (geomPoint k sk)

def pt : Spec (CommRingCat.of k) ⟶ Xk f k sk :=
  pullback.lift (unitPt L k sk).1 (𝟙 _) (by rw [(unitPt L k sk).2, Category.id_comp])

@[reassoc (attr := simp)]
theorem pt_fst : pt L k sk ≫ pullback.fst f (geomPoint k sk) = (unitPt L k sk).1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pt_snd : pt L k sk ≫ xk f k sk = 𝟙 _ :=
  pullback.lift_snd _ _ _

abbrev TP (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V] : Type :=
  TangentPoints (xk f k sk) (pt L k sk) V

variable {L k sk}
variable {V : Type} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
variable {W : Type} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
variable {W' : Type} [AddCommGroup W'] [Module k W'] [Module kᵐᵒᵖ W'] [IsCentralScalar k W']

theorem map_map (φ : V →ₗ[k] W) (ψ : W →ₗ[k] W') (v : TP L k sk V) : (v.map φ).map ψ = v.map (ψ ∘ₗ φ) :=
  TangentPoints.ext (by rw [TangentPoints.map_coe, TangentPoints.map_coe, TangentPoints.map_coe,
    SquareZero.specMap_comp, Category.assoc])

theorem map_id' (v : TP L k sk V) : v.map (LinearMap.id : V →ₗ[k] V) = v :=
  TangentPoints.ext (by rw [TangentPoints.map_coe, SquareZero.specMap_id, Category.id_comp])

def toA (t : SquareZero.spec k V ⟶ Spec (CommRingCat.of B)) (ht : SquareZero.toBase k V ≫ geomPoint k sk = t)
    (v : TP L k sk V) : SchemeHomOver t f :=
  ⟨v.1 ≫ pullback.fst f (geomPoint k sk), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, v.2.1, ht]⟩

@[scoped simp] theorem toA_coe (t : SquareZero.spec k V ⟶ Spec (CommRingCat.of B))
    (ht : SquareZero.toBase k V ≫ geomPoint k sk = t) (v : TP L k sk V) :
    (toA t ht v).1 = v.1 ≫ pullback.fst f (geomPoint k sk) := rfl

theorem toA_injective (t : SquareZero.spec k V ⟶ Spec (CommRingCat.of B))
    (ht : SquareZero.toBase k V ≫ geomPoint k sk = t) : Function.Injective (toA (L := L) t ht) := by
  intro v v' h
  have h1 : v.1 ≫ pullback.fst f (geomPoint k sk) = v'.1 ≫ pullback.fst f (geomPoint k sk) :=
    congrArg Subtype.val h
  exact TangentPoints.ext (pullback.hom_ext h1 (by rw [v.2.1, v'.2.1]))

theorem basePoint_toA (t : SquareZero.spec k V ⟶ Spec (CommRingCat.of B))
    (ht : SquareZero.toBase k V ≫ geomPoint k sk = t) (v : TP L k sk V) :
    SquareZero.basePoint k V ≫ (toA t ht v).1 = (unitPt L k sk).1 := by
  rw [toA_coe, ← Category.assoc, v.2.2, pt_fst]

def ofA (t : SquareZero.spec k V ⟶ Spec (CommRingCat.of B)) (ht : SquareZero.toBase k V ≫ geomPoint k sk = t)
    (P : SchemeHomOver t f) (hP : SquareZero.basePoint k V ≫ P.1 = (unitPt L k sk).1) : TP L k sk V :=
  ⟨pullback.lift P.1 (SquareZero.toBase k V) (by rw [P.2, ht]),
    ⟨pullback.lift_snd _ _ _, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hP, pt_fst]
      · rw [Category.assoc, pullback.lift_snd, SquareZero.basePoint_toBase, pt_snd]⟩⟩

@[scoped simp] theorem toA_ofA (t : SquareZero.spec k V ⟶ Spec (CommRingCat.of B))
    (ht : SquareZero.toBase k V ≫ geomPoint k sk = t)
    (P : SchemeHomOver t f) (hP : SquareZero.basePoint k V ≫ P.1 = (unitPt L k sk).1) :
    toA t ht (ofA t ht P hP) = P :=
  Subtype.ext (pullback.lift_fst _ _ _)

theorem specMap_comp_base (φ : V →ₗ[k] W)
    (tV : SquareZero.spec k V ⟶ Spec (CommRingCat.of B)) (htV : SquareZero.toBase k V ≫ geomPoint k sk = tV)
    (tW : SquareZero.spec k W ⟶ Spec (CommRingCat.of B)) (htW : SquareZero.toBase k W ≫ geomPoint k sk = tW) :
    SquareZero.specMap k φ ≫ tV = tW := by
  rw [← htV, ← htW, SquareZero.specMap_toBase_assoc]

theorem comp_toA (φ : V →ₗ[k] W)
    (tV : SquareZero.spec k V ⟶ Spec (CommRingCat.of B)) (htV : SquareZero.toBase k V ≫ geomPoint k sk = tV)
    (tW : SquareZero.spec k W ⟶ Spec (CommRingCat.of B)) (htW : SquareZero.toBase k W ≫ geomPoint k sk = tW)
    (v : TP L k sk V) :
    schemeHomOverComp (SquareZero.specMap k φ) (specMap_comp_base φ tV htV tW htW) (toA tV htV v) =
      toA tW htW (v.map φ) :=
  Subtype.ext (by rw [schemeHomOverComp_coe, toA_coe, toA_coe, TangentPoints.map_coe, Category.assoc])

theorem toA_map_zero
    (tW : SquareZero.spec k W ⟶ Spec (CommRingCat.of B)) (htW : SquareZero.toBase k W ≫ geomPoint k sk = tW)
    (v : TP L k sk V) :
    toA tW htW (v.map (0 : V →ₗ[k] W)) = L.one tW := by
  rw [← L.one_natural (geomPoint k sk) tW (SquareZero.toBase k W) htW]
  refine Subtype.ext ?_
  rw [toA_coe, TangentPoints.map_coe, schemeHomOverComp_coe, specMap_zero, Category.assoc, Category.assoc,
    ← Category.assoc (SquareZero.basePoint k V), v.2.2, pt_fst]

end Fibre

section EckmannHilton

variable {L : RelativeGroupLaw B f} {k : Type} [Field k] {sk : B →+* k}

abbrev t₂ (k : Type) [Field k] (sk : B →+* k) : SquareZero.spec k (k × k) ⟶ Spec (CommRingCat.of B) :=
  SquareZero.toBase k (k × k) ≫ geomPoint k sk

theorem sum_comp_inl :
    ((LinearMap.fst k k k + LinearMap.snd k k k) ∘ₗ LinearMap.inl k k k) = LinearMap.id :=
  LinearMap.ext fun x => by simp

theorem sum_comp_inr :
    ((LinearMap.fst k k k + LinearMap.snd k k k) ∘ₗ LinearMap.inr k k k) = LinearMap.id :=
  LinearMap.ext fun x => by simp

theorem exists_pair (t₁ : SquareZero.spec k k ⟶ Spec (CommRingCat.of B))
    (ht₁ : SquareZero.toBase k k ≫ geomPoint k sk = t₁) (P Q : TP L k sk k) :
    ∃ R : TP L k sk (k × k),
      R.map (LinearMap.fst k k k) = P ∧ R.map (LinearMap.snd k k k) = Q ∧
        toA t₁ ht₁ (R.map (LinearMap.fst k k k + LinearMap.snd k k k)) =
          L.mul t₁ (toA t₁ ht₁ P) (toA t₁ ht₁ Q) := by

  set RA : SchemeHomOver (t₂ k sk) f :=
    L.mul (t₂ k sk) (toA (t₂ k sk) rfl (P.map (LinearMap.inl k k k)))
      (toA (t₂ k sk) rfl (Q.map (LinearMap.inr k k k))) with hRA

  have hres : ∀ φ : (k × k) →ₗ[k] k,
      schemeHomOverComp (SquareZero.specMap k φ) (specMap_comp_base φ (t₂ k sk) rfl t₁ ht₁) RA =
        L.mul t₁ (toA t₁ ht₁ (P.map (φ ∘ₗ LinearMap.inl k k k)))
          (toA t₁ ht₁ (Q.map (φ ∘ₗ LinearMap.inr k k k))) := by
    intro φ
    rw [hRA, L.mul_natural (t₂ k sk) t₁ (SquareZero.specMap k φ) (specMap_comp_base φ (t₂ k sk) rfl t₁ ht₁),
      comp_toA, comp_toA, map_map, map_map]
  have hfst : schemeHomOverComp (SquareZero.specMap k (LinearMap.fst k k k))
      (specMap_comp_base _ (t₂ k sk) rfl t₁ ht₁) RA = toA t₁ ht₁ P := by
    rw [hres, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, map_id', toA_map_zero, L.mul_one]
  have hsnd : schemeHomOverComp (SquareZero.specMap k (LinearMap.snd k k k))
      (specMap_comp_base _ (t₂ k sk) rfl t₁ ht₁) RA = toA t₁ ht₁ Q := by
    rw [hres, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, map_id', toA_map_zero, L.one_mul]

  have descentField1 : SquareZero.basePoint k (k × k) ≫ RA.1 = (unitPt L k sk).1 := by
    have h := congrArg Subtype.val hfst
    rw [schemeHomOverComp_coe] at h
    rw [← SquareZero.basePoint_specMap k (LinearMap.fst k k k), Category.assoc, h, basePoint_toA]
  refine ⟨ofA (t₂ k sk) rfl RA descentField1, ?_, ?_, ?_⟩
  · apply toA_injective t₁ ht₁
    rw [← comp_toA (LinearMap.fst k k k) (t₂ k sk) rfl t₁ ht₁, toA_ofA, hfst]
  · apply toA_injective t₁ ht₁
    rw [← comp_toA (LinearMap.snd k k k) (t₂ k sk) rfl t₁ ht₁, toA_ofA, hsnd]
  · rw [← comp_toA (LinearMap.fst k k k + LinearMap.snd k k k) (t₂ k sk) rfl t₁ ht₁, toA_ofA, hres,
      sum_comp_inl, sum_comp_inr, map_id', map_id']

end EckmannHilton

section Assembly

variable (L : RelativeGroupLaw B f) (k : Type) [Field k] (sk : B →+* k)

theorem core (W : Type) [AddCommGroup W] [Module k W] (e₁ : TP L k sk k ≃ W)
    (h_smul : ∀ (c : k) (v : TP L k sk k), e₁ (v.map (c • (LinearMap.id : k →ₗ[k] k))) = c • e₁ v)
    (h_inj : ∀ R R' : TP L k sk (k × k), R.map (LinearMap.fst k k k) = R'.map (LinearMap.fst k k k) →
      R.map (LinearMap.snd k k k) = R'.map (LinearMap.snd k k k) → R = R')
    (h_pair : ∀ w₁ w₂ : W, ∃ R : TP L k sk (k × k), e₁ (R.map (LinearMap.fst k k k)) = w₁ ∧
      e₁ (R.map (LinearMap.snd k k k)) = w₂ ∧ e₁ (R.map (LinearMap.fst k k k + LinearMap.snd k k k)) = w₁ + w₂) :
    ∃ τ : W → SchemeHomOver (tangentBase k sk) f,
      Function.Injective τ ∧
      (∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P) ∧
      (∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) ∧
      (∀ (c : k) (v : W), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) := by
  have hb := toBase_comp_geomPoint_eq_tangentBase k sk
  refine ⟨fun w => toA (tangentBase k sk) hb (e₁.symm w), ?_, ?_, ?_, ?_⟩
  · intro w w' h
    exact e₁.symm.injective (toA_injective (tangentBase k sk) hb h)
  · intro P
    constructor
    · rintro ⟨w, rfl⟩
      exact basePoint_toA (tangentBase k sk) hb (e₁.symm w)
    · intro hP
      refine ⟨e₁ (ofA (tangentBase k sk) hb P hP), ?_⟩
      change toA (tangentBase k sk) hb (e₁.symm (e₁ (ofA (tangentBase k sk) hb P hP))) = P
      rw [Equiv.symm_apply_apply, toA_ofA]
  · intro w₁ w₂
    obtain ⟨R, h1, h2, h3⟩ := h_pair w₁ w₂
    obtain ⟨R', h1', h2', h3'⟩ := exists_pair (tangentBase k sk) hb (e₁.symm w₁) (e₁.symm w₂)
    have g1 : R.map (LinearMap.fst k k k) = e₁.symm w₁ := by rw [← h1, Equiv.symm_apply_apply]
    have g2 : R.map (LinearMap.snd k k k) = e₁.symm w₂ := by rw [← h2, Equiv.symm_apply_apply]
    have hRR' : R' = R := h_inj R' R (h1'.trans g1.symm) (h2'.trans g2.symm)
    rw [hRR'] at h3'
    change toA (tangentBase k sk) hb (e₁.symm (w₁ + w₂)) = _
    rw [← h3, Equiv.symm_apply_apply, h3']
  · intro c w
    have hs : e₁.symm (c • w) = (e₁.symm w).map (c • (LinearMap.id : k →ₗ[k] k)) := by
      apply e₁.injective
      rw [Equiv.apply_symm_apply, h_smul, Equiv.apply_symm_apply]
    change (toA (tangentBase k sk) hb (e₁.symm (c • w))).1 = _
    rw [hs, toA_coe, TangentPoints.map_coe, Category.assoc, tangentScale_eq_specMap]
    rfl

end Assembly

end TanExistsBody
p2m_reactivate "FermatProofs.CerednikDrinfeldTangentVectors.TanExistsBody"

end
p2m_reactivate "FermatProofs.CerednikDrinfeldTangentVectors.TanExistsBody"

open TanExistsBody in
theorem solution
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (k : Type) [Field k] (sk : B →+* k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ ∧
      (∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P) ∧
      (∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) ∧
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) := by
  letI alg : Algebra k ((Xk f k sk).presheaf.stalk ((pt L k sk).base (IsLocalRing.closedPoint k))) :=
    (((Xk f k sk).presheaf.germ ⊤ ((pt L k sk).base (IsLocalRing.closedPoint k)) trivial).hom.comp
      ((xk f k sk).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
  obtain ⟨γ, hγ⟩ :=
    AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace (xk f k sk) (pt L k sk)
      (pt_snd L k sk)

  refine ⟨(IsLocalRing.CotangentSpace ((Xk f k sk).presheaf.stalk ((pt L k sk).base (IsLocalRing.closedPoint k)))
      →ₗ[k] k), inferInstance, inferInstance, ?_⟩
  refine core L k sk _ (γ k) ?_ ?_ ?_
  · intro c v
    rw [hγ, LinearMap.smul_comp, LinearMap.id_comp]
  · intro R R' h1 h2
    apply (γ (k × k)).injective
    have e1 : LinearMap.fst k k k ∘ₗ γ (k × k) R = LinearMap.fst k k k ∘ₗ γ (k × k) R' := by
      rw [← hγ, ← hγ, h1]
    have e2 : LinearMap.snd k k k ∘ₗ γ (k × k) R = LinearMap.snd k k k ∘ₗ γ (k × k) R' := by
      rw [← hγ, ← hγ, h2]
    refine LinearMap.ext fun y => Prod.ext ?_ ?_
    · exact congrArg (fun g : _ →ₗ[k] k => g y) e1
    · exact congrArg (fun g : _ →ₗ[k] k => g y) e2
  · intro w₁ w₂
    refine ⟨(γ (k × k)).symm (w₁.prod w₂), ?_, ?_, ?_⟩
    · rw [hγ, Equiv.apply_symm_apply, LinearMap.fst_prod]
    · rw [hγ, Equiv.apply_symm_apply, LinearMap.snd_prod]
    · rw [hγ, Equiv.apply_symm_apply, LinearMap.add_comp, LinearMap.fst_prod, LinearMap.snd_prod]
end CerednikDrinfeldTangentVectors
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-simp] AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

theorem CerednikDrinfeld.QM.exists_injective_range_iff_isTangentVector
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (k : Type) [Field k] (sk : B →+* k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ ∧
      (∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P) ∧
      (∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) ∧
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) := by p2m_exact_reverting @_root_.FermatProofs.CerednikDrinfeldTangentVectors.solution
end
