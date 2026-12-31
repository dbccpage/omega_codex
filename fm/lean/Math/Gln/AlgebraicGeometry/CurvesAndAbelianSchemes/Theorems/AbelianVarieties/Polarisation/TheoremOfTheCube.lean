import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianIsomorphismOverSquareZeroExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.PullbackOfCommSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Equivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.IsoOfLocallyIsoRigidified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialLocusFinitePresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardNoetherianModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
section
namespace FermatProofs.S_Module_flat_of_maximalIdeal_rTensor_injective_of_isLocalHom

set_option autoImplicit false

open TensorProduct IsLocalRing

universe u

namespace LocalFlatnessCriterion

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable (M : Type u) [AddCommGroup M] [Module A M]

theorem inj_subtype_of_le (h𝔪 : Function.Injective (LinearMap.lTensor M (maximalIdeal A).subtype))
    (J : Ideal A) (hJ : maximalIdeal A ≤ J) : Function.Injective (LinearMap.lTensor M J.subtype) := by
  rcases eq_or_ne J ⊤ with rfl | hne
  ·
    have : (⊤ : Submodule A A).subtype = (Submodule.topEquiv : (⊤ : Submodule A A) ≃ₗ[A] A).toLinearMap := rfl
    rw [this]
    exact (Submodule.topEquiv.lTensor M).injective
  · have : J = maximalIdeal A := le_antisymm (IsLocalRing.le_maximalIdeal hne) hJ
    subst this
    exact h𝔪

theorem inj_of_bijective {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (f : P →ₗ[A] Q) (hf : Function.Bijective f) : Function.Injective (LinearMap.lTensor M f) := by
  have : f = (LinearEquiv.ofBijective f hf).toLinearMap := rfl
  rw [this]
  exact ((LinearEquiv.ofBijective f hf).lTensor M).injective

theorem alpha (h𝔪 : Function.Injective (LinearMap.lTensor M (maximalIdeal A).subtype))
    {P : Type u} [AddCommGroup P] [Module A P] (Q Q'' : Submodule A P) (p : P) (hQ : Q ≤ Q'')
    (hQ'' : Q'' = Q ⊔ Submodule.span A {p}) (hp : ∀ a ∈ maximalIdeal A, a • p ∈ Q) :
    Function.Injective (LinearMap.lTensor M (Submodule.inclusion hQ)) := by
  subst hQ''

  let J : Ideal A := Q.comap (LinearMap.toSpanSingleton A P p)
  have hJmem : ∀ a : A, a ∈ J ↔ a • p ∈ Q := fun a => Iff.rfl
  have h𝔪J : maximalIdeal A ≤ J := fun a ha => (hJmem a).2 (hp a ha)

  have hpmem : ∀ a : A, a • p ∈ Q ⊔ Submodule.span A {p} :=
    fun a => Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self p))
  let Φ : (↥Q × A) →ₗ[A] ↥(Q ⊔ Submodule.span A {p}) :=
    LinearMap.coprod (Submodule.inclusion hQ) (LinearMap.codRestrict (Q ⊔ Submodule.span A {p}) (LinearMap.toSpanSingleton A P p) hpmem)
  let j₁ : ↥J →ₗ[A] ↥Q := -(LinearMap.codRestrict Q ((LinearMap.toSpanSingleton A P p).comp J.subtype) (fun a => a.2))
  let ψ : ↥J →ₗ[A] (↥Q × A) := LinearMap.prod j₁ J.subtype
  have hΦsurj : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨(⟨q, hq⟩, a), Subtype.ext rfl⟩
  have hexact : Function.Exact ψ Φ := by
    intro x
    constructor
    · intro hx
      obtain ⟨q, a⟩ := x
      have hx' : (q : P) + a • p = 0 := congrArg Subtype.val hx
      have hap : a • p = -(q : P) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx'
      have haJ : a ∈ J := by
        rw [hJmem, hap]
        exact Q.neg_mem q.2
      refine ⟨⟨a, haJ⟩, ?_⟩
      ext
      · change -((a : A) • p) = (q : P)
        rw [hap, neg_neg]
      · rfl
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      change -((a : A) • p) + (a : A) • p = 0
      abel
  have hexactT := lTensor_exact M hexact hΦsurj

  have hincl : Submodule.inclusion hQ = Φ.comp (LinearMap.inl A ↥Q A) := by
    ext x
    change (x : P) = (x : P) + (0 : A) • p
    rw [zero_smul, add_zero]
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  set d := x - y with hd
  rw [hincl, LinearMap.lTensor_comp, LinearMap.comp_apply] at hxy
  obtain ⟨z, hz⟩ := (hexactT _).1 hxy

  have h1 : LinearMap.lTensor M J.subtype z = 0 := by
    have : J.subtype = (LinearMap.snd A ↥Q A).comp ψ := by ext a; rfl
    rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply, hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.snd_comp_inl, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hz0 : z = 0 := inj_subtype_of_le M h𝔪 J h𝔪J (by rw [h1, map_zero])
  have h2 : LinearMap.lTensor M (LinearMap.inl A ↥Q A) d = 0 := by rw [← hz, hz0, map_zero]
  have : d = LinearMap.lTensor M ((LinearMap.fst A ↥Q A).comp (LinearMap.inl A ↥Q A)) d := by
    rw [LinearMap.fst_comp_inl, LinearMap.lTensor_id, LinearMap.id_apply]
  rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply, h2, map_zero]

theorem beta (h𝔪 : Function.Injective (LinearMap.lTensor M (maximalIdeal A).subtype))
    {P' P : Type u} [AddCommGroup P'] [Module A P'] [AddCommGroup P] [Module A P] [Module.Finite A P]
    (u : P' →ₗ[A] P) (hu : Function.Injective u)
    (h𝔪P : ∀ a ∈ maximalIdeal A, ∀ x : P, a • x ∈ LinearMap.range u) :
    Function.Injective (LinearMap.lTensor M u) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A P).fg_top

  have chain : ∀ t : Finset P, Function.Injective
      (LinearMap.lTensor M (Submodule.inclusion (le_sup_left : LinearMap.range u ≤ LinearMap.range u ⊔ Submodule.span A (t : Set P)))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      apply inj_of_bijective
      refine ⟨Submodule.inclusion_injective _, ?_⟩
      rintro ⟨x, hx⟩
      rw [Finset.coe_empty, Submodule.span_empty, sup_bot_eq] at hx
      exact ⟨⟨x, hx⟩, rfl⟩
    | insert p t hpt ih =>
      have hle : LinearMap.range u ⊔ Submodule.span A (t : Set P) ≤ LinearMap.range u ⊔ Submodule.span A ((insert p t : Finset P) : Set P) :=
        sup_le_sup_left (Submodule.span_mono (by simp)) _
      have heq : LinearMap.range u ⊔ Submodule.span A ((insert p t : Finset P) : Set P) =
          (LinearMap.range u ⊔ Submodule.span A (t : Set P)) ⊔ Submodule.span A {p} := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc, sup_comm (Submodule.span A {p})]
      have hstep := alpha M h𝔪 _ _ p hle heq (fun a ha => Submodule.mem_sup_left (h𝔪P a ha p))
      have hcomp : Submodule.inclusion (le_sup_left : LinearMap.range u ≤ LinearMap.range u ⊔ Submodule.span A ((insert p t : Finset P) : Set P)) =
          (Submodule.inclusion hle).comp (Submodule.inclusion le_sup_left) := by ext x; rfl
      rw [hcomp, LinearMap.lTensor_comp]
      exact hstep.comp ih

  have htop : LinearMap.range u ⊔ Submodule.span A (s : Set P) = ⊤ := by rw [hs, sup_top_eq]
  have hsub : ∀ X : Submodule A P, X = ⊤ → Function.Injective (LinearMap.lTensor M X.subtype) := by
    intro X hX; subst hX
    exact inj_of_bijective M _ ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let e : P' →ₗ[A] ↥(LinearMap.range u) := LinearMap.codRestrict (LinearMap.range u) u (LinearMap.mem_range_self u)
  have he : Function.Bijective e := ⟨fun x y hxy => hu (congrArg Subtype.val hxy), fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩
  have hfac : u = ((LinearMap.range u ⊔ Submodule.span A (s : Set P)).subtype.comp (Submodule.inclusion le_sup_left)).comp e := by
    ext x; rfl
  rw [hfac, LinearMap.lTensor_comp, LinearMap.lTensor_comp]
  exact ((hsub _ htop).comp (chain s)).comp (inj_of_bijective M e he)

theorem gamma [IsNoetherianRing A] (h𝔪 : Function.Injective (LinearMap.lTensor M (maximalIdeal A).subtype)) (n : ℕ) :
    ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
      (maximalIdeal A) ^ n • (⊤ : Submodule A N) = ⊥ →
      ∀ (N' : Type u) [AddCommGroup N'] [Module A N'] (u : N' →ₗ[A] N), Function.Injective u →
        Function.Injective (LinearMap.lTensor M u) := by
  induction n with
  | zero =>
    intro N _ _ _ hN N' _ _ u hu
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hN
    have hsub : Subsingleton N := subsingleton_of_forall_eq 0 fun x => by
      have : x ∈ (⊤ : Submodule A N) := trivial
      rw [hN] at this; exact this
    have : Subsingleton N' := ⟨fun a b => hu (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (M ⊗[A] N') := inferInstance
    exact fun a b _ => Subsingleton.elim a b
  | succ n ih =>
    intro N _ _ _ hN N' _ _ u hu

    let N₀ : Submodule A N := maximalIdeal A • ⊤
    let N'₀ : Submodule A N' := N₀.comap u
    haveI : IsNoetherian A N := inferInstance
    haveI : Module.Finite A ↥N₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N₀)
    have hN₀ : (maximalIdeal A) ^ n • (⊤ : Submodule A ↥N₀) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx' : (x : N) ∈ Submodule.map N₀.subtype ((maximalIdeal A) ^ n • ⊤) := ⟨x, hx, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hx'
      have hEq : (maximalIdeal A) ^ n • N₀ = (maximalIdeal A) ^ (n + 1) • (⊤ : Submodule A N) := by
        rw [show N₀ = maximalIdeal A • ⊤ from rfl, ← Submodule.smul_assoc, Ideal.smul_eq_mul, ← pow_succ]
      rw [hEq, hN, Submodule.mem_bot] at hx'
      rw [Submodule.mem_bot]
      exact Subtype.ext hx'

    let u₀ : ↥N'₀ →ₗ[A] ↥N₀ := u.restrict fun x hx => hx
    have hu₀ : Function.Injective u₀ := fun x y hxy => Subtype.ext (hu (congrArg Subtype.val hxy))
    let ū : (N' ⧸ N'₀) →ₗ[A] (N ⧸ N₀) := Submodule.mapQ N'₀ N₀ u le_rfl
    have hū : Function.Injective ū := by
      intro x y hxy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N'₀ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N'₀ y
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hxy
      rw [Submodule.Quotient.eq]
      change u (x - y) ∈ N₀
      rw [map_sub]; exact hxy

    have i₀ : Function.Injective (LinearMap.lTensor M u₀) := ih (↥N₀) hN₀ (↥N'₀) u₀ hu₀
    have iι : Function.Injective (LinearMap.lTensor M N₀.subtype) :=
      beta M h𝔪 N₀.subtype Subtype.val_injective fun a ha x => by
        rw [Submodule.range_subtype]; exact Submodule.smul_mem_smul ha trivial
    haveI : Module.Finite A (N ⧸ N₀) := inferInstance
    have iū : Function.Injective (LinearMap.lTensor M ū) :=
      beta M h𝔪 ū hū fun a ha x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N₀ x
        rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero N₀).2 (Submodule.smul_mem_smul ha trivial)]
        exact zero_mem _

    have hexT := lTensor_exact M (LinearMap.exact_subtype_mkQ N'₀) (Submodule.mkQ_surjective N'₀)
    intro x y hxy
    rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub] at hxy
    set d := x - y
    have h1 : LinearMap.lTensor M N'₀.mkQ d = 0 := by
      apply iū
      rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : ū.comp N'₀.mkQ = N₀.mkQ.comp u := by ext; rfl
      rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply, hxy, map_zero]
    obtain ⟨z, hz⟩ := (hexT d).1 h1
    have h2 : LinearMap.lTensor M u₀ z = 0 := by
      apply iι
      rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : N₀.subtype.comp u₀ = u.comp N'₀.subtype := by ext; rfl
      rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply, hz, hxy]
    have hz0 : z = 0 := i₀ (by rw [h2, map_zero])
    rw [← hz, hz0, map_zero]

end LocalFlatnessCriterion

namespace LocalFlatnessCriterion

theorem finite_tensor {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    (I : Type u) [AddCommGroup I] [Module A I] [Module.Finite A I] :
    Module.Finite B (M ⊗[A] I) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A I).fg_top
  let Ψ : (↥s → M) →ₗ[B] M ⊗[A] I :=
    { toFun := fun m => ∑ y : ↥s, m y ⊗ₜ[A] (y : I)
      map_add' := fun m m' => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun b m => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, TensorProduct.smul_tmul'] }
  refine Module.Finite.of_surjective Ψ ?_
  have key : ∀ z : I, ∀ m : M, ∃ v : ↥s → M, Ψ v = m ⊗ₜ[A] z := by
    intro z
    have hz : z ∈ Submodule.span A (s : Set I) := by rw [hs]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem y hy =>
      intro m
      refine ⟨fun y' => if y' = ⟨y, hy⟩ then m else 0, ?_⟩
      change ∑ y' : ↥s, (if y' = ⟨y, hy⟩ then m else 0) ⊗ₜ[A] (y' : I) = m ⊗ₜ[A] y
      rw [Finset.sum_eq_single (⟨y, hy⟩ : ↥s)]
      · simp
      · intro y' _ hne; rw [if_neg hne, TensorProduct.zero_tmul]
      · intro h; exact absurd (Finset.mem_univ _) h
    | zero => intro m; exact ⟨0, by rw [map_zero, TensorProduct.tmul_zero]⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      intro m
      obtain ⟨v₁, hv₁⟩ := h₁ m; obtain ⟨v₂, hv₂⟩ := h₂ m
      exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂, TensorProduct.tmul_add]⟩
    | smul a z _ h =>
      intro m
      obtain ⟨v, hv⟩ := h (a • m)
      exact ⟨v, by rw [hv, TensorProduct.smul_tmul, TensorProduct.tmul_smul]⟩
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero Ψ⟩
  | tmul m z => exact key z m
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add Ψ a b⟩

end LocalFlatnessCriterion

open LocalFlatnessCriterion in
theorem solution
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    (h : Function.Injective (LinearMap.rTensor M (maximalIdeal A).subtype)) :
    Module.Flat A M := by
  classical
  have h𝔪 : Function.Injective (LinearMap.lTensor M (maximalIdeal A).subtype) :=
    (LinearMap.lTensor_inj_iff_rTensor_inj M _).2 h
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx

  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A) (M := A) (I : Submodule A A)

  have hδ : ∀ n : ℕ, x ∈ (maximalIdeal A) ^ n • (⊤ : Submodule A (M ⊗[A] ↥I)) := by
    intro n
    set N := n + c with hNdef

    let KI : Submodule A ↥I := Submodule.comap I.subtype ((maximalIdeal A) ^ N)

    let ū : (↥I ⧸ KI) →ₗ[A] (A ⧸ (maximalIdeal A) ^ N) := Submodule.mapQ KI ((maximalIdeal A) ^ N) I.subtype le_rfl
    have hū : Function.Injective ū := by
      intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective KI a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective KI b
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hab
      rw [Submodule.Quotient.eq]
      change I.subtype (a - b) ∈ (maximalIdeal A) ^ N
      rw [map_sub]; exact hab
    have hkill : (maximalIdeal A) ^ N • (⊤ : Submodule A (A ⧸ (maximalIdeal A) ^ N)) = ⊥ := by
      rw [eq_bot_iff, Submodule.smul_le]
      intro r hr y _
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right y _ hr
    have hγ := gamma M h𝔪 N (A ⧸ (maximalIdeal A) ^ N) hkill (↥I ⧸ KI) ū hū

    have h1 : LinearMap.lTensor M KI.mkQ x = 0 := by
      apply hγ
      rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : ū.comp KI.mkQ = ((maximalIdeal A) ^ N).mkQ.comp I.subtype := by ext; rfl
      rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨z, hz⟩ := ((lTensor_exact M (LinearMap.exact_subtype_mkQ KI) (Submodule.mkQ_surjective KI)) x).1 h1

    have hKI : KI ≤ (maximalIdeal A) ^ n • (⊤ : Submodule A ↥I) := by
      intro k hk
      have hk' : (k : A) ∈ (maximalIdeal A) ^ N • (⊤ : Submodule A A) ⊓ (I : Submodule A A) := by
        refine ⟨?_, k.2⟩
        rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hk
      rw [hc N (by omega), show N - c = n by omega] at hk'
      have hle : (maximalIdeal A) ^ n • ((maximalIdeal A) ^ c • (⊤ : Submodule A A) ⊓ (I : Submodule A A)) ≤
          Submodule.map I.subtype ((maximalIdeal A) ^ n • ⊤) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
        exact Submodule.smul_mono le_rfl inf_le_right
      obtain ⟨k', hk'mem, hk'eq⟩ := hle hk'
      have : k' = k := Subtype.ext hk'eq
      rw [← this]; exact hk'mem

    rw [← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul m k =>
      rw [LinearMap.lTensor_tmul]
      have hk := hKI k.2

      refine Submodule.smul_induction_on (p := fun y => m ⊗ₜ[A] y ∈ (maximalIdeal A) ^ n • (⊤ : Submodule A (M ⊗[A] ↥I))) hk ?_ ?_
      · intro r hr y _
        rw [TensorProduct.tmul_smul]
        exact Submodule.smul_mem_smul hr trivial
      · intro y₁ y₂ h₁ h₂
        rw [TensorProduct.tmul_add]; exact add_mem h₁ h₂
    | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

  haveI : SMulCommClass A B M := IsScalarTower.to_smulCommClass
  haveI : Module.Finite A ↥I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  haveI : Module.Finite B (M ⊗[A] ↥I) := finite_tensor M ↥I
  have hKrull := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal B) (M := M ⊗[A] ↥I)
    (Ideal.IsPrime.ne_top inferInstance)
  have hmap : ∀ a ∈ maximalIdeal A, algebraMap A B a ∈ maximalIdeal B := by
    intro a ha
    by_contra hb
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hb
    exact ha (IsLocalHom.map_nonunit a hb)
  have hpow : ∀ (n : ℕ) (a : A), a ∈ (maximalIdeal A) ^ n → algebraMap A B a ∈ (maximalIdeal B) ^ n := by
    intro n a ha
    have : Ideal.map (algebraMap A B) ((maximalIdeal A) ^ n) ≤ (maximalIdeal B) ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_comap.2 (hmap a ha)) n
    exact this (Ideal.mem_map_of_mem _ ha)
  have hxB : ∀ n : ℕ, x ∈ ((maximalIdeal B) ^ n • (⊤ : Submodule B (M ⊗[A] ↥I))) := by
    intro n
    have hle : ∀ y : M ⊗[A] ↥I, y ∈ (maximalIdeal A) ^ n • (⊤ : Submodule A (M ⊗[A] ↥I)) →
        y ∈ ((maximalIdeal B) ^ n • (⊤ : Submodule B (M ⊗[A] ↥I))) := by
      intro y hy
      refine Submodule.smul_induction_on (p := fun y => y ∈ ((maximalIdeal B) ^ n • (⊤ : Submodule B (M ⊗[A] ↥I)))) hy ?_ ?_
      · intro r hr w _
        have : r • w = (algebraMap A B r) • w := (algebraMap_smul B r w).symm
        rw [this]
        exact Submodule.smul_mem_smul (hpow n r hr) trivial
      · intro y₁ y₂ h₁ h₂; exact add_mem h₁ h₂
    exact hle x (hδ n)
  have : x ∈ (⨅ i : ℕ, (maximalIdeal B) ^ i • (⊤ : Submodule B (M ⊗[A] ↥I))) := (Submodule.mem_iInf _).2 hxB
  rw [hKrull] at this
  exact this
end S_Module_flat_of_maximalIdeal_rTensor_injective_of_isLocalHom
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct IsLocalRing

universe u

theorem Module.flat_of_maximalIdeal_rTensor_injective_of_isLocalHom
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    (h : Function.Injective (LinearMap.rTensor M (maximalIdeal A).subtype)) :
    Module.Flat A M := by p2m_exact_reverting @_root_.FermatProofs.S_Module_flat_of_maximalIdeal_rTensor_injective_of_isLocalHom.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TensorProduct

universe u

namespace StalkQuotientRetraction

theorem epi_stalkMap_of_mono {M S : Scheme.{u}} (ϖ : M ⟶ S) [Mono ϖ] (x : M) : Epi (ϖ.stalkMap x) := by
  constructor
  intro T g₁ g₂ h
  have h1 : (Spec.map g₁ ≫ M.fromSpecStalk x) ≫ ϖ = (Spec.map g₂ ≫ M.fromSpecStalk x) ≫ ϖ := by
    simp only [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, h]
  have h2 : Spec.map g₁ ≫ M.fromSpecStalk x = Spec.map g₂ ≫ M.fromSpecStalk x := (cancel_mono ϖ).mp h1
  exact Spec.map_injective ((cancel_mono (M.fromSpecStalk x)).mp h2)

theorem exists_stalkHom_of_apply_closedPoint_eq {M : Scheme.{u}} {T : CommRingCat.{u}} [IsLocalRing T]
    (g : Spec T ⟶ M) (x : M) (hx : g.base (closedPoint T) = x) :
    ∃ ψ : M.presheaf.stalk x ⟶ T, IsLocalHom ψ.hom ∧ Spec.map ψ ≫ M.fromSpecStalk x = g := by
  subst hx
  exact ⟨Scheme.stalkClosedPointTo g, inferInstance, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩

theorem specMap_comp_fromSpecStalk_closedPoint {M : Scheme.{u}} {T : CommRingCat.{u}} [IsLocalRing T] {x : M}
    (ψ : M.presheaf.stalk x ⟶ T) [IsLocalHom ψ.hom] :
    (Spec.map ψ ≫ M.fromSpecStalk x).base (closedPoint T) = x := by
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  have : (Spec.map ψ).base (closedPoint T) = closedPoint (M.presheaf.stalk x) := IsLocalRing.comap_closedPoint ψ.hom
  rw [this]
  exact Scheme.fromSpecStalk_closedPoint

section Quotients

variable (A : Type u) [CommRing A] [IsLocalRing A]

theorem maximalIdeal_pow_ne_top (n : ℕ) : maximalIdeal A ^ (n + 1) ≠ ⊤ := fun htop =>
  Ideal.IsPrime.ne_top' (I := maximalIdeal A) (top_le_iff.mp (htop ▸ Ideal.pow_le_self (Nat.succ_ne_zero n)))

scoped instance nontrivial_quot (n : ℕ) : Nontrivial (A ⧸ maximalIdeal A ^ (n + 1)) :=
  Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal_pow_ne_top A n)

scoped instance isLocalRing_quot (n : ℕ) : IsLocalRing (A ⧸ maximalIdeal A ^ (n + 1)) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem eq_maximalIdeal_of_pow_le {n : ℕ} (hn : n ≠ 0) (P : Ideal A) [P.IsPrime] (h : maximalIdeal A ^ n ≤ P) :
    P = maximalIdeal A :=
  ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le Ideal.IsPrime.ne_top'
    ((Ideal.IsPrime.pow_le_iff hn).mp h)).symm

theorem isMaximal_map_maximalIdeal (n : ℕ) :
    ((maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)))).IsMaximal := by
  refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    (IsLocalRing.maximalIdeal.isMaximal A)).resolve_left fun htop => ?_
  have := congrArg (Ideal.comap (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)))) htop
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_of_le_left (Ideal.pow_le_self (Nat.succ_ne_zero n))] at this
  exact Ideal.IsPrime.ne_top' this

theorem isMaximal_of_isPrime_quot (n : ℕ) (P : Ideal (A ⧸ maximalIdeal A ^ (n + 1))) (hP : P.IsPrime) : P.IsMaximal := by
  have hc : P.comap (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))) = maximalIdeal A := by
    apply eq_maximalIdeal_of_pow_le A (Nat.succ_ne_zero n)
    intro a ha
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Ideal.zero_mem _
  have hP' : P = (P.comap (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)))).map (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P).symm
  rw [hc] at hP'
  rw [hP']
  exact isMaximal_map_maximalIdeal A n

scoped instance isArtinianRing_quot [IsNoetherianRing A] (n : ℕ) : IsArtinianRing (A ⧸ maximalIdeal A ^ (n + 1)) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  exact fun P hP => isMaximal_of_isPrime_quot A n P hP

theorem maximalIdeal_quot (n : ℕ) :
    maximalIdeal (A ⧸ maximalIdeal A ^ (n + 1)) = (maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))) :=
  (IsLocalRing.eq_maximalIdeal (isMaximal_map_maximalIdeal A n)).symm

private theorem _root_.StalkQuotientRetraction.factor_surjective (n : ℕ) :
    Function.Surjective (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : maximalIdeal A ^ (n + 1 + 1) ≤ maximalIdeal A ^ (n + 1))) :=
  Ideal.Quotient.factor_surjective _

p2m_export "StalkQuotientRetraction" "factor_surjective"
theorem ker_factor (n : ℕ) :
    RingHom.ker (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : maximalIdeal A ^ (n + 1 + 1) ≤ maximalIdeal A ^ (n + 1))) =
      (maximalIdeal A ^ (n + 1)).map (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1 + 1))) := by
  ext y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · exact fun h => ⟨a, h, rfl⟩
  · rintro ⟨b, hb, hab⟩
    rw [Ideal.Quotient.eq] at hab
    have : a = b - (b - a) := by ring
    rw [this]
    exact Ideal.sub_mem _ hb (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) hab)

theorem ker_factor_mul_maximalIdeal (n : ℕ) :
    RingHom.ker (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : maximalIdeal A ^ (n + 1 + 1) ≤ maximalIdeal A ^ (n + 1))) *
      maximalIdeal (A ⧸ maximalIdeal A ^ (n + 1 + 1)) = ⊥ := by
  rw [ker_factor, maximalIdeal_quot A (n + 1), ← Ideal.map_mul, ← pow_succ, Ideal.map_quotient_self]

end Quotients

end StalkQuotientRetraction
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

namespace StalkQuotientRetraction

theorem exists_retraction_succ {R : Type u} [CommRing R] {M : Scheme.{u}} (ϖ : M ⟶ Spec (CommRingCat.of R)) [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p * maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of R)) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m)
    (x : M) (n : ℕ) [IsNoetherianRing ((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x))]
    (ψ : M.presheaf.stalk x ⟶ CommRingCat.of (↑((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) ⧸ maximalIdeal ↑((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) ^ (n + 1))) [IsLocalHom ψ.hom]
    (hψ : ϖ.stalkMap x ≫ ψ = CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal ↑((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) ^ (n + 1)))) :
    ∃ ψ' : M.presheaf.stalk x ⟶ CommRingCat.of (↑((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) ⧸ maximalIdeal ↑((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) ^ (n + 1 + 1)),
      IsLocalHom ψ'.hom ∧ ϖ.stalkMap x ≫ ψ' = CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal ↑((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) ^ (n + 1 + 1))) := by

  set A : CommRingCat.{u} := ((Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x)) with hA
  let q : ∀ k : ℕ, ↑A →+* ↑A ⧸ maximalIdeal ↑A ^ k := fun k => Ideal.Quotient.mk _
  let p : ↑A ⧸ maximalIdeal ↑A ^ (n + 1 + 1) →+* ↑A ⧸ maximalIdeal ↑A ^ (n + 1) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : maximalIdeal ↑A ^ (n + 1 + 1) ≤ maximalIdeal ↑A ^ (n + 1))
  have hpq : p.comp (q (n + 1 + 1)) = q (n + 1) := Ideal.Quotient.factor_comp_mk _
  haveI : IsLocalHom p := IsLocalHom.of_surjective p (factor_surjective (↑A) n)

  let ι : CommRingCat.of R ⟶ A := StructureSheaf.toStalk R (ϖ.base x)
  have hfrom : (Spec (CommRingCat.of R)).fromSpecStalk (ϖ.base x) = Spec.map ι := Spec.fromSpecStalk_eq' _ _

  let s : Spec (CommRingCat.of (↑A ⧸ maximalIdeal ↑A ^ (n + 1 + 1))) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (ι ≫ CommRingCat.ofHom (q (n + 1 + 1)))
  let m : Spec (CommRingCat.of (↑A ⧸ maximalIdeal ↑A ^ (n + 1))) ⟶ M := Spec.map ψ ≫ M.fromSpecStalk x
  have hsq : m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s := by
    simp only [m, s, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, hfrom, ← Spec.map_comp, hψ]
    congr 1
  obtain ⟨m', hm'1, hm'2⟩ := h _ _ p (factor_surjective (↑A) n) (ker_factor_mul_maximalIdeal (↑A) n) s m hsq

  have hcl : m'.base (closedPoint (↑A ⧸ maximalIdeal ↑A ^ (n + 1 + 1))) = x := by
    have h1 : (Spec.map (CommRingCat.ofHom p)).base (closedPoint (↑A ⧸ maximalIdeal ↑A ^ (n + 1))) =
        closedPoint (↑A ⧸ maximalIdeal ↑A ^ (n + 1 + 1)) := IsLocalRing.comap_closedPoint p
    rw [← h1, ← TopCat.comp_app, ← Scheme.Hom.comp_base, hm'2]
    exact specMap_comp_fromSpecStalk_closedPoint ψ
  obtain ⟨ψ', hloc, hψ'⟩ := exists_stalkHom_of_apply_closedPoint_eq m' x hcl
  refine ⟨ψ', hloc, ?_⟩

  have key : ι ≫ (ϖ.stalkMap x ≫ ψ') = ι ≫ CommRingCat.ofHom (q (n + 1 + 1)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← hfrom, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hψ',
      hm'1]

  letI : Algebra R ↑A := (ι.hom).toAlgebra
  haveI : IsLocalization.AtPrime (↑A) (ϖ.base x).asIdeal := StructureSheaf.IsLocalization.to_stalk R (ϖ.base x)
  have := IsLocalization.ringHom_ext (S := ↑A) ((ϖ.base x).asIdeal.primeCompl)
    (j := (ϖ.stalkMap x ≫ ψ').hom) (k := (CommRingCat.ofHom (q (n + 1 + 1))).hom)
    (congrArg CommRingCat.Hom.hom key)
  exact CommRingCat.hom_ext this

end StalkQuotientRetraction
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

namespace StalkQuotientRetraction

theorem isNoetherianRing_stalk {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ↥(Spec (CommRingCat.of R))) :
    IsNoetherianRing ((Spec (CommRingCat.of R)).presheaf.stalk p) := by
  letI : Algebra R ↑((Spec (CommRingCat.of R)).presheaf.stalk p) := (StructureSheaf.toStalk R p).hom.toAlgebra
  haveI : IsLocalization.AtPrime (↑((Spec (CommRingCat.of R)).presheaf.stalk p)) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  exact IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance

end StalkQuotientRetraction
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

namespace FlatStalkMapOfLifting

section separated

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

theorem maximalIdeal_pow_smul_top_le_restrictScalars (P : Type*) [AddCommGroup P] [Module A P]
    [Module B P] [IsScalarTower A B P] (k : ℕ) :
    ((maximalIdeal A) ^ k • ⊤ : Submodule A P) ≤
      ((maximalIdeal B) ^ k • ⊤ : Submodule B P).restrictScalars A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Submodule.mul_smul]
    refine Submodule.smul_le.mpr fun a ha x hx => ?_
    have hx' := ih hx
    rw [Submodule.restrictScalars_mem] at hx' ⊢
    rw [← algebraMap_smul B a x, pow_succ', Submodule.mul_smul]
    exact Submodule.smul_mem_smul (map_nonunit (algebraMap A B) a ha) hx'

variable [IsNoetherianRing B]

theorem iInf_maximalIdeal_pow_smul_eq_bot_of_isLocalHom (P : Type*) [AddCommGroup P]
    [Module A P] [Module B P] [IsScalarTower A B P] [Module.Finite B P] :
    (⨅ k : ℕ, (maximalIdeal A) ^ k • ⊤ : Submodule A P) = ⊥ := by
  have hB := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := P) (maximalIdeal B)
    (maximalIdeal.isMaximal B).ne_top
  rw [eq_bot_iff]
  intro x hx
  have hx' : x ∈ (⨅ k : ℕ, (maximalIdeal B) ^ k • ⊤ : Submodule B P) := by
    rw [Submodule.mem_iInf] at hx ⊢
    intro k
    exact (Submodule.restrictScalars_mem A ((maximalIdeal B) ^ k • ⊤ : Submodule B P) x).mp
      (maximalIdeal_pow_smul_top_le_restrictScalars P k (hx k))
  rw [hB] at hx'
  simpa using hx'

end separated
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

theorem finite_lTensor {A : Type u} (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] :
    Module.Finite B (M ⊗[A] P) :=
  Module.Finite.equiv (AlgebraTensorModule.cancelBaseChange A B B M P)

theorem iInf_maximalIdeal_pow_smul_tensor_eq_bot {A : Type u} (B : Type u)
    [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [IsNoetherianRing B]
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] :
    (⨅ k : ℕ, (maximalIdeal A) ^ k • ⊤ : Submodule A (M ⊗[A] P)) = ⊥ :=
  haveI := finite_lTensor (A := A) B M P
  iInf_maximalIdeal_pow_smul_eq_bot_of_isLocalHom (B := B) (M ⊗[A] P)

section core

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

lemma map_mem_smul_top {P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (g : P →ₗ[A] Q) {I : Ideal A} {p : P} (hp : p ∈ (I • ⊤ : Submodule A P)) :
    g p ∈ (I • ⊤ : Submodule A Q) := by
  have := Submodule.mem_map_of_mem (f := g) hp
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

lemma mem_pow_smul_top_of_coe_mem (I : Ideal A) (k : ℕ) (m : I) (hm : (m : A) ∈ I ^ k * I) :
    m ∈ (I ^ k • ⊤ : Submodule A I) := by
  have h' : (m : A) ∈ Submodule.map I.subtype (I ^ k • ⊤ : Submodule A I) := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top, Ideal.smul_eq_mul]
    exact hm
  obtain ⟨m', hm', heq⟩ := h'
  have : m' = m := Subtype.ext heq
  exact this ▸ hm'

variable [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

theorem lTensor_maximalIdeal_subtype_injective
    (hI : ∀ k : ℕ, ∀ b : B, ∃ a : A,
      b - algebraMap A B a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A B))
    (hII : ∀ k : ℕ, ∀ a : A,
      algebraMap A B a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A B) → a ∈ maximalIdeal A ^ k) :
    Function.Injective (LinearMap.lTensor B (maximalIdeal A).subtype) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  let μ : B ⊗[A] maximalIdeal A →ₗ[A] B :=
    (TensorProduct.rid A B).toLinearMap ∘ₗ LinearMap.lTensor B (maximalIdeal A).subtype
  have hμ : ∀ (b : B) (m : maximalIdeal A), μ (b ⊗ₜ m) = (m : A) • b := fun b m => by
    simp [μ]
  have hx0 : μ x = 0 := by
    simp only [μ, LinearMap.coe_comp, Function.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  suffices hall : ∀ k : ℕ, x ∈ (maximalIdeal A ^ k • ⊤ : Submodule A (B ⊗[A] maximalIdeal A)) by
    have hmem : x ∈ (⨅ k : ℕ, (maximalIdeal A) ^ k • ⊤ : Submodule A (B ⊗[A] maximalIdeal A)) :=
      (Submodule.mem_iInf _).mpr hall
    rwa [iInf_maximalIdeal_pow_smul_tensor_eq_bot B B (maximalIdeal A)] at hmem
  intro k

  have claim1 : ∀ y : B ⊗[A] maximalIdeal A, ∃ m : maximalIdeal A,
      y - (1 : B) ⊗ₜ m ∈ (maximalIdeal A ^ (k + 1) • ⊤ : Submodule A (B ⊗[A] maximalIdeal A)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b m =>
      obtain ⟨a, ha⟩ := hI (k + 1) b
      refine ⟨a • m, ?_⟩
      have : b ⊗ₜ[A] m - (1 : B) ⊗ₜ[A] (a • m) = (b - algebraMap A B a) ⊗ₜ[A] m := by
        rw [TensorProduct.sub_tmul, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
      rw [this]
      exact map_mem_smul_top ((TensorProduct.mk A B (maximalIdeal A)).flip m) ha
    | add y z hy hz =>
      obtain ⟨m₁, h₁⟩ := hy
      obtain ⟨m₂, h₂⟩ := hz
      refine ⟨m₁ + m₂, ?_⟩
      have : y + z - (1 : B) ⊗ₜ[A] (m₁ + m₂) = (y - (1 : B) ⊗ₜ m₁) + (z - (1 : B) ⊗ₜ m₂) := by
        rw [tmul_add]; abel
      rw [this]
      exact Submodule.add_mem _ h₁ h₂
  obtain ⟨m, hm⟩ := claim1 x

  have h1m : μ ((1 : B) ⊗ₜ m) ∈ (maximalIdeal A ^ (k + 1) • ⊤ : Submodule A B) := by
    have : μ ((1 : B) ⊗ₜ m) = μ x - μ (x - (1 : B) ⊗ₜ m) := by rw [map_sub]; abel
    rw [this, hx0, zero_sub]
    exact Submodule.neg_mem _ (map_mem_smul_top μ hm)
  rw [hμ, ← Algebra.algebraMap_eq_smul_one] at h1m
  have hmk : (m : A) ∈ maximalIdeal A ^ (k + 1) := hII (k + 1) m h1m
  have h1mem : (1 : B) ⊗ₜ[A] m ∈
      (maximalIdeal A ^ k • ⊤ : Submodule A (B ⊗[A] maximalIdeal A)) := by
    have hm' : m ∈ (maximalIdeal A ^ k • ⊤ : Submodule A (maximalIdeal A)) :=
      mem_pow_smul_top_of_coe_mem (maximalIdeal A) k m (by rw [← pow_succ]; exact hmk)
    exact map_mem_smul_top (TensorProduct.mk A B (maximalIdeal A) 1) hm'
  have hsplit : x = (x - (1 : B) ⊗ₜ m) + (1 : B) ⊗ₜ m := by abel
  rw [hsplit]
  refine Submodule.add_mem _ ?_ h1mem
  exact Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ k)) le_rfl hm

theorem flat_of_approx
    (hI : ∀ k : ℕ, ∀ b : B, ∃ a : A,
      b - algebraMap A B a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A B))
    (hII : ∀ k : ℕ, ∀ a : A,
      algebraMap A B a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A B) → a ∈ maximalIdeal A ^ k) :
    Module.Flat A B :=
  Module.flat_of_maximalIdeal_rTensor_injective_of_isLocalHom (A := A) (B := B) B
    ((LinearMap.lTensor_inj_iff_rTensor_inj B _).mp (lTensor_maximalIdeal_subtype_injective hI hII))

end core
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

section retraction

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem approx_of_isEpi_of_retraction [Algebra.IsEpi A B] (I : Ideal A)
    (ψ : B →+* A ⧸ I) (hψ : ψ.comp (algebraMap A B) = Ideal.Quotient.mk I) :
    (∀ b : B, ∃ a : A, b - algebraMap A B a ∈ (I • ⊤ : Submodule A B)) ∧
    (∀ a : A, algebraMap A B a ∈ (I • ⊤ : Submodule A B) → a ∈ I) := by
  set J : Ideal B := I.map (algebraMap A B) with hJ
  have hIJ : ∀ b : B, b ∈ (I • ⊤ : Submodule A B) ↔ b ∈ J := fun b => by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  have hψa : ∀ a : A, ψ (algebraMap A B a) = Ideal.Quotient.mk I a := fun a =>
    RingHom.congr_fun hψ a
  have hJψ : ∀ b ∈ J, ψ b = 0 := by
    have : J ≤ RingHom.ker ψ := by
      rw [hJ, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hψa, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    exact fun b hb => this hb
  constructor
  · intro b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ b)
    refine ⟨a, ?_⟩
    rw [hIJ]
    refine (Ideal.Quotient.eq (I := J)).mp ?_
    let ι : A ⧸ I →+* B ⧸ J := Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map
    let g₁ : B →ₐ[A] B ⧸ J := Ideal.Quotient.mkₐ A J
    let g₂ : B →ₐ[A] B ⧸ J :=
      { toRingHom := ι.comp ψ
        commutes' := fun r => by
          change ι (ψ (algebraMap A B r)) = algebraMap A (B ⧸ J) r
          rw [hψa]
          simp only [ι, Ideal.quotientMap_mk, Ideal.Quotient.mk_algebraMap] }
    have key : (1 : B) ⊗ₜ[A] b = b ⊗ₜ[A] 1 :=
      (Algebra.isEpi_iff_forall_one_tmul_eq A B).mp inferInstance b
    have hlift := congrArg (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => .all _ _)) key
    simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] at hlift

    have h2 : g₂ b = ι (ψ b) := rfl
    have h1 : g₁ b = Ideal.Quotient.mk J b := rfl
    rw [h1, h2, ← ha] at hlift
    rw [← hlift]
    exact (Ideal.quotientMap_mk (J := I) (I := J) (f := algebraMap A B)
      (H := Ideal.le_comap_map) (x := a)).symm
  · intro a ha
    rw [hIJ] at ha
    have := hJψ _ ha
    rwa [hψa, Ideal.Quotient.eq_zero_iff_mem] at this

end retraction
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

section fieldEpi

theorem surjective_algebraMap_of_isEpi_of_field (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsEpi K L] : Function.Surjective (algebraMap K L) := by
  intro a
  have key : (1 : L) ⊗ₜ[K] a = a ⊗ₜ[K] 1 :=
    (Algebra.isEpi_iff_forall_one_tmul_eq K L).mp inferInstance a
  let W : Submodule K L := Submodule.span K {(1 : L)}
  have h1 : W.mkQ 1 = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_span_singleton_self _)
  have h3 : (1 : L) ⊗ₜ[K] W.mkQ a = 0 := by
    have e1 : LinearMap.lTensor L W.mkQ ((1 : L) ⊗ₜ[K] a) = (1 : L) ⊗ₜ[K] W.mkQ a :=
      LinearMap.lTensor_tmul _ _ _ _
    have e2 : LinearMap.lTensor L W.mkQ (a ⊗ₜ[K] (1 : L)) = 0 := by
      rw [LinearMap.lTensor_tmul, h1, tmul_zero]
    rw [← e1, key, e2]
  have hinj : Function.Injective (LinearMap.rTensor (L ⧸ W) (Algebra.linearMap K L)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap K L).injective
  have h5 : (1 : K) ⊗ₜ[K] W.mkQ a = 0 := by
    apply hinj
    rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, map_zero]
    exact h3
  have h6 : W.mkQ a = 0 := by
    have := congrArg (TensorProduct.lid K (L ⧸ W)) h5
    rwa [TensorProduct.lid_tmul, one_smul, map_zero] at this
  have h7 : a ∈ W := (Submodule.Quotient.mk_eq_zero W).mp h6
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h7
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

theorem residueField_algebraMap_bijective_of_isEpi [Algebra.IsEpi A B] :
    Function.Bijective (algebraMap (ResidueField A) (ResidueField B)) := by
  refine ⟨(algebraMap (ResidueField A) (ResidueField B)).injective, ?_⟩

  have hAB : Epi (CommRingCat.ofHom (algebraMap A B)) := CommRingCat.epi_iff_epi.mpr inferInstance
  have hresB : Epi (CommRingCat.ofHom (residue B)) :=
    ConcreteCategory.epi_of_surjective _ residue_surjective
  have hcomp : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (residue B) =
      CommRingCat.ofHom (residue A) ≫
        CommRingCat.ofHom (algebraMap (ResidueField A) (ResidueField B)) := by
    ext a
    rfl
  have hepi : Epi (CommRingCat.ofHom (residue A) ≫
      CommRingCat.ofHom (algebraMap (ResidueField A) (ResidueField B))) := by
    rw [← hcomp]
    exact epi_comp _ _
  have : Epi (CommRingCat.ofHom (algebraMap (ResidueField A) (ResidueField B))) :=
    epi_of_epi (CommRingCat.ofHom (residue A)) _
  haveI : Algebra.IsEpi (ResidueField A) (ResidueField B) := CommRingCat.epi_iff_epi.mp this
  exact surjective_algebraMap_of_isEpi_of_field (ResidueField A) (ResidueField B)

theorem exists_retraction_one [Algebra.IsEpi A B] :
    ∃ ψ : B →+* A ⧸ maximalIdeal A ^ 1,
      IsLocalHom ψ ∧ ψ.comp (algebraMap A B) = Ideal.Quotient.mk _ := by
  let e : ResidueField A ≃+* ResidueField B :=
    RingEquiv.ofBijective _ residueField_algebraMap_bijective_of_isEpi
  let q : ResidueField A ≃+* A ⧸ maximalIdeal A ^ 1 :=
    Ideal.quotEquivOfEq (pow_one (maximalIdeal A)).symm
  let ψ : B →+* A ⧸ maximalIdeal A ^ 1 :=
    q.toRingHom.comp (e.symm.toRingHom.comp (residue B))
  have hψa : ∀ a : A, ψ (algebraMap A B a) = Ideal.Quotient.mk _ a := fun a => by
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    have : e.symm (residue B (algebraMap A B a)) = residue A a := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [this]
    rfl
  haveI : Nontrivial (A ⧸ maximalIdeal A ^ 1) :=
    Ideal.Quotient.nontrivial_iff.mpr (by rw [pow_one]; exact (maximalIdeal.isMaximal A).ne_top)
  refine ⟨ψ, ⟨fun b hb => ?_⟩, RingHom.ext hψa⟩
  by_contra hnu
  have hb0 : residue B b = 0 := (residue_eq_zero_iff b).mpr ((mem_maximalIdeal b).mpr hnu)
  have : ψ b = 0 := by
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hb0, map_zero]
  rw [this] at hb
  exact not_isUnit_zero hb

end fieldEpi
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

section assembly

theorem flat_stalkMap {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Scheme.{u}}
    (ϖ : M ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p →
      RingHom.ker p * maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of R)) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m)
    (x : M) : (ϖ.stalkMap x).hom.Flat := by
  set A : CommRingCat.{u} := (Spec (CommRingCat.of R)).presheaf.stalk (ϖ.base x) with hA
  set B : CommRingCat.{u} := M.presheaf.stalk x with hB
  haveI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian ϖ
  haveI : IsNoetherianRing B := inferInstance
  haveI : IsNoetherianRing A := inferInstance
  letI : Algebra A B := (ϖ.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (ϖ.stalkMap x).hom)
  haveI : Algebra.IsEpi A B :=
    CommRingCat.epi_iff_epi.mp (StalkQuotientRetraction.epi_stalkMap_of_mono ϖ x)

  have tower : ∀ n : ℕ, ∃ ψ : (B : Type u) →+* (A ⧸ maximalIdeal A ^ (n + 1)),
      IsLocalHom ψ ∧ ψ.comp (algebraMap A B) = Ideal.Quotient.mk _ := by
    intro n
    induction n with
    | zero => exact exists_retraction_one
    | succ n ih =>
      obtain ⟨ψ, hψl, hψ⟩ := ih
      haveI : IsLocalHom (CommRingCat.ofHom ψ).hom := hψl
      obtain ⟨ψ', hψ'l, hψ'⟩ := StalkQuotientRetraction.exists_retraction_succ ϖ h x n (CommRingCat.ofHom ψ)
        (by ext b; exact RingHom.congr_fun hψ b)
      exact ⟨ψ'.hom, hψ'l, by ext a; exact congrArg (fun φ => φ.hom a) hψ'⟩
  have happrox : ∀ k : ℕ,
      (∀ b : B, ∃ a : A, b - algebraMap A B a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A B)) ∧
      (∀ a : A, algebraMap A B a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A B) →
        a ∈ maximalIdeal A ^ k) := by
    intro k
    cases k with
    | zero =>
      refine ⟨fun b => ⟨0, ?_⟩, fun a _ => ?_⟩
      · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact Submodule.mem_top
      · rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
    | succ k =>
      obtain ⟨ψ, -, hψ⟩ := tower k
      exact approx_of_isEpi_of_retraction (maximalIdeal A ^ (k + 1)) ψ hψ
  exact flat_of_approx (fun k => (happrox k).1) (fun k => (happrox k).2)

end assembly
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

end FlatStalkMapOfLifting
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.StalkQuotientRetraction"

open FlatStalkMapOfLifting in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Scheme.{u}} (ϖ : M ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p * maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of R)) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m) :
    IsOpenImmersion ϖ := by
  haveI : Flat ϖ := Flat.of_stalkMap ϖ fun x => flat_stalkMap ϖ h x
  exact IsOpenImmersion.of_flat_of_mono ϖ
end S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u

theorem AlgebraicGeometry.isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Scheme.{u}} (ϖ : M ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p * maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of R)) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m) :
    IsOpenImmersion ϖ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u

theorem solution
    {X M : Scheme.{u}} [IsLocallyNoetherian X] (ϖ : M ⟶ X) [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p * maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ X) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m) :
    IsOpenImmersion ϖ := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsOpenImmersion) (fun U : X.affineOpens => (U : X.Opens))
    (iSup_affineOpens_eq_top X)
  intro U
  haveI : IsNoetherianRing Γ(X, (U : X.Opens)) := IsLocallyNoetherian.component_noetherian U
  let e : (↑(U : X.Opens) : Scheme.{u}) ≅ Spec Γ(X, (U : X.Opens)) := U.2.isoSpec
  haveI : Mono (ϖ ∣_ (U : X.Opens)) :=
    mono_of_mono_fac (morphismRestrict_ι ϖ (U : X.Opens))
  haveI : Mono (ϖ ∣_ (U : X.Opens) ≫ e.hom) := mono_comp _ _
  haveI : LocallyOfFinitePresentation (ϖ ∣_ (U : X.Opens) ≫ e.hom) := inferInstance
  have key : IsOpenImmersion (ϖ ∣_ (U : X.Opens) ≫ e.hom) := by
    refine AlgebraicGeometry.isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing
      (ϖ ∣_ (U : X.Opens) ≫ e.hom) ?_
    intro T' T _ _ _ _ _ p hp hsmall s m hm
    obtain ⟨m₁, hm₁, hm₂⟩ := h T' T p hp hsmall (s ≫ e.inv ≫ (U : X.Opens).ι) (m ≫ (ϖ ⁻¹ᵁ (U : X.Opens)).ι) (by
      rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ← Category.assoc]
      have : m ≫ ϖ ∣_ (U : X.Opens) = (Spec.map (CommRingCat.ofHom p) ≫ s) ≫ e.inv := by
        rw [← hm, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [this, Category.assoc, Category.assoc])
    have hrange : Set.range m₁.base ⊆ Set.range (ϖ ⁻¹ᵁ (U : X.Opens)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      show ϖ.base (m₁.base t) ∈ (U : X.Opens)
      have ht : ϖ.base (m₁.base t) = (U : X.Opens).ι.base (e.inv.base (s.base t)) := by
        have := congrArg (fun φ => φ.base t) hm₁
        simpa using this
      rw [ht]
      exact (e.inv.base (s.base t)).2
    refine ⟨IsOpenImmersion.lift (ϖ ⁻¹ᵁ (U : X.Opens)).ι m₁ hrange, ?_, ?_⟩
    · haveI : Mono (e.inv ≫ (U : X.Opens).ι) := mono_comp _ _
      apply (cancel_mono (e.inv ≫ (U : X.Opens).ι)).1
      rw [Category.assoc, Category.assoc, e.hom_inv_id_assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac, hm₁]
    · apply (cancel_mono (ϖ ⁻¹ᵁ (U : X.Opens)).ι).1
      rw [Category.assoc, IsOpenImmersion.lift_fac, hm₂]
  exact IsOpenImmersion.of_comp (ϖ ∣_ (U : X.Opens)) e.hom
end S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing IsLocalRing"

universe u

theorem AlgebraicGeometry.isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian
    {X M : Scheme.{u}} [IsLocallyNoetherian X] (ϖ : M ⟶ X) [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p * maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ X) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m) :
    IsOpenImmersion ϖ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace ClopenImmersionWithSection

universe u

theorem eq_univ_of_isClopen_of_section {X S : Scheme.{u}} (g : X ⟶ S) (Z : Set X) (hZ : IsClopen Z)
    (hconn : ∀ s : S, _root_.IsPreconnected (g.base ⁻¹' {s}))
    (σ : S ⟶ X) (hσ : σ ≫ g = 𝟙 S) (hσZ : ∀ s : S, σ.base s ∈ Z) : Z = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have exists_place_above₆ : (g.base ⁻¹' {g.base x}) ⊆ Z := by
    refine (hconn (g.base x)).subset_isClopen hZ ⟨σ.base (g.base x), ?_, hσZ _⟩
    show g.base (σ.base (g.base x)) = g.base x
    have := congrArg (fun φ => φ.base (g.base x)) hσ
    simpa using this
  exact exists_place_above₆ (Set.mem_preimage.2 rfl)

end ClopenImmersionWithSection

theorem solution
    {X Y Z : Scheme} (p : X ⟶ Y) (hconn : ∀ y : Y, _root_.IsConnected (p.base ⁻¹' {y}))
    (e : Y ⟶ X) (he : e ≫ p = 𝟙 Y)
    (ι : Z ⟶ X) [IsOpenImmersion ι] [IsClosedImmersion ι]
    (hZ : ∃ e₀ : Y ⟶ Z, e₀ ≫ ι = e) :
    IsIso ι := by
  obtain ⟨e₀, he₀⟩ := hZ
  have hrange : Set.range ι.base = Set.univ := by
    refine ClopenImmersionWithSection.eq_univ_of_isClopen_of_section p (Set.range ι.base)
      ⟨ι.isClosedEmbedding.isClosed_range, ι.isOpenEmbedding.isOpen_range⟩
      (fun y => (hconn y).isPreconnected) e he (fun y => ?_)
    refine ⟨e₀.base y, ?_⟩
    have := congrArg (fun φ => φ.base y) he₀
    simpa using this
  haveI : Surjective ι := ⟨Set.range_eq_univ.1 hrange⟩
  exact (isIso_iff_isOpenImmersion_and_surjective ι).mpr ⟨inferInstance, inferInstance⟩
end S_AlgebraicGeometry_isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres
    {X Y Z : Scheme} (p : X ⟶ Y) (hconn : ∀ y : Y, _root_.IsConnected (p.base ⁻¹' {y}))
    (e : Y ⟶ X) (he : e ≫ p = 𝟙 Y)
    (ι : Z ⟶ X) [IsOpenImmersion ι] [IsClosedImmersion ι]
    (hZ : ∃ e₀ : Y ⟶ Z, e₀ ≫ ι = e) :
    IsIso ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isPullback_lift_fst_comp_fst_snd_comp_fst_prodStr

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {S R : Type} [CommRing S] [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (σ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) :
    IsPullback
      (pullback.lift (pullback.fst (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
        (pullback.snd (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
        (by rw [Category.assoc, Category.assoc, (IsPullback.of_hasPullback f σ).w, ← Category.assoc, pullback.condition,
          Category.assoc]))
      (pullback.fst (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.snd f σ)
      (pullback.fst f f ≫ f) σ := by
  have hg : IsPullback (pullback.fst f σ) (pullback.snd f σ) f σ := IsPullback.of_hasPullback f σ
  have s₁ : IsPullback (pullback.snd (pullback.snd f σ) (pullback.snd f σ)) (pullback.fst (pullback.snd f σ) (pullback.snd f σ))
      (pullback.snd f σ) (pullback.snd f σ) := (IsPullback.of_hasPullback _ _).flip
  have s : IsPullback (pullback.snd (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
      (pullback.fst (pullback.snd f σ) (pullback.snd f σ)) f (pullback.fst f σ ≫ f) := by
    rw [hg.w]
    exact s₁.paste_horiz hg
  have s' : IsPullback
      (pullback.lift (pullback.fst (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
        (pullback.snd (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
        (by rw [Category.assoc, Category.assoc, (IsPullback.of_hasPullback f σ).w, ← Category.assoc, pullback.condition,
          Category.assoc]) ≫ pullback.snd f f)
      (pullback.fst (pullback.snd f σ) (pullback.snd f σ)) f (pullback.fst f σ ≫ f) := by
    rwa [pullback.lift_snd]
  have step1 := IsPullback.of_right s' (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f f).flip
  exact step1.paste_vert hg
end S_AlgebraicGeometry_isPullback_lift_fst_comp_fst_snd_comp_fst_prodStr
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.isPullback_lift_fst_comp_fst_snd_comp_fst_prodStr
    {S R : Type} [CommRing S] [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (σ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) :
    IsPullback
      (pullback.lift (pullback.fst (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
        (pullback.snd (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.fst f σ)
        (by rw [Category.assoc, Category.assoc, (IsPullback.of_hasPullback f σ).w, ← Category.assoc, pullback.condition,
          Category.assoc]))
      (pullback.fst (pullback.snd f σ) (pullback.snd f σ) ≫ pullback.snd f σ)
      (pullback.fst f f ≫ f) σ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isPullback_lift_fst_comp_fst_snd_comp_fst_prodStr.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj
attribute [-instance] AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply
attribute [-simp] IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard"

namespace RigidifiedCubeSmallExtension

universe u

noncomputable def pullbackComp₃ {X Y Z W : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) (M : W.Modules) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback c).obj M)) ≅
      (Scheme.Modules.pullback (a ≫ b ≫ c)).obj M :=
  (Scheme.Modules.pullback a).mapIso ((Scheme.Modules.pullbackComp b c).app M) ≪≫ (Scheme.Modules.pullbackComp a (b ≫ c)).app M

noncomputable def pullbackInvHomIso {X Y : Scheme.{u}} (e : X ≅ Y) (M : Y.Modules) :
    (Scheme.Modules.pullback e.inv).obj ((Scheme.Modules.pullback e.hom).obj M) ≅ M :=
  (Scheme.Modules.pullbackComp e.inv e.hom).app M ≪≫ (Scheme.Modules.pullbackCongr e.inv_hom_id).app M ≪≫
    (Scheme.Modules.pullbackId Y).app M

theorem one_coe_congr {S : Type} [CommRing S] {A Z : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {b₁ b₂ : Z ⟶ Spec (CommRingCat.of S)} (hb : b₁ = b₂) : (L.one b₁).1 = (L.one b₂).1 := by
  subst hb; rfl

theorem comp_one_coe {S : Type} [CommRing S] {A Z Z' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (t : Z ⟶ Spec (CommRingCat.of S)) (ψ : Z' ⟶ Z) : ψ ≫ (L.one t).1 = (L.one (ψ ≫ t)).1 := by
  have := congrArg Subtype.val (L.one_natural t (ψ ≫ t) ψ rfl)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
  exact this

end RigidifiedCubeSmallExtension

theorem solution
    {S : Type} [CommRing S] [IsNoetherianRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)

    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T] [Nontrivial T]
    (p : T' →+* T) (hp : Function.Surjective p) (hsmall : RingHom.ker p * IsLocalRing.maximalIdeal T' = ⊥)
    (s : Spec (CommRingCat.of T') ⟶ A)
    (hs : Nonempty ((M.pullbackAlong
        (⟨Spec.map (CommRingCat.ofHom p) ≫ s, rfl⟩ : SchemeHomOver ((Spec.map (CommRingCat.ofHom p) ≫ s) ≫ f) f)).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) _).L)) :
    Nonempty ((M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f)).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) _).L) := by
  classical
  obtain ⟨iT⟩ := hs
  letI : Algebra T' T := p.toAlgebra

  let σ : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of S) := s ≫ f
  let f₁ := pullback.snd f σ
  let g₁ := pullback.fst f σ
  let L₁ : RelativeGroupLaw T' f₁ := L.baseChange σ
  have hA₁ : AbelianSchemePropertyBundle T' f₁ := hA.of_isPullback (IsPullback.of_hasPullback f σ)

  let π : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of T') := Spec.map (CommRingCat.ofHom (algebraMap T' T))
  let f₀ := pullback.snd f₁ π
  let g := pullback.fst f₁ π
  have hg : IsPullback g f₀ f₁ (Spec.map (CommRingCat.ofHom (algebraMap T' T))) := IsPullback.of_hasPullback f₁ π
  let L₀ : RelativeGroupLaw T (pullback.snd f₁ π) := L₁.baseChange π

  have hβ := AlgebraicGeometry.isPullback_lift_fst_comp_fst_snd_comp_fst_prodStr f σ
  let e : pullback f₁ f₁ ≅ pullback (prodStr f f) σ := hβ.isoPullback
  have he₁ : e.hom ≫ pullback.fst _ _ = pullback.lift (pullback.fst f₁ f₁ ≫ g₁) (pullback.snd f₁ f₁ ≫ g₁)
      (by rw [Category.assoc, Category.assoc, (IsPullback.of_hasPullback f σ).w, ← Category.assoc, pullback.condition,
          Category.assoc]) := hβ.isoPullback_hom_fst
  have he₂ : e.hom ≫ pullback.snd _ _ = pullback.fst f₁ f₁ ≫ f₁ := hβ.isoPullback_hom_snd

  let N := (M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f)).L
  let M₈ : (pullback f₁ f₁).Modules := (Scheme.Modules.pullback e.hom).obj N
  have hM₈ : Scheme.Modules.IsInvertible M₈ := (M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f)).isInvertible.pullback _

  have hkm : RingHom.ker (algebraMap T' T) ≤ IsLocalRing.maximalIdeal T' :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap T' T))
  have hKm : IsLocalRing.maximalIdeal T' * RingHom.ker (algebraMap T' T) = ⊥ := by
    rw [mul_comm]; exact hsmall
  have hK : RingHom.ker (algebraMap T' T) * RingHom.ker (algebraMap T' T) = ⊥ :=
    le_bot_iff.1 ((Ideal.mul_mono_left hkm).trans (le_of_eq hKm))

  have h0 : Nonempty
      ((Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]))).obj M₈ ≅
        (Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]))).obj (𝟙_ _)) := by
    have hc₁ : g₁ ≫ f = f₁ ≫ σ := pullback.condition
    have hc₀ : g ≫ f₁ = f₀ ≫ π := pullback.condition
    have hc₀₀ : pullback.fst f₀ f₀ ≫ f₀ = pullback.snd f₀ f₀ ≫ f₀ := pullback.condition
    have hπ : π = Spec.map (CommRingCat.ofHom p) := rfl
    have he₁₁ : e.hom ≫ pullback.fst _ _ ≫ pullback.fst f f = pullback.fst f₁ f₁ ≫ g₁ := by
      rw [← Category.assoc, he₁, pullback.lift_fst]
    have he₁₂ : e.hom ≫ pullback.fst _ _ ≫ pullback.snd f f = pullback.snd f₁ f₁ ≫ g₁ := by
      rw [← Category.assoc, he₁, pullback.lift_snd]
    let gg : pullback f₀ f₀ ⟶ pullback f₁ f₁ := pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
      (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc])
    have hgg₁ : gg ≫ pullback.fst f₁ f₁ = pullback.fst f₀ f₀ ≫ g := pullback.lift_fst _ _ _
    have hgg₂ : gg ≫ pullback.snd f₁ f₁ = pullback.snd f₀ f₀ ≫ g := pullback.lift_snd _ _ _
    let ψ₀ : SchemeHomOver ((Spec.map (CommRingCat.ofHom p) ≫ s) ≫ f) f := ⟨Spec.map (CommRingCat.ofHom p) ≫ s, rfl⟩
    let κ : pullback f₀ f₀ ⟶ pullback (prodStr f f) ((Spec.map (CommRingCat.ofHom p) ≫ s) ≫ f) :=
      pullback.lift
        (pullback.lift (pullback.fst f₀ f₀ ≫ g ≫ g₁) (pullback.snd f₀ f₀ ≫ g ≫ g₁)
          (by rw [Category.assoc, Category.assoc, hc₁, reassoc_of% hc₀, Category.assoc, Category.assoc, hc₁, reassoc_of% hc₀,
            reassoc_of% hc₀₀]))
        (pullback.fst f₀ f₀ ≫ f₀)
        (by
          show _ ≫ (pullback.fst f f ≫ f) = _
          rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, hc₁, reassoc_of% hc₀]
          simp only [Category.assoc]
          rfl)
    have hκa : κ ≫ pullback.fst _ _ ≫ pullback.fst f f = pullback.fst f₀ f₀ ≫ g ≫ g₁ := by
      rw [pullback.lift_fst_assoc, pullback.lift_fst]
    have hκb : κ ≫ pullback.fst _ _ ≫ pullback.snd f f = pullback.snd f₀ f₀ ≫ g ≫ g₁ := by
      rw [pullback.lift_fst_assoc, pullback.lift_snd]
    have hκc : κ ≫ pullback.snd _ _ = pullback.fst f₀ f₀ ≫ f₀ := pullback.lift_snd _ _ _
    have hb1 : baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) ≫ pullback.fst _ _ = pullback.fst _ _ := by
      simp only [RelPicard.baseChangeSnd, pullback.lift_fst, Category.comp_id]
    have hb2 : baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s := by
      simp only [RelPicard.baseChangeSnd, pullback.lift_snd]
    have hb1' : baseChangeSnd (prodStr f f) ψ₀ ≫ pullback.fst _ _ = pullback.fst _ _ := by
      simp only [RelPicard.baseChangeSnd, pullback.lift_fst, Category.comp_id]
    have hb2' : baseChangeSnd (prodStr f f) ψ₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom p) ≫ s) := by
      simp only [RelPicard.baseChangeSnd, pullback.lift_snd]
      rfl
    have hκ : gg ≫ e.hom ≫ baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) =
        κ ≫ baseChangeSnd (prodStr f f) ψ₀ := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc]
          rw [reassoc_of% hb1, he₁₁, reassoc_of% hgg₁, reassoc_of% hb1', hκa]
        · simp only [Category.assoc]
          rw [reassoc_of% hb1, he₁₂, reassoc_of% hgg₂, reassoc_of% hb1', hκb]
      · simp only [Category.assoc]
        rw [hb2, reassoc_of% he₂, reassoc_of% hgg₁, reassoc_of% hc₀, hb2', reassoc_of% hκc]
    refine ⟨RigidifiedCubeSmallExtension.pullbackComp₃ _ _ _ M.L ≪≫ (Scheme.Modules.pullbackCongr hκ).app M.L ≪≫
      ((Scheme.Modules.pullbackComp κ _).app M.L).symm ≪≫ (Scheme.Modules.pullback κ).mapIso iT ≪≫
      Scheme.Modules.pullbackUnitIso κ ≪≫ (Scheme.Modules.pullbackUnitIso _).symm⟩

  let θ : pullback f₁ (𝟙 (Spec (CommRingCat.of T'))) ⟶ pullback f f :=
    pullback.lift (pullback.fst f₁ (𝟙 _) ≫ g₁) (pullback.fst f₁ (𝟙 _) ≫ f₁ ≫ s)
      (by rw [Category.assoc, pullback.condition, Category.assoc, Category.assoc])
  have hθc : θ ≫ prodStr f f = pullback.snd f₁ (𝟙 _) ≫ σ := by
    show θ ≫ (pullback.fst f f ≫ f) = _
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, pullback.condition, ← Category.assoc,
      pullback.condition, Category.assoc, Category.id_comp]
  have he₁₁ : e.hom ≫ pullback.fst _ _ ≫ pullback.fst f f = pullback.fst f₁ f₁ ≫ g₁ := by
    rw [← Category.assoc, he₁, pullback.lift_fst]
  have he₁₂ : e.hom ≫ pullback.fst _ _ ≫ pullback.snd f f = pullback.snd f₁ f₁ ≫ g₁ := by
    rw [← Category.assoc, he₁, pullback.lift_snd]
  have hone₁ : (L₁.one (𝟙 (Spec (CommRingCat.of T')))).1 ≫ g₁ = (L.one (𝟙 _ ≫ σ)).1 :=
    congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_one σ L (𝟙 _))
  have hone₁f : (L₁.one (𝟙 (Spec (CommRingCat.of T')))).1 ≫ f₁ = 𝟙 _ := (L₁.one (𝟙 _)).2

  let face₂ : pullback f f ⟶ pullback (prodStr f f) f :=
    pullback.lift (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
      (pullback.snd f f) (by rw [pullback.lift_fst_assoc]; exact pullback.condition)
  let face₁ : pullback f f ⟶ pullback (prodStr f f) f :=
    pullback.lift (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
      (pullback.snd f f) (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition)
  have hF2a : face₂ ≫ pullback.fst _ _ ≫ pullback.fst f f = pullback.fst f f := by
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  have hF2b : face₂ ≫ pullback.fst _ _ ≫ pullback.snd f f = (L.one (prodStr f f)).1 := by
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  have hF2c : face₂ ≫ pullback.snd _ _ = pullback.snd f f := pullback.lift_snd _ _ _
  have hF1a : face₁ ≫ pullback.fst _ _ ≫ pullback.fst f f = (L.one (prodStr f f)).1 := by
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  have hF1b : face₁ ≫ pullback.fst _ _ ≫ pullback.snd f f = pullback.fst f f := by
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  have hF1c : face₁ ≫ pullback.snd _ _ = pullback.snd f f := pullback.lift_snd _ _ _
  have hθa : θ ≫ pullback.fst f f = pullback.fst f₁ (𝟙 _) ≫ g₁ := pullback.lift_fst _ _ _
  have hθb : θ ≫ pullback.snd f f = pullback.fst f₁ (𝟙 _) ≫ f₁ ≫ s := pullback.lift_snd _ _ _
  have hsla : sliceAt f₁ (L₁.one (𝟙 (Spec (CommRingCat.of T')))) ≫ pullback.fst f₁ f₁ = pullback.fst f₁ (𝟙 _) := by
    rw [sliceAt, pullback.lift_fst]
  have hslb : sliceAt f₁ (L₁.one (𝟙 (Spec (CommRingCat.of T')))) ≫ pullback.snd f₁ f₁ =
      pullback.snd f₁ (𝟙 _) ≫ (L₁.one (𝟙 _)).1 := by
    rw [sliceAt, pullback.lift_snd]
  have hbcs1 : baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) ≫ pullback.fst _ _ = pullback.fst _ _ := by
    simp only [RelPicard.baseChangeSnd, pullback.lift_fst, Category.comp_id]
  have hbcs2 : baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s := by
    simp only [RelPicard.baseChangeSnd, pullback.lift_snd]
  have hpb₁ : pullback.fst f₁ (𝟙 (Spec (CommRingCat.of T'))) ≫ f₁ = pullback.snd f₁ (𝟙 _) := by
    rw [pullback.condition, Category.comp_id]

  have hone : pullback.snd f₁ (𝟙 (Spec (CommRingCat.of T'))) ≫ (L₁.one (𝟙 _)).1 ≫ g₁ = θ ≫ (L.one (prodStr f f)).1 := by
    rw [hone₁, RigidifiedCubeSmallExtension.comp_one_coe, RigidifiedCubeSmallExtension.comp_one_coe]
    exact RigidifiedCubeSmallExtension.one_coe_congr L (by rw [Category.id_comp, hθc])
  have hθ₁ : sliceAt f₁ (L₁.one (𝟙 _)) ≫ e.hom ≫ baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) =
      θ ≫ face₂ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [reassoc_of% hbcs1, he₁₁, ← Category.assoc, hsla, hF2a, hθa]
      · simp only [Category.assoc]
        rw [reassoc_of% hbcs1, he₁₂, ← Category.assoc, hslb, Category.assoc, hone, hF2b]
    · simp only [Category.assoc]
      rw [hbcs2, reassoc_of% he₂, ← Category.assoc, hsla, hF2c, hθb]
  have hθ₂ : sliceAt f₁ (L₁.one (𝟙 _)) ≫ (pullbackSymmetry f₁ f₁).hom ≫ e.hom ≫
        baseChangeSnd (prodStr f f) (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f) = θ ≫ face₁ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [reassoc_of% hbcs1, he₁₁, pullbackSymmetry_hom_comp_fst_assoc, ← Category.assoc, hslb, Category.assoc, hone, hF1a]
      · simp only [Category.assoc]
        rw [reassoc_of% hbcs1, he₁₂, pullbackSymmetry_hom_comp_snd_assoc, ← Category.assoc, hsla, hF1b, hθa]
    · simp only [Category.assoc]
      rw [hbcs2, reassoc_of% he₂, pullbackSymmetry_hom_comp_fst_assoc, ← Category.assoc, hslb, Category.assoc,
        reassoc_of% hone₁f, hF1c, hθb, reassoc_of% hpb₁]

  have glob : ∀ (F : pullback f f ⟶ pullback (prodStr f f) f),
      LocIsoOnBase (prodStr f f) ((Scheme.Modules.pullback F).obj M.L) (𝟙_ _) →
      Nonempty ((Scheme.Modules.pullback (θ ≫ F)).obj M.L ≅ 𝟙_ _) := by
    intro F hF
    have hloc := LocIsoOnBase.pullback_of_comp_eq (pullback.snd f₁ (𝟙 (Spec (CommRingCat.of T')))) θ σ hθc hF
    obtain ⟨i⟩ := (locIsoOnBase_iff_nonempty_iso_of_isLocalRing _ _ _).1 hloc
    exact ⟨((Scheme.Modules.pullbackComp θ F).app M.L).symm ≪≫ i ≪≫ Scheme.Modules.pullbackUnitIso θ⟩
  have h1 : Nonempty ((Scheme.Modules.pullback (sliceAt f₁ (L₁.one (𝟙 (Spec (CommRingCat.of T')))))).obj M₈ ≅ 𝟙_ _) := by
    obtain ⟨i⟩ := glob face₂ h₂
    exact ⟨RigidifiedCubeSmallExtension.pullbackComp₃ _ _ _ M.L ≪≫ (Scheme.Modules.pullbackCongr hθ₁).app M.L ≪≫ i⟩
  have h2 : Nonempty ((Scheme.Modules.pullback (sliceAt f₁ (L₁.one (𝟙 (Spec (CommRingCat.of T')))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f₁ f₁).hom).obj M₈) ≅ 𝟙_ _) := by
    obtain ⟨i⟩ := glob face₁ h₁
    exact ⟨(Scheme.Modules.pullback _).mapIso (RigidifiedCubeSmallExtension.pullbackComp₃ _ _ _ M.L) ≪≫
      (Scheme.Modules.pullbackComp _ _).app M.L ≪≫ (Scheme.Modules.pullbackCongr hθ₂).app M.L ≪≫ i⟩
  have h1' : Nonempty ((Scheme.Modules.pullback (sliceAt f₁ (L₁.one (𝟙 (Spec (CommRingCat.of T')))))).obj
      (𝟙_ (pullback f₁ f₁).Modules) ≅ 𝟙_ _) := ⟨Scheme.Modules.pullbackUnitIso _⟩
  have h2' : Nonempty ((Scheme.Modules.pullback (sliceAt f₁ (L₁.one (𝟙 (Spec (CommRingCat.of T')))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f₁ f₁).hom).obj (𝟙_ (pullback f₁ f₁).Modules)) ≅ 𝟙_ _) :=
    ⟨(Scheme.Modules.pullback _).mapIso (Scheme.Modules.pullbackUnitIso _) ≪≫ Scheme.Modules.pullbackUnitIso _⟩

  obtain ⟨i₈⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
    hp hK hKm L₁ hA₁ L₀ g hg
    (fun t' P Q => congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_mul π L₁ t' P Q))
    M₈ (𝟙_ _) hM₈ (Scheme.Modules.isInvertible_unit _) h0 h1 h2 h1' h2'

  exact ⟨(RigidifiedCubeSmallExtension.pullbackInvHomIso e N).symm ≪≫ (Scheme.Modules.pullback e.inv).mapIso i₈ ≪≫ Scheme.Modules.pullbackUnitIso e.inv⟩
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj
attribute [-instance] AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces
    {S : Type} [CommRing S] [IsNoetherianRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)

    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T] [Nontrivial T]
    (p : T' →+* T) (hp : Function.Surjective p) (hsmall : RingHom.ker p * IsLocalRing.maximalIdeal T' = ⊥)
    (s : Spec (CommRingCat.of T') ⟶ A)
    (hs : Nonempty ((M.pullbackAlong
        (⟨Spec.map (CommRingCat.ofHom p) ≫ s, rfl⟩ : SchemeHomOver ((Spec.map (CommRingCat.ofHom p) ≫ s) ≫ f) f)).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) _).L)) :
    Nonempty ((M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f)).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) _).L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc
attribute [-simp] NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard"

theorem solution
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)
    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2]))).obj M.L) (𝟙_ _)) :
    Nonempty ((M.pullbackAlong (L.one (𝟙 (Spec (CommRingCat.of S))))).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) (𝟙 _)).L) := by
  classical

  let c := prodStr f f
  let e : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f := L.one (𝟙 (Spec (CommRingCat.of S)))
  let face : pullback f f ⟶ pullback c f :=
    pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2])

  have hone : (L.one (prodStr f f)).1 = prodStr f f ≫ e.1 := by
    have := L.one_natural (𝟙 (Spec (CommRingCat.of S))) (prodStr f f) (prodStr f f) (Category.comp_id _)
    rw [← this, GoodReductionJacobian.schemeHomOverComp_coe]
  have hbc : baseChangeSnd c e = pullback.fst c (𝟙 _) ≫ face := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      unfold baseChangeSnd
      rw [pullback.map]
      erw [pullback.lift_fst]
      rw [Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, hone, ← Category.assoc, pullback.condition, Category.assoc]
      unfold baseChangeSnd
      erw [pullback.lift_snd]
      rfl

  have h₃' := LocIsoOnBase.pullback_of_comp_eq (g := c) (pullback.snd c (𝟙 _)) (pullback.fst c (𝟙 _)) (𝟙 _)
    pullback.condition h₃
  have eM : (Scheme.Modules.pullback (pullback.fst c (𝟙 _))).obj ((Scheme.Modules.pullback face).obj M.L) ≅
      (M.pullbackAlong e).L :=
    (Scheme.Modules.pullbackComp _ _).app M.L ≪≫ (Scheme.Modules.pullbackCongr hbc.symm).app M.L
  have eU : (Scheme.Modules.pullback (pullback.fst c (𝟙 _))).obj (𝟙_ (pullback f f).Modules) ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) (𝟙 _)).L :=
    Scheme.Modules.pullbackTensorUnitObjIso _
  have equivB := LocIsoOnBase.equivalence (pullback.snd c (𝟙 (Spec (CommRingCat.of S))))
  have hloc : LocIsoOnBase (pullback.snd c (𝟙 _)) (M.pullbackAlong e).L
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) (𝟙 _)).L :=
    equivB.trans (equivB.trans (fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso eM.symm⟩⟩) h₃')
      (fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso eU⟩⟩)

  have hP : AbelianSchemePropertyBundle S c := hA.prodStr_commRing hA
  have hB : AbelianSchemePropertyBundle S (pullback.snd c (𝟙 (Spec (CommRingCat.of S)))) :=
    hP.of_isPullback (IsPullback.of_hasPullback c (𝟙 _))
  haveI : IsProper (pullback.snd c (𝟙 (Spec (CommRingCat.of S)))) := hB.proper
  have hH0 := hB.bijective_algebraMap_sections_pullback
  exact nonempty_iso_of_locIsoOnBase_of_pullback_iso_unit_of_forall_bijective
    (pullback.snd c (𝟙 _)) hH0 (rigSection c (𝟙 _) ((L.prod L).one (𝟙 _))) (pullback.lift_snd _ _ _)
    _ _ (M.pullbackAlong e).isInvertible (RigidifiedLineBundle.unit _).isInvertible hloc
    (M.pullbackAlong e).rigidified.some (RigidifiedLineBundle.unit (𝟙 _)).rigidified.some
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
attribute [-instance] AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)
    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2]))).obj M.L) (𝟙_ _)) :
    Nonempty ((M.pullbackAlong (L.one (𝟙 (Spec (CommRingCat.of S))))).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) (𝟙 _)).L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard"

open IsLocalRing

theorem solution
    {S : Type} [CommRing S] [IsNoetherianRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)

    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2]))).obj M.L) (𝟙_ _)) :
    Nonempty (M.L ≅ (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f).L) := by
  classical
  haveI : Smooth f := hA.smooth

  obtain ⟨Z, ι, hcl, hlfp, hZ⟩ := AlgebraicGeometry.RelPicard.RigidifiedLineBundle.exists_isClosedImmersion_locallyOfFinitePresentation_forall_iff_of_locallyOfFinitePresentation (L.prod L) (GoodReductionJacobian.AbelianSchemePropertyBundle.prodStr_commRing hA hA) f M
  haveI := hcl
  haveI := hlfp
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f

  have hopen : IsOpenImmersion ι := by
    refine AlgebraicGeometry.isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian ι (fun T' T _ _ _ _ _ p hp hsmall s m hm => ?_)
    have hT : Nonempty ((M.pullbackAlong
        (⟨Spec.map (CommRingCat.ofHom p) ≫ s, rfl⟩ : SchemeHomOver ((Spec.map (CommRingCat.ofHom p) ≫ s) ≫ f) f)).L ≅
          (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) _).L) :=
      (hZ _ _).mpr ⟨m, hm⟩
    obtain ⟨m', hm'⟩ := (hZ _ _).mp (AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces L hA M h₁ h₂ T' T p hp hsmall s hT)
    refine ⟨m', hm', ?_⟩
    rw [← cancel_mono ι, Category.assoc, hm', hm]
  haveI := hopen

  have hiso : IsIso ι :=
    AlgebraicGeometry.isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres f hA.connectedFibres (L.one (𝟙 _)).1 (L.one (𝟙 _)).2 ι ((hZ _ (L.one (𝟙 _))).mp (AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face L hA M h₃))

  obtain ⟨eI⟩ := (hZ f ⟨𝟙 A, Category.id_comp f⟩).mpr ⟨inv ι, IsIso.inv_hom_id ι⟩
  exact ⟨((Scheme.Modules.pullbackCongr (baseChangeSnd_id (prodStr f f) f)).app M.L ≪≫
      (Scheme.Modules.pullbackId _).app M.L).symm ≪≫ eI⟩
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR
attribute [-simp] AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of
attribute [-simp] IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj
attribute [-simp] AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing
    {S : Type} [CommRing S] [IsNoetherianRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)

    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2]))).obj M.L) (𝟙_ _)) :
    Nonempty (M.L ≅ (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f).L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_locIsoOnBase_unit_faces
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv
attribute [-instance] AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of
attribute [-simp] IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj
attribute [-simp] AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard"

theorem solution
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)

    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2]))).obj M.L) (𝟙_ _)) :
    Nonempty (M.L ≅ (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f).L) := by
  obtain ⟨S₀, _, _, A₀, f₀, L₀, hA₀, M₀, k₁, k₂, k₃, back⟩ := AlgebraicGeometry.RelPicard.RigidifiedLineBundle.exists_isNoetherianRing_model_of_locIsoOnBase_unit_faces L hA M h₁ h₂ h₃
  exact back (AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing L₀ hA₀ M₀ k₁ k₂ k₃)
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_locIsoOnBase_unit_faces
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv
attribute [-instance] AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of
attribute [-simp] IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj
attribute [-simp] AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_locIsoOnBase_unit_faces
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)

    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).1 (pullback.fst f f) (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc, (L.one _).2]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).1 (by rw [(L.one _).2]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))

    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).1 (by rw [Category.id_comp, (L.one _).2]))).obj M.L) (𝟙_ _)) :
    Nonempty (M.L ≅ (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f).L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_locIsoOnBase_unit_faces.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase
attribute [-instance] AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of
attribute [-simp] IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec
attribute [-simp] ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped CategoryTheory.MonObj

noncomputable section

namespace TheoremOfCubeClasses

p2m_open "CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry.RelPicard"

section Skel

universe v' u'
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

theorem cls_tensor (A B : C) : toSkeleton (A ⊗ B) = toSkeleton A * toSkeleton B :=
  Skeleton.toSkeleton_tensorObj A B

theorem cls_unit : toSkeleton (𝟙_ C) = (1 : Skeleton C) := Skeleton.one_eq.symm

theorem cls_congr {A B : C} (e : A ≅ B) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩

theorem cls_of_nonempty {A B : C} (e : Nonempty (A ≅ B)) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.mpr e

end Skel

section Pull

universe u
variable {S T V : Scheme.{u}}

noncomputable abbrev pullbackClass₂ (φ : S ⟶ T) (A : T.Modules) : Skeleton S.Modules :=
  toSkeleton ((Scheme.Modules.pullback φ).obj A)

theorem pullbackClass_tensor (φ : S ⟶ T) (A B : T.Modules) :
    pullbackClass₂ φ (A ⊗ B) = pullbackClass₂ φ A * pullbackClass₂ φ B := by
  rw [pullbackClass₂, cls_congr (Scheme.Modules.pullbackTensorObjIso φ A B), cls_tensor]

theorem pullbackClass_unit (φ : S ⟶ T) : pullbackClass₂ φ (𝟙_ T.Modules) = 1 := by
  rw [pullbackClass₂, cls_congr (Scheme.Modules.pullbackTensorUnitObjIso φ), cls_unit]

theorem pullbackClass_comp (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    pullbackClass₂ φ ((Scheme.Modules.pullback ψ).obj A) = pullbackClass₂ (φ ≫ ψ) A :=
  cls_congr ((Scheme.Modules.pullbackComp φ ψ).app A)

theorem pullbackClass_congr_hom {φ ψ : S ⟶ T} (h : φ = ψ) (A : T.Modules) : pullbackClass₂ φ A = pullbackClass₂ ψ A := by
  subst h; rfl

theorem pullbackClass_congr_obj (φ : S ⟶ T) {A B : T.Modules} (h : toSkeleton A = toSkeleton B) :
    pullbackClass₂ φ A = pullbackClass₂ φ B :=
  cls_congr ((Scheme.Modules.pullback φ).mapIso (Skeleton.isoOfEq h))

theorem pullbackClass_eq_one_of_class_eq_one (φ : S ⟶ T) {A : T.Modules} (h : toSkeleton A = 1) :
    pullbackClass₂ φ A = 1 := by
  rw [pullbackClass_congr_obj φ (h.trans cls_unit.symm), pullbackClass_unit]

theorem cls_mul_cls_dual {A : T.Modules} (hA : Scheme.Modules.IsInvertible A) :
    toSkeleton A * toSkeleton (Scheme.Modules.dual A) = 1 := by
  rw [← cls_tensor, cls_of_nonempty hA.dual_monoidalV2.2, cls_unit]

theorem pullbackClass_dual (φ : S ⟶ T) {A : T.Modules} (hA : Scheme.Modules.IsInvertible A) :
    pullbackClass₂ φ (Scheme.Modules.dual A) =
      toSkeleton (Scheme.Modules.dual ((Scheme.Modules.pullback φ).obj A)) :=
  cls_of_nonempty (hA.pullback_dual_monoidalV2 φ)

end Pull

section Generic

variable {S : Type} [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    [GrpObj (Over.mk f)] (𝓛 : X.Modules) (e : Spec (CommRingCat.of S) ⟶ X)

noncomputable abbrev P {T : Over (Spec (CommRingCat.of S))} (g : T ⟶ Over.mk f) : T.left.Modules :=
  (Scheme.Modules.pullback g.left).obj 𝓛

noncomputable abbrev Λ {T : Over (Spec (CommRingCat.of S))} (g : T ⟶ Over.mk f) : Skeleton T.left.Modules :=
  pullbackClass₂ g.left 𝓛

theorem Λ_comp {T T' : Over (Spec (CommRingCat.of S))} (σ : T' ⟶ T) (g : T ⟶ Over.mk f) :
    pullbackClass₂ σ.left (P f 𝓛 g) = Λ f 𝓛 (σ ≫ g) := by
  rw [Λ, Over.comp_left]; exact pullbackClass_comp _ _ _

noncomputable abbrev EM (T : Over (Spec (CommRingCat.of S))) : T.left.Modules :=
  (Scheme.Modules.pullback T.hom).obj ((Scheme.Modules.pullback e).obj 𝓛)

noncomputable abbrev CubeBundleClass (T : Over (Spec (CommRingCat.of S))) : Skeleton T.left.Modules :=
  pullbackClass₂ T.hom ((Scheme.Modules.pullback e).obj 𝓛)

theorem cubeBundleClass_comp {T T' : Over (Spec (CommRingCat.of S))} (σ : T' ⟶ T) :
    pullbackClass₂ σ.left (EM 𝓛 e T) = CubeBundleClass 𝓛 e T' := by
  rw [EM, pullbackClass_comp, pullbackClass_congr_hom (Over.w σ)]

abbrev A3 : Over (Spec (CommRingCat.of S)) := (Over.mk f ⊗ Over.mk f) ⊗ Over.mk f

abbrev p₁ : A3 f ⟶ Over.mk f := fst _ _ ≫ fst _ _
abbrev p₂ : A3 f ⟶ Over.mk f := fst _ _ ≫ snd _ _
abbrev p₃ : A3 f ⟶ Over.mk f := snd _ _

noncomputable abbrev M₁ : (A3 f).left.Modules :=
  P f 𝓛 (p₁ f * p₂ f * p₃ f) ⊗ (P f 𝓛 (p₁ f) ⊗ (P f 𝓛 (p₂ f) ⊗ P f 𝓛 (p₃ f)))

noncomputable abbrev M₂ : (A3 f).left.Modules :=
  P f 𝓛 (p₁ f * p₂ f) ⊗ (P f 𝓛 (p₁ f * p₃ f) ⊗ (P f 𝓛 (p₂ f * p₃ f) ⊗ EM 𝓛 e (A3 f)))

theorem isInvertible_M₁ (hL : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (M₁ f 𝓛) :=
  (hL.pullback _).tensor_monoidalV2 ((hL.pullback _).tensor_monoidalV2
    ((hL.pullback _).tensor_monoidalV2 (hL.pullback _)))

theorem isInvertible_M₂ (hL : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (M₂ f 𝓛 e) :=
  (hL.pullback _).tensor_monoidalV2 ((hL.pullback _).tensor_monoidalV2
    ((hL.pullback _).tensor_monoidalV2 ((hL.pullback _).pullback _)))

theorem pullbackClass_cubeOddFactor {T : Over (Spec (CommRingCat.of S))} (σ : T ⟶ A3 f) (a b c : T ⟶ Over.mk f)
    (ha : σ ≫ p₁ f = a) (hb : σ ≫ p₂ f = b) (hc : σ ≫ p₃ f = c) :
    pullbackClass₂ σ.left (M₁ f 𝓛) =
      Λ f 𝓛 (a * b * c) * (Λ f 𝓛 a * (Λ f 𝓛 b * Λ f 𝓛 c)) := by
  rw [M₁, pullbackClass_tensor, pullbackClass_tensor, pullbackClass_tensor, Λ_comp, Λ_comp, Λ_comp, Λ_comp,
    MonObj.comp_mul, MonObj.comp_mul, ha, hb, hc]

theorem pullbackClass_cubeEvenFactor {T : Over (Spec (CommRingCat.of S))} (σ : T ⟶ A3 f) (a b c : T ⟶ Over.mk f)
    (ha : σ ≫ p₁ f = a) (hb : σ ≫ p₂ f = b) (hc : σ ≫ p₃ f = c) :
    pullbackClass₂ σ.left (M₂ f 𝓛 e) =
      Λ f 𝓛 (a * b) * (Λ f 𝓛 (a * c) * (Λ f 𝓛 (b * c) * CubeBundleClass 𝓛 e T)) := by
  rw [M₂, pullbackClass_tensor, pullbackClass_tensor, pullbackClass_tensor, Λ_comp, Λ_comp, Λ_comp, cubeBundleClass_comp,
    MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, ha, hb, hc]

noncomputable abbrev N : (A3 f).left.Modules :=
  M₁ f 𝓛 ⊗ Scheme.Modules.dual (M₂ f 𝓛 e)

theorem isInvertible_N (hL : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (N f 𝓛 e) :=
  (isInvertible_M₁ f 𝓛 hL).tensor_monoidalV2 (isInvertible_M₂ f 𝓛 e hL).dual_monoidalV2.1

theorem slice_trivial (hL : Scheme.Modules.IsInvertible 𝓛) {T : Over (Spec (CommRingCat.of S))}
    (σ : T ⟶ A3 f)
    (h : pullbackClass₂ σ.left (M₁ f 𝓛) = pullbackClass₂ σ.left (M₂ f 𝓛 e)) :
    Nonempty ((Scheme.Modules.pullback σ.left).obj (N f 𝓛 e) ≅ 𝟙_ _) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [← pullbackClass₂, N, pullbackClass_tensor, h, pullbackClass_dual _ (isInvertible_M₂ f 𝓛 e hL), pullbackClass₂,
    cls_mul_cls_dual ((isInvertible_M₂ f 𝓛 e hL).pullback _), cls_unit]

theorem cls_M₁_eq_cls_M₂ (hL : Scheme.Modules.IsInvertible 𝓛) (hN : Nonempty (N f 𝓛 e ≅ 𝟙_ _)) :
    toSkeleton (M₁ f 𝓛) = toSkeleton (M₂ f 𝓛 e) := by
  have h1 : toSkeleton (N f 𝓛 e) = 1 := by rw [cls_of_nonempty hN, cls_unit]
  rw [N, cls_tensor] at h1
  have h2 := cls_mul_cls_dual (isInvertible_M₂ f 𝓛 e hL)
  calc toSkeleton (M₁ f 𝓛)
      = toSkeleton (M₁ f 𝓛) * (toSkeleton (M₂ f 𝓛 e) * toSkeleton (Scheme.Modules.dual (M₂ f 𝓛 e))) := by
        rw [h2, mul_one]
    _ = toSkeleton (M₁ f 𝓛) * toSkeleton (Scheme.Modules.dual (M₂ f 𝓛 e)) * toSkeleton (M₂ f 𝓛 e) := by
        rw [mul_assoc, mul_comm (toSkeleton (M₂ f 𝓛 e))]
    _ = toSkeleton (M₂ f 𝓛 e) := by rw [h1, one_mul]

theorem main (hL : Scheme.Modules.IsInvertible 𝓛) (hN : Nonempty (N f 𝓛 e ≅ 𝟙_ _))
    {Y : Over (Spec (CommRingCat.of S))} (g₁ g₂ g₃ : Y ⟶ Over.mk f) :
    Nonempty (
      (Scheme.Modules.pullback (g₁ * g₂ * g₃).left).obj 𝓛 ⊗ (Scheme.Modules.pullback g₁.left).obj 𝓛 ⊗
          (Scheme.Modules.pullback g₂.left).obj 𝓛 ⊗ (Scheme.Modules.pullback g₃.left).obj 𝓛 ≅
        (Scheme.Modules.pullback (g₁ * g₂).left).obj 𝓛 ⊗ (Scheme.Modules.pullback (g₁ * g₃).left).obj 𝓛 ⊗
          (Scheme.Modules.pullback (g₂ * g₃).left).obj 𝓛 ⊗
            (Scheme.Modules.pullback Y.hom).obj ((Scheme.Modules.pullback e).obj 𝓛)) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  let φ : Y ⟶ A3 f := lift (lift g₁ g₂) g₃
  have ha : φ ≫ p₁ f = g₁ := by rw [lift_fst_assoc, lift_fst]
  have hb : φ ≫ p₂ f = g₂ := by rw [lift_fst_assoc, lift_snd]
  have hc : φ ≫ p₃ f = g₃ := lift_snd _ _
  have E := pullbackClass_congr_obj φ.left (cls_M₁_eq_cls_M₂ f 𝓛 e hL hN)
  rw [pullbackClass_cubeOddFactor f 𝓛 φ g₁ g₂ g₃ ha hb hc, pullbackClass_cubeEvenFactor f 𝓛 e φ g₁ g₂ g₃ ha hb hc] at E
  simpa only [cls_tensor] using E

end Generic

section WithLaw

variable {S : Type} [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    (G : RelativeGroupLaw S f) (𝓛 : X.Modules)

abbrev eG : Spec (CommRingCat.of S) ⟶ X := (G.one (𝟙 (Spec (CommRingCat.of S)))).1

theorem one_left (T : Over (Spec (CommRingCat.of S))) :
    letI := G.grpObjOverMk
    (1 : T ⟶ Over.mk f).left = (G.one T.hom).1 := by
  letI := G.grpObjOverMk
  exact congrArg Subtype.val (G.overHomEquivSchemeHomOver_one T)

theorem one_left' (T : Over (Spec (CommRingCat.of S))) :
    letI := G.grpObjOverMk
    (1 : T ⟶ Over.mk f).left = T.hom ≫ eG f G := by
  letI := G.grpObjOverMk
  rw [one_left]
  have h := G.one_natural (𝟙 (Spec (CommRingCat.of S))) T.hom T.hom (Category.comp_id _)
  exact (congrArg Subtype.val h).symm

theorem Λ_one (T : Over (Spec (CommRingCat.of S))) :
    letI := G.grpObjOverMk
    Λ f 𝓛 (1 : T ⟶ Over.mk f) = CubeBundleClass 𝓛 (eG f G) T := by
  letI := G.grpObjOverMk
  rw [Λ, pullbackClass_congr_hom (one_left' f G T)]
  exact (pullbackClass_comp _ _ _).symm

abbrev F₁ : pullback f f ⟶ pullback (prodStr f f) f :=
  pullback.lift
    (pullback.lift (G.one (prodStr f f)).1 (pullback.fst f f) (by rw [(G.one _).2]))
    (pullback.snd f f)
    (by rw [pullback.lift_fst_assoc, (G.one _).2]; exact pullback.condition)

abbrev F₂ : pullback f f ⟶ pullback (prodStr f f) f :=
  pullback.lift
    (pullback.lift (pullback.fst f f) (G.one (prodStr f f)).1 (by rw [(G.one _).2]))
    (pullback.snd f f)
    (by rw [pullback.lift_fst_assoc]; exact pullback.condition)

abbrev F₃ : pullback f f ⟶ pullback (prodStr f f) f :=
  pullback.lift (𝟙 _) (G.one (prodStr f f)).1 (by rw [Category.id_comp, (G.one _).2])

abbrev F₀ : X ⟶ pullback (prodStr f f) f :=
  rigSection (prodStr f f) f ((G.prod G).one (𝟙 (Spec (CommRingCat.of S))))

theorem F₁_fst_fst : F₁ f G ≫ pullback.fst _ _ ≫ pullback.fst f f = (G.one (prodStr f f)).1 := by
  rw [pullback.lift_fst_assoc, pullback.lift_fst]
theorem F₁_fst_snd : F₁ f G ≫ pullback.fst _ _ ≫ pullback.snd f f = pullback.fst f f := by
  rw [pullback.lift_fst_assoc, pullback.lift_snd]
theorem F₁_snd : F₁ f G ≫ pullback.snd _ _ = pullback.snd f f := by
  rw [pullback.lift_snd]
theorem F₂_fst_fst : F₂ f G ≫ pullback.fst _ _ ≫ pullback.fst f f = pullback.fst f f := by
  rw [pullback.lift_fst_assoc, pullback.lift_fst]
theorem F₂_fst_snd : F₂ f G ≫ pullback.fst _ _ ≫ pullback.snd f f = (G.one (prodStr f f)).1 := by
  rw [pullback.lift_fst_assoc, pullback.lift_snd]
theorem F₂_snd : F₂ f G ≫ pullback.snd _ _ = pullback.snd f f := by
  rw [pullback.lift_snd]
theorem F₃_fst_fst : F₃ f G ≫ pullback.fst _ _ ≫ pullback.fst f f = pullback.fst f f := by
  rw [pullback.lift_fst_assoc, Category.id_comp]
theorem F₃_fst_snd : F₃ f G ≫ pullback.fst _ _ ≫ pullback.snd f f = pullback.snd f f := by
  rw [pullback.lift_fst_assoc, Category.id_comp]
theorem F₃_snd : F₃ f G ≫ pullback.snd _ _ = (G.one (prodStr f f)).1 := by
  rw [pullback.lift_snd]
theorem F₀_fst_fst : F₀ f G ≫ pullback.fst _ _ ≫ pullback.fst f f = f ≫ eG f G := by
  simp only [F₀, rigSection, RelativeGroupLaw.prod_one, prodPairPt_coe, pullback.lift_fst_assoc, pullback.lift_fst,
    Category.assoc]
theorem F₀_fst_snd : F₀ f G ≫ pullback.fst _ _ ≫ pullback.snd f f = f ≫ eG f G := by
  simp only [F₀, rigSection, RelativeGroupLaw.prod_one, prodPairPt_coe, pullback.lift_fst_assoc, pullback.lift_snd,
    Category.assoc]
theorem F₀_snd : F₀ f G ≫ pullback.snd _ _ = 𝟙 X := by
  simp only [F₀, rigSection, pullback.lift_snd]

def σ₁ : Over.mk f ⊗ Over.mk f ⟶ A3 f :=
  Over.homMk (F₁ f G) (by
    show F₁ f G ≫ pullback.fst (prodStr f f) f ≫ pullback.fst f f ≫ f = pullback.fst f f ≫ f
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]; exact (G.one _).2)

def σ₂ : Over.mk f ⊗ Over.mk f ⟶ A3 f :=
  Over.homMk (F₂ f G) (by
    show F₂ f G ≫ pullback.fst (prodStr f f) f ≫ pullback.fst f f ≫ f = pullback.fst f f ≫ f
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc])

def σ₃ : Over.mk f ⊗ Over.mk f ⟶ A3 f :=
  Over.homMk (F₃ f G) (by
    show F₃ f G ≫ pullback.fst (prodStr f f) f ≫ pullback.fst f f ≫ f = pullback.fst f f ≫ f
    rw [pullback.lift_fst_assoc, Category.id_comp])

def σ₀ : Over.mk f ⟶ A3 f :=
  Over.homMk (F₀ f G) (by
    show F₀ f G ≫ pullback.fst (prodStr f f) f ≫ prodStr f f = f
    rw [F₀, rigSection, pullback.lift_fst_assoc, Category.assoc, ((G.prod G).one _).2, Category.comp_id])

theorem σ₁_p₁ : letI := G.grpObjOverMk; σ₁ f G ≫ p₁ f = 1 := by
  letI := G.grpObjOverMk
  apply Over.OverMorphism.ext; rw [one_left]; exact F₁_fst_fst f G
theorem σ₁_p₂ : σ₁ f G ≫ p₂ f = fst _ _ := by
  apply Over.OverMorphism.ext; exact F₁_fst_snd f G
theorem σ₁_p₃ : σ₁ f G ≫ p₃ f = snd _ _ := by
  apply Over.OverMorphism.ext; exact F₁_snd f G
theorem σ₂_p₁ : σ₂ f G ≫ p₁ f = fst _ _ := by
  apply Over.OverMorphism.ext; exact F₂_fst_fst f G
theorem σ₂_p₂ : letI := G.grpObjOverMk; σ₂ f G ≫ p₂ f = 1 := by
  letI := G.grpObjOverMk
  apply Over.OverMorphism.ext; rw [one_left]; exact F₂_fst_snd f G
theorem σ₂_p₃ : σ₂ f G ≫ p₃ f = snd _ _ := by
  apply Over.OverMorphism.ext; exact F₂_snd f G
theorem σ₃_p₁ : σ₃ f G ≫ p₁ f = fst _ _ := by
  apply Over.OverMorphism.ext; exact F₃_fst_fst f G
theorem σ₃_p₂ : σ₃ f G ≫ p₂ f = snd _ _ := by
  apply Over.OverMorphism.ext; exact F₃_fst_snd f G
theorem σ₃_p₃ : letI := G.grpObjOverMk; σ₃ f G ≫ p₃ f = 1 := by
  letI := G.grpObjOverMk
  apply Over.OverMorphism.ext; rw [one_left]; exact F₃_snd f G
theorem σ₀_p₁ : letI := G.grpObjOverMk; σ₀ f G ≫ p₁ f = 1 := by
  letI := G.grpObjOverMk
  apply Over.OverMorphism.ext; rw [one_left']; exact F₀_fst_fst f G
theorem σ₀_p₂ : letI := G.grpObjOverMk; σ₀ f G ≫ p₂ f = 1 := by
  letI := G.grpObjOverMk
  apply Over.OverMorphism.ext; rw [one_left']; exact F₀_fst_snd f G
theorem σ₀_p₃ : σ₀ f G ≫ p₃ f = 𝟙 _ := by
  apply Over.OverMorphism.ext; exact F₀_snd f G

theorem pullbackClass_firstFace_eq : letI := G.grpObjOverMk
    pullbackClass₂ (σ₁ f G).left (M₁ f 𝓛) = pullbackClass₂ (σ₁ f G).left (M₂ f 𝓛 (eG f G)) := by
  letI := G.grpObjOverMk
  rw [pullbackClass_cubeOddFactor f 𝓛 (σ₁ f G) 1 (fst _ _) (snd _ _) (σ₁_p₁ f G) (σ₁_p₂ f G) (σ₁_p₃ f G),
    pullbackClass_cubeEvenFactor f 𝓛 (eG f G) (σ₁ f G) 1 (fst _ _) (snd _ _) (σ₁_p₁ f G) (σ₁_p₂ f G) (σ₁_p₃ f G)]
  simp only [one_mul, mul_one, Λ_one]
  all_goals ac_rfl

theorem pullbackClass_secondFace_eq : letI := G.grpObjOverMk
    pullbackClass₂ (σ₂ f G).left (M₁ f 𝓛) = pullbackClass₂ (σ₂ f G).left (M₂ f 𝓛 (eG f G)) := by
  letI := G.grpObjOverMk
  rw [pullbackClass_cubeOddFactor f 𝓛 (σ₂ f G) (fst _ _) 1 (snd _ _) (σ₂_p₁ f G) (σ₂_p₂ f G) (σ₂_p₃ f G),
    pullbackClass_cubeEvenFactor f 𝓛 (eG f G) (σ₂ f G) (fst _ _) 1 (snd _ _) (σ₂_p₁ f G) (σ₂_p₂ f G) (σ₂_p₃ f G)]
  simp only [one_mul, mul_one, Λ_one]
  all_goals ac_rfl

theorem pullbackClass_thirdFace_eq : letI := G.grpObjOverMk
    pullbackClass₂ (σ₃ f G).left (M₁ f 𝓛) = pullbackClass₂ (σ₃ f G).left (M₂ f 𝓛 (eG f G)) := by
  letI := G.grpObjOverMk
  rw [pullbackClass_cubeOddFactor f 𝓛 (σ₃ f G) (fst _ _) (snd _ _) 1 (σ₃_p₁ f G) (σ₃_p₂ f G) (σ₃_p₃ f G),
    pullbackClass_cubeEvenFactor f 𝓛 (eG f G) (σ₃ f G) (fst _ _) (snd _ _) 1 (σ₃_p₁ f G) (σ₃_p₂ f G) (σ₃_p₃ f G)]
  simp only [one_mul, mul_one, Λ_one]

theorem pcls_sigma_zero : letI := G.grpObjOverMk
    pullbackClass₂ (σ₀ f G).left (M₁ f 𝓛) = pullbackClass₂ (σ₀ f G).left (M₂ f 𝓛 (eG f G)) := by
  letI := G.grpObjOverMk
  rw [pullbackClass_cubeOddFactor f 𝓛 (σ₀ f G) 1 1 (𝟙 _) (σ₀_p₁ f G) (σ₀_p₂ f G) (σ₀_p₃ f G),
    pullbackClass_cubeEvenFactor f 𝓛 (eG f G) (σ₀ f G) 1 1 (𝟙 _) (σ₀_p₁ f G) (σ₀_p₂ f G) (σ₀_p₃ f G)]
  simp only [one_mul, mul_one, Λ_one]
  all_goals ac_rfl

theorem locIsoOnBase_of_nonempty {S' : Type} [CommRing S'] {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of S'))
    {M M' : Z.Modules} (h : Nonempty (M ≅ M')) : LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso h.some⟩⟩

def RigidifiedCubeBundle (hL : Scheme.Modules.IsInvertible 𝓛) :
    letI := G.grpObjOverMk
    RigidifiedLineBundle (prodStr f f) ((G.prod G).one (𝟙 (Spec (CommRingCat.of S)))) f := by
  letI := G.grpObjOverMk
  exact
    { L := N f 𝓛 (eG f G)
      isInvertible := isInvertible_N f 𝓛 (eG f G) hL
      rigidified := slice_trivial f 𝓛 (eG f G) hL (σ₀ f G) (pcls_sigma_zero f G 𝓛) }

theorem N_trivial (hA : AbelianSchemePropertyBundle S f) (hL : Scheme.Modules.IsInvertible 𝓛) :
    letI := G.grpObjOverMk
    Nonempty (N f 𝓛 (eG f G) ≅ 𝟙_ _) := by
  letI := G.grpObjOverMk
  obtain ⟨i⟩ := RigidifiedLineBundle.nonempty_iso_unit_of_locIsoOnBase_unit_faces G hA (RigidifiedCubeBundle f G 𝓛 hL)
    (locIsoOnBase_of_nonempty _ (slice_trivial f 𝓛 (eG f G) hL (σ₁ f G) (pullbackClass_firstFace_eq f G 𝓛)))
    (locIsoOnBase_of_nonempty _ (slice_trivial f 𝓛 (eG f G) hL (σ₂ f G) (pullbackClass_secondFace_eq f G 𝓛)))
    (locIsoOnBase_of_nonempty _ (slice_trivial f 𝓛 (eG f G) hL (σ₃ f G) (pullbackClass_thirdFace_eq f G 𝓛)))
  exact ⟨i⟩

end WithLaw

end TheoremOfCubeClasses

end

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    {Y : Over (Spec (CommRingCat.of S))} (g₁ g₂ g₃ : Y ⟶ Over.mk f) :
    letI := L.grpObjOverMk
    Nonempty (
      (Scheme.Modules.pullback (g₁ * g₂ * g₃).left).obj 𝓛 ⊗ (Scheme.Modules.pullback g₁.left).obj 𝓛 ⊗
          (Scheme.Modules.pullback g₂.left).obj 𝓛 ⊗ (Scheme.Modules.pullback g₃.left).obj 𝓛 ≅
        (Scheme.Modules.pullback (g₁ * g₂).left).obj 𝓛 ⊗ (Scheme.Modules.pullback (g₁ * g₃).left).obj 𝓛 ⊗
          (Scheme.Modules.pullback (g₂ * g₃).left).obj 𝓛 ⊗
            (Scheme.Modules.pullback Y.hom).obj
              ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛)) := by
  letI := L.grpObjOverMk
  exact TheoremOfCubeClasses.main f 𝓛 (TheoremOfCubeClasses.eG f L) h𝓛 (TheoremOfCubeClasses.N_trivial f L 𝓛 hA h𝓛) g₁ g₂ g₃
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase
attribute [-instance] AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] GoodReductionJacobian.prodInr_comp_prodFst GoodReductionJacobian.RelativeGroupLaw.prod_inv GoodReductionJacobian.prodInl_comp_prodSnd GoodReductionJacobian.prodInr_comp_prodSnd GoodReductionJacobian.prodInl_comp_prodFst GoodReductionJacobian.prodFstPt_prodPairPt GoodReductionJacobian.prodFst_coe GoodReductionJacobian.prodSndPt_prodPairPt GoodReductionJacobian.RelativeGroupLaw.prod_one GoodReductionJacobian.prodPairPt_coe GoodReductionJacobian.prodPairPt_prodFstPt_prodSndPt GoodReductionJacobian.prodFstPt_coe GoodReductionJacobian.RelativeGroupLaw.prod_mul GoodReductionJacobian.prodSndPt_coe GoodReductionJacobian.prodSnd_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc
attribute [-simp] NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add
attribute [-simp] AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation
open scoped CategoryTheory.MonObj

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    {Y : Over (Spec (CommRingCat.of S))} (g₁ g₂ g₃ : Y ⟶ Over.mk f) :
    letI := L.grpObjOverMk
    Nonempty (
      (Scheme.Modules.pullback (g₁ * g₂ * g₃).left).obj 𝓛 ⊗ (Scheme.Modules.pullback g₁.left).obj 𝓛 ⊗
          (Scheme.Modules.pullback g₂.left).obj 𝓛 ⊗ (Scheme.Modules.pullback g₃.left).obj 𝓛 ≅
        (Scheme.Modules.pullback (g₁ * g₂).left).obj 𝓛 ⊗ (Scheme.Modules.pullback (g₁ * g₃).left).obj 𝓛 ⊗
          (Scheme.Modules.pullback (g₂ * g₃).left).obj 𝓛 ⊗
            (Scheme.Modules.pullback Y.hom).obj
              ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.solution
end
