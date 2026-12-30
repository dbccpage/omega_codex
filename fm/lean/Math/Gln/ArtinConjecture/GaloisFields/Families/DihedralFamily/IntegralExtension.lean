import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.DescentQuadraticField

theorem alg_map (S T1 T2 : Type) [CommRing S] [CommRing T1] [IsDomain T1] [CommRing T2] [IsDomain T2] [Algebra S T1] [Algebra S T2]
    (f : T2 →+* T1) (hi : Function.Injective (algebraMap S T1)) (hfin : Module.Finite S T1) (hint : Algebra.IsIntegral S T2)
    (hf : ∀ s, f (algebraMap S T2 s) = algebraMap S T1 s) : Function.Injective f ∧ f.Finite := by
  haveI := hint
  haveI : Nontrivial S := (algebraMap S T1).domain_nontrivial
  have hc : f.comp (algebraMap S T2) = algebraMap S T1 := RingHom.ext hf
  refine ⟨?_, ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot]
    refine CompatibilityTheory.Ideal.eq_bot_of_comap_eq_bot (R := S) ?_
    rw [RingHom.comap_ker, hc, ← RingHom.injective_iff_ker_eq_bot]
    exact hi
  · refine RingHom.Finite.of_comp_finite (f := algebraMap S T2) ?_
    rw [hc]
    exact RingHom.finite_algebraMap.2 hfin

theorem pt_ext {I R L : Type} [CommRing I] [CommRing R] [IsDomain R] [Field L] [IsAlgClosed L] [Algebra I R]
    [Algebra.IsIntegral I R] (hι : Function.Injective (algebraMap I R)) (e : I →+* L) :
    ∃ x : R →+* L, x.comp (algebraMap I R) = e := by
  haveI : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e) (⊥ : Ideal R)
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hι]; exact bot_le)
  haveI := hQ
  let k : I ⧸ RingHom.ker e →+* R ⧸ Q := Ideal.quotientMap Q (algebraMap I R) hQP.ge
  have hk : Function.Injective k := Ideal.quotientMap_injective' hQP.le
  letI : Algebra (I ⧸ RingHom.ker e) (R ⧸ Q) := k.toAlgebra
  letI : Algebra (I ⧸ RingHom.ker e) L := e.kerLift.toAlgebra
  haveI : IsDomain (I ⧸ RingHom.ker e) := Ideal.Quotient.isDomain _
  haveI : Module.IsTorsionFree (I ⧸ RingHom.ker e) (R ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 hk
  haveI : Module.IsTorsionFree (I ⧸ RingHom.ker e) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective e)
  haveI : Algebra.IsIntegral (I ⧸ RingHom.ker e) (R ⧸ Q) := ⟨fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := I) y
    refine ⟨q.map (Ideal.Quotient.mk _), hq.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap (I ⧸ RingHom.ker e) (R ⧸ Q)).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk Q).comp (algebraMap I R) from RingHom.ext fun _ => rfl, ← Polynomial.hom_eval₂, hq0, map_zero]⟩
  let x : R ⧸ Q →ₐ[I ⧸ RingHom.ker e] L := IsAlgClosed.lift
  exact ⟨x.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun i => x.commutes (Ideal.Quotient.mk _ i)⟩

theorem alg_join (T1 T2 I : Type) [CommRing T1] [IsDomain T1] [CommRing T2] [IsDomain T2] [CommRing I] [IsDomain I]
    (f : T2 →+* T1) (α : T2 →+* I) (hf : Function.Injective f) (hfin : f.Finite) (hα : Function.Injective α) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ι : I →+* R) (g : T1 →+* R), Function.Injective ι ∧ ι.Finite ∧
      Function.Injective g ∧ g.comp f = ι.comp α ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : I →+* L), ∃ x : R →+* L, x.comp ι = e := by
  letI : Algebra T2 T1 := f.toAlgebra
  haveI : Module.Finite T2 T1 := hfin
  haveI : Module.IsTorsionFree T2 T1 := Module.isTorsionFree_iff_algebraMap_injective.2 hf
  let a : I →+* AlgebraicClosure (FractionRing I) :=
    (algebraMap (FractionRing I) _).comp (algebraMap I (FractionRing I))
  have ha : Function.Injective a := (algebraMap (FractionRing I) _).injective.comp (IsFractionRing.injective I _)
  letI : Algebra T2 (AlgebraicClosure (FractionRing I)) := (a.comp α).toAlgebra
  haveI : Module.IsTorsionFree T2 (AlgebraicClosure (FractionRing I)) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (ha.comp hα)
  haveI : Algebra.IsIntegral T2 T1 := Algebra.IsIntegral.of_finite T2 T1
  let g : T1 →ₐ[T2] AlgebraicClosure (FractionRing I) := IsAlgClosed.lift
  have hg : Function.Injective g.toRingHom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine CompatibilityTheory.Ideal.eq_bot_of_comap_eq_bot (R := T2) ?_
    rw [RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot,
      show g.toRingHom.comp (algebraMap T2 T1) = algebraMap T2 _ from RingHom.ext g.commutes]
    exact ha.comp hα
  letI : Algebra I (AlgebraicClosure (FractionRing I)) := a.toAlgebra
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := T2) (M := T1)
  let U : Subalgebra I (AlgebraicClosure (FractionRing I)) := Algebra.adjoin I (g '' (s : Set T1))
  have hmem : ∀ t, g t ∈ U := fun t => by
    have ht : t ∈ Submodule.span T2 (s : Set T1) := by rw [hs]; trivial
    induction ht using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul, Algebra.smul_def]
      exact U.mul_mem (U.algebraMap_mem (α c)) hx
  have hint : ∀ x ∈ g '' (s : Set T1), IsIntegral I x := by
    rintro _ ⟨t, -, rfl⟩
    obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := T2) t
    refine ⟨q.map α, hq.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap I _).comp α = g.toRingHom.comp (algebraMap T2 T1) from
      RingHom.ext fun c => (g.commutes c).symm]
    exact (Polynomial.hom_eval₂ q _ g.toRingHom t).symm.trans (by rw [hq0, map_zero])
  haveI hU : Module.Finite I U :=
    Module.Finite.iff_fg.2 (fg_adjoin_of_finite (s.finite_toSet.image _) hint)
  have hi : Function.Injective (algebraMap I U) := fun x y h => ha (congrArg Subtype.val h)
  refine ⟨U, inferInstance, inferInstance, algebraMap I U, g.toRingHom.codRestrict U hmem, hi,
    RingHom.finite_algebraMap.2 hU, fun x y h => hg (congrArg Subtype.val h),
    RingHom.ext fun c => Subtype.ext (g.commutes c), fun L _ _ e => ?_⟩
  haveI : Algebra.IsIntegral I U := Algebra.IsIntegral.of_finite I U
  exact pt_ext hi e

end ArtinGaloisProofs.DescentQuadraticField
