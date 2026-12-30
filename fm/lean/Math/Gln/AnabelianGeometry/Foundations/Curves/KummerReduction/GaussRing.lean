import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.ValuationRingUnique
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem kummerGaussRingUnique_holds : KummerGaussRingUnique := by
  intro F _ A Fb _ res hsurj hres0 l hl f hf hnp F' _ _ y hy hyF Fb' _ _ yb hyb hyFb
  classical
  have hirr := irreducible_X_pow_sub_C_of_prime_of_not_pow hl hnp
  obtain ⟨B, hB⟩ := PadicSections.K.S3SpecCut.pointExtensionExists_holds F F' A
  have hyB := root_mem_valuationSubring_of_pow_eq hB hl.ne_zero hf hy
  set q : Fb[X] := X ^ l - C (res ⟨f, hf⟩) with hq
  haveI : Fact (Irreducible q) := ⟨hirr⟩
  set φ := ResidueFieldMapOver res hB hsurj hres0 with hφ
  set t : IsLocalRing.ResidueField B := IsLocalRing.residue B ⟨y, hyB⟩ with htdef
  have ht0 : t ^ l = φ (res ⟨f, hf⟩) := by
    rw [hφ, residueFieldMapOver_res, htdef, ← map_pow]
    congr 1
    apply Subtype.ext
    simp [hy]
  have ht : q.eval₂ φ t = 0 := by simp [hq, ht0]
  have hb : q.eval₂ (algebraMap Fb Fb') yb = 0 := by simp [hq, hyb]
  let α : AdjoinRoot q →+* IsLocalRing.ResidueField B := AdjoinRoot.lift φ t ht
  let β : AdjoinRoot q →+* Fb' := AdjoinRoot.lift (algebraMap Fb Fb') yb hb
  have hαs : Function.Surjective α := by
    intro w
    obtain ⟨zB, rfl⟩ := IsLocalRing.residue_surjective w
    obtain ⟨a, ha, hz⟩ :=
      (mem_iff_exists_sum_integral_coeff_root_pow res hB hsurj hres0 hl.pos hf hirr hy hyF zB).1 zB.2
    refine ⟨AdjoinRoot.mk q (∑ i, C (res ⟨a i, ha i⟩) * X ^ (i : ℕ)), ?_⟩
    have hzB : zB = ∑ i, ValuationOverInclusion hB ⟨a i, ha i⟩ * (⟨y, hyB⟩ : B) ^ (i : ℕ) :=
      Subtype.ext (by simp [hz])
    rw [AdjoinRoot.lift_mk, hzB]
    simp [eval₂_finsetSum, map_sum, hφ, residueFieldMapOver_res, htdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow]
    exact congrArg _ (congrArg _ (Subtype.ext (by simp)))
  have hβs : Function.Surjective β := by
    intro w
    have hint := isIntegral_of_pow_eq_algebraMap hl.pos hyb
    have hw : w ∈ Algebra.adjoin Fb ({yb} : Set Fb') := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hyFb]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨p, rfl⟩ := hw
    exact ⟨AdjoinRoot.mk q p, by rw [AdjoinRoot.lift_mk]; rfl⟩
  let e : AdjoinRoot q ≃+* IsLocalRing.ResidueField B :=
    RingEquiv.ofBijective α ⟨α.injective, hαs⟩
  have he : ∀ x, e x = α x := fun x => rfl
  let res' : B →+* Fb' := (β.comp e.symm.toRingHom).comp (IsLocalRing.residue B)
  have hres' : ∀ b : B, res' b = β (e.symm (IsLocalRing.residue B b)) := fun b => rfl
  refine ⟨B, res', hB, fun B₂ h₂ => valuationSubring_unique_of_irreducible_residue res h₂ hB hsurj hres0 hl.pos hf hirr hy hyF,
    exists_valuation_eq_valuation_algebraMap_kummer res hB hsurj hres0 hl.pos hf hirr hy hyF, ?_, ?_, ?_, hyB, ?_⟩
  · exact hβs.comp (e.symm.surjective.comp IsLocalRing.residue_surjective)
  · intro a
    have hinj : Function.Injective (β.comp e.symm.toRingHom) :=
      β.injective.comp e.symm.injective
    rw [show res' a = (β.comp e.symm.toRingHom) (IsLocalRing.residue B a) from rfl,
      map_eq_zero_iff _ hinj, IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.valuation_lt_one_iff B a
  · intro a ha ha'
    have h1 : IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩ = e (AdjoinRoot.of q (res ⟨a, ha⟩)) := by
      rw [he, AdjoinRoot.lift_of, hφ, residueFieldMapOver_res]; rfl
    rw [hres', h1, RingEquiv.symm_apply_apply, AdjoinRoot.lift_of]
  · have h1 : t = e (AdjoinRoot.root q) := by rw [he, AdjoinRoot.lift_root]
    rw [hres', ← htdef, h1, RingEquiv.symm_apply_apply, AdjoinRoot.lift_root]

end G
end PadicSections
