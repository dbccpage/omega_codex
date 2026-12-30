import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.GaussRingMembership
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ValuationRingExtension

noncomputable section

universe u

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open Polynomial

theorem kummerGaussRing_holds : KummerGaussRing.{u} := by
  intro F _ A Fb _ res hsurj hres0 F' _ _ N y f hN hy hgen hdeg hf hv hirr
  obtain ⟨B, hBc⟩ := exists_valuationSubring_lying_over (F' := F') A
  obtain ⟨ι, hι⟩ := exists_residueField_map A res hsurj hres0 B hBc
  have hyB : y ∈ B := (B.valuation_le_one_iff _).1 (valuation_kummerRoot_eq_one A B hBc N hN y f hy hf hv).le
  have hmem := mem_gaussRing_iff_exists_sum A res B hBc ι hι N hN y f hy hf hv hirr hgen
  set yb := IsLocalRing.residue B ⟨y, hyB⟩ with hyb
  have hadj : IntermediateField.adjoin ι.fieldRange {yb} = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨⟨z, hz⟩, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, ha, hza⟩ := (hmem z).1 hz
    have hzs : (⟨z, hz⟩ : B) = ∑ t ∈ Finset.range N,
        (⟨algebraMap F F' (a t), (hBc _).2 (ha t)⟩ : B) * ⟨y, hyB⟩ ^ t :=
      Subtype.ext (by push_cast; exact hza)
    rw [hzs, map_sum]
    refine sum_mem fun t _ => ?_
    rw [map_mul, map_pow, ← hι _ (ha t)]
    refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self _ yb) t)
    exact IntermediateField.algebraMap_mem _
      (⟨ι (res ⟨a t, ha t⟩), RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩ : ι.fieldRange)
  have hfB : algebraMap F F' f ∈ B := (hBc f).2 hf
  have hz : yb ^ N = ι (res ⟨f, hf⟩) := by
    rw [hι f hf hfB, hyb, ← map_pow]
    congr 1
    exact Subtype.ext (by simp [hy])
  refine ⟨B, hBc, fun B2 h2 => ?_, fun z => ?_, hyB, ι, hι, hadj, ?_⟩
  · obtain ⟨ι2, hι2⟩ := exists_residueField_map A res hsurj hres0 B2 h2
    have hmem2 := mem_gaussRing_iff_exists_sum A res B2 h2 ι2 hι2 N hN y f hy hf hv hirr hgen
    ext z
    rw [hmem2, hmem]
  · obtain ⟨a, rfl⟩ := exists_eq_sum_mul_kummerRoot_pow N hN y f hy hgen z
    by_cases h0 : ∀ t < N, a t = 0
    · refine ⟨0, ?_⟩
      rw [Finset.sum_eq_zero fun t ht => by rw [h0 t (Finset.mem_range.1 ht), map_zero, zero_mul]]
      simp
    · push_neg at h0
      obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.range N)
        (fun t => B.valuation (algebraMap F F' (a t))) ⟨0, Finset.mem_range.2 hN⟩
      have hs' := Finset.mem_range.1 hs
      have has : a s ≠ 0 := by
        intro has
        obtain ⟨t, ht, hat⟩ := h0
        have := hmax t (Finset.mem_range.2 ht)
        rw [has, map_zero, map_zero] at this
        exact hat (by simpa using le_antisymm this zero_le)
      exact ⟨a s, valuation_kummer_sum_eq A res B hBc ι hι N hN y f hy hf hv hirr a s hs' has
        fun t ht => hmax t (Finset.mem_range.2 ht)⟩
  · let e := ι.rangeRestrictFieldEquiv
    have hirrK : Irreducible (X ^ N - C (e (res ⟨f, hf⟩))) := by
      have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).2 hirr
      simpa [Polynomial.map_sub, Polynomial.map_pow] using this
    have hmK : (X ^ N - C (e (res ⟨f, hf⟩))).Monic := monic_X_pow_sub_C _ hN.ne'
    have haeK : aeval yb (X ^ N - C (e (res ⟨f, hf⟩))) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.2 hz
    have hmin := minpoly.eq_of_irreducible_of_monic hirrK haeK hmK
    have hint : IsIntegral ι.fieldRange yb := ⟨_, hmK, haeK⟩
    have h1 := IntermediateField.adjoin.finrank hint
    rw [hadj, IntermediateField.finrank_top', ← hmin, natDegree_X_pow_sub_C] at h1
    exact h1

end Z
end G
end PadicSections
