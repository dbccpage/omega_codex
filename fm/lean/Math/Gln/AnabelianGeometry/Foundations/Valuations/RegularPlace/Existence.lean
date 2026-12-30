import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RegularPlace.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.AlgebraicOverRationalField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_valuationSubring_of_monic_root₃ {L : Type} [Field L] (W : ValuationSubring L) (q : L[X])
    (hm : q.Monic) (hc : ∀ n, q.coeff n ∈ W) {z : L} (hz : q.eval z = 0) : z ∈ W := by
  have hl : q ∈ Polynomial.lifts W.toSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q', hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hi : IsIntegral W.toLocalSubring.toSubring z := by
    refine ⟨q', hqm, ?_⟩
    have : (q'.map W.toSubring.subtype).eval z = 0 := by
      rw [hq]; exact hz
    rw [Polynomial.eval_map] at this
    exact this
  exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring hi

theorem exists_valuationSubring_valuation_sub_lt_one {L : Type} [Field L] (k : Subfield L) {x : L} (hx : Transcendental k x)
    (c : k) (Y : Set L)
    (hY : ∀ y ∈ Y, ∃ r s : k[X], y = aeval x r / aeval x s ∧ (s ≠ 0 → aeval c s ≠ 0)) :
    ∃ W : ValuationSubring L, W.valuation (x - c) < 1 ∧ ∀ y ∈ Y, y ∈ W := by
  let P : Ideal k[X] := RingHom.ker (aeval c : k[X] →ₐ[k] k).toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let φ0 : k[X] →+* L := (aeval x : k[X] →ₐ[k] L).toRingHom
  have hu : ∀ q : P.primeCompl, IsUnit (φ0 q) := by
    rintro ⟨q, hq⟩
    have hq' : aeval c q ≠ 0 := hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq'
    refine isUnit_iff_ne_zero.2 ?_
    intro h
    exact hx ⟨q, hq0, h⟩
  let φ : Localization.AtPrime P →+* L := IsLocalization.lift hu
  have hφ : ∀ q : k[X], φ (algebraMap k[X] (Localization.AtPrime P) q) = aeval x q :=
    fun q => IsLocalization.lift_eq hu q
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing φ
  refine ⟨V, ?_, ?_⟩
  · have hmem : algebraMap k[X] (Localization.AtPrime P) (X - C c) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P]
      show aeval c (X - C c) = 0
      simp
    let y : V := φ.codRestrict V.toSubring hV (algebraMap k[X] (Localization.AtPrime P) (X - C c))
    have hy : (y : L) = x - c := by
      show φ _ = _
      rw [hφ]; simp; rfl
    have hyM : y ∈ IsLocalRing.maximalIdeal V := by
      intro hyu
      exact hmem (hloc.map_nonunit _ hyu)
    have := (ValuationSubring.valuation_lt_one_iff V y).1 hyM
    rw [hy] at this
    exact this
  · intro y hyY
    obtain ⟨r, s, e, hs⟩ := hY y hyY
    by_cases hs0 : aeval x s = 0
    · rw [e, hs0, div_zero]; exact V.zero_mem
    have hsne : s ≠ 0 := by rintro rfl; exact hs0 (by simp)
    have hsP : s ∈ P.primeCompl := hs hsne
    obtain ⟨u, hu'⟩ := IsLocalization.map_units (Localization.AtPrime P) (⟨s, hsP⟩ : P.primeCompl)
    have h1 : φ ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) * aeval x s = 1 := by
      rw [← hφ, ← show ((u : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) =
        algebraMap k[X] (Localization.AtPrime P) s from hu', ← map_mul, Units.inv_mul, map_one]
    have h2 : y = aeval x r * φ ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) := by
      rw [e, div_eq_mul_inv, eq_inv_of_mul_eq_one_left h1]
    rw [h2, ← hφ]
    exact mul_mem (hV _) (hV _)

end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial

theorem existsRegularPlaceAtConstant_holds : PadicSections.G.ExistsRegularPlaceAtConstant := by
  classical
  intro p hp ka K _ _ _ _ _ hK x hx F0
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (HE.Cl K) p := charP_closure_of_charP_base p ka
  have htr : Transcendental (ClosureConstantsSubfield (K := K) p) x := transcendental_of_not_mem_kSet p hx
  let Fm := IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {x}
  let q : HE.Cl K → (HE.Cl K)[X] := fun f => (minpoly Fm f).map (algebraMap Fm (HE.Cl K))
  have hrep : ∀ y : HE.Cl K, ∃ s : (ClosureConstantsSubfield (K := K) p)[X],
      y ∈ Fm → ∃ r : (ClosureConstantsSubfield (K := K) p)[X], y = aeval x r / aeval x s := by
    intro y
    by_cases hy : y ∈ Fm
    · obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ClosureConstantsSubfield (K := K) p) (α := x) (x := y)).1 hy
      exact ⟨s, fun _ => ⟨r, e⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose S hS using hrep
  let Cf : Finset (HE.Cl K) := F0.biUnion fun f => (q f).coeffs
  refine ⟨↑(Cf.biUnion fun y => ((S y).aroots (HE.Cl K)).toFinset), Finset.finite_toSet _, ?_⟩
  intro c hc hcE
  obtain ⟨W, hW, hY⟩ := exists_valuationSubring_valuation_sub_lt_one (ClosureConstantsSubfield (K := K) p) htr ⟨c, hc⟩ (↑Cf) (by
    intro y hy
    have hyF : y ∈ Fm := by
      obtain ⟨f, -, hf⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hf
      rw [Polynomial.coeff_map]
      exact ((minpoly Fm f).coeff n).2
    obtain ⟨r, e⟩ := hS y hyF
    refine ⟨r, S y, e, fun hs0 h => hcE ?_⟩
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨hs0, ?_⟩)⟩)
    have := Polynomial.aeval_algebraMap_apply (HE.Cl K)
      (⟨c, hc⟩ : ClosureConstantsSubfield (K := K) p) (S y)
    rw [h, map_zero] at this
    exact this)
  refine ⟨W, hW, fun f hf => ?_⟩
  have hint : IsIntegral Fm f :=
    (isAlgebraic_closure_over_adjoin_nonConstant p ka K hK x hx f).isIntegral
  refine mem_valuationSubring_of_monic_root₃ W (q f) ((minpoly.monic hint).map _) ?_ ?_
  · intro n
    by_cases h0 : (q f).coeff n = 0
    · rw [h0]; exact W.zero_mem
    · exact hY _ (Finset.mem_biUnion.2 ⟨f, hf, Polynomial.coeff_mem_coeffs h0⟩)
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval Fm f

end G
end PadicSections
