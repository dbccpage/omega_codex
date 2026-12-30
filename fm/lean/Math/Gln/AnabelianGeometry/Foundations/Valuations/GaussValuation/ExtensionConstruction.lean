import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdGaussExCore_exists {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (hz : Transcendental k₁ z) :
    ∃ W : ValuationSubring L, GrdGauss O z W := by
  let f : O →+* L := (algebraMap k₁ L).comp O.subtype
  let φ : O[X] →+* L := eval₂RingHom f z
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    have h1 : aeval z (Q.map O.subtype) = 0 := by
      rw [aeval_def, eval₂_map]; exact hQ
    have h2 : Q.map O.subtype = 0 := (transcendental_iff_injective.1 hz).eq_iff.1
      (h1.trans (map_zero _).symm)
    exact (Polynomial.map_injective _ Subtype.val_injective) (h2.trans (Polynomial.map_zero _).symm)
  let e : O[X] ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let m0 : Ideal O[X] := Ideal.map (C : O →+* O[X]) (IsLocalRing.maximalIdeal O)
  have hmO : (IsLocalRing.maximalIdeal O).IsPrime := (IsLocalRing.maximalIdeal.isMaximal O).isPrime
  have hm0 : m0.IsPrime := Ideal.isPrime_map_C_of_isPrime
  let P : Ideal φ.range := Ideal.map e m0
  have hP : P.IsPrime := Ideal.map_isPrime_of_equiv e
  let R := LocalSubring.ofPrime φ.range P
  obtain ⟨B, hB⟩ := R.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hB
  have hunit : ∀ s : φ.range, s ∉ P → (s : L) ∈ B ∧ (s : L)⁻¹ ∈ B := by
    intro s hs
    have hu : IsUnit (algebraMap φ.range R.toSubring s) :=
      IsLocalization.map_units R.toSubring (⟨s, hs⟩ : P.primeCompl)
    obtain ⟨u, hu'⟩ := hu
    have hval : ((u : R.toSubring) : L) = s := congrArg Subtype.val hu'
    have hinv : ((u⁻¹ : (R.toSubring)ˣ) : R.toSubring).1 = (s : L)⁻¹ := by
      rw [← hval]
      exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val u.mul_inv)
    exact ⟨hle (hval ▸ (u : R.toSubring).2), hle (hinv ▸ (u⁻¹ : (R.toSubring)ˣ).1.2)⟩
  have hnon : ∀ s : φ.range, s ∈ P → (s : L) ≠ 0 → (s : L)⁻¹ ∉ B := by
    intro s hs hs0 hinv
    have hsR : (s : L) ∈ R.toSubring := LocalSubring.le_ofPrime φ.range P s.2
    have hU : IsUnit (Subring.inclusion hle ⟨(s : L), hsR⟩) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
    have hU' : IsUnit (⟨(s : L), hsR⟩ : R.toSubring) := hloc.map_nonunit _ hU
    have hU'' : IsUnit (algebraMap φ.range R.toSubring s) := hU'
    rw [IsLocalization.AtPrime.isUnit_to_map_iff R.toSubring P] at hU''
    exact hU'' hs
  have hPmem : ∀ Q : O[X], e Q ∈ P ↔ ∀ n, Q.coeff n ∈ IsLocalRing.maximalIdeal O := by
    intro Q
    show e Q ∈ Ideal.map e m0 ↔ _
    rw [Ideal.mem_map_of_equiv, ← Ideal.mem_map_C_iff]
    constructor
    · rintro ⟨x, hx, hxe⟩
      exact e.injective hxe ▸ hx
    · exact fun h => ⟨Q, h, rfl⟩
  have he : ∀ Q : O[X], ((e Q : φ.range) : L) = φ Q := fun Q => rfl
  refine ⟨B, ?_, ?_⟩
  · ext c
    simp only [ValuationSubring.mem_comap]
    constructor
    · intro hc
      by_contra hcO
      have hc0 : c ≠ 0 := fun h => hcO (h ▸ O.zero_mem)
      have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
      have hcm : (⟨c⁻¹, hci⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rintro ⟨u, hu⟩
        apply hcO
        have h1 : ((u⁻¹ : Oˣ) : O).1 = c := by
          have h3 : ((u⁻¹ : Oˣ) : O).1 * (u : O).1 = 1 := by
            exact_mod_cast congrArg Subtype.val u.inv_mul
          rw [hu] at h3
          change _ * c⁻¹ = 1 at h3
          exact (mul_inv_eq_one₀ hc0).1 h3
        exact h1 ▸ (u⁻¹ : Oˣ).1.2
      have hs : e (C ⟨c⁻¹, hci⟩) ∈ P := (hPmem _).2 (fun n => by
        rw [coeff_C]; split_ifs
        · exact hcm
        · exact Ideal.zero_mem _)
      have hsv : ((e (C ⟨c⁻¹, hci⟩) : φ.range) : L) = algebraMap k₁ L c⁻¹ := by
        rw [he]; simp [φ, f]
      refine hnon _ hs ?_ ?_
      · rw [hsv, map_inv₀]; exact inv_ne_zero ((_root_.map_ne_zero _).2 hc0)
      · rw [hsv, map_inv₀, inv_inv]; exact hc
    · intro hc
      have : algebraMap k₁ L c = φ (C ⟨c, hc⟩) := by simp [φ, f]
      rw [this]
      exact hle (LocalSubring.le_ofPrime φ.range P ⟨_, rfl⟩)
  · intro Q hQ hu
    obtain ⟨i, hi⟩ := hu
    let Q' : O[X] := Q.toSubring O.toSubring (fun x hx => by
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
      exact hQ n)
    have hQ' : Q'.map O.subtype = Q := Polynomial.map_toSubring _ _ _
    have hval : ((e Q' : φ.range) : L) = aeval z Q := by
      rw [he, ← hQ', aeval_def, eval₂_map]; rfl
    have hnP : e Q' ∉ P := by
      rw [hPmem]
      intro h
      have h1 := h i
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
      apply h1
      rw [ValuationSubring.valuation_eq_one_iff]
      convert hi using 2
      exact Polynomial.coeff_toSubring' _ _ _
    obtain ⟨h1, h2⟩ := hunit _ hnP
    have h0 : ((e Q' : φ.range) : L) ≠ 0 := by
      intro h0
      apply hnP
      have : e Q' = 0 := Subtype.ext h0
      rw [this]; exact P.zero_mem
    rw [← hval]
    rw [← ValuationSubring.valuation_eq_one_iff B ⟨_, h1⟩]
    exact isUnit_iff_exists_inv.2 ⟨⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

end G
end PadicSections
