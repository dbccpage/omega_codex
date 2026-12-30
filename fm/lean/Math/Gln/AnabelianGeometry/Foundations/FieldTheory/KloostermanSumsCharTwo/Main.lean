import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KloostermanSumsCharTwo.CrossTerms
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootOfUnityLiftUnique

namespace PadicSections
namespace G

open Finset

theorem kloostermanSums_holds : KloostermanSumValues := by
  classical
  intro F _ _ _ hq PP hPP
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have : CharP (IsLocalRing.ResidueField PP) 2 := charP_residueField_of_valuation_lt_one PP Nat.prime_two hPP
  have : IsAlgClosed (IsLocalRing.ResidueField PP) := isAlgClosed_residueField_algebraicClosure_rat PP
  let : Algebra (ZMod 2) (IsLocalRing.ResidueField PP) := ZMod.algebra _ 2
  let τ : F →ₐ[ZMod 2] IsLocalRing.ResidueField PP := IsAlgClosed.lift
  have hm : ((2 : ℕ) : PP) ∈ IsLocalRing.maximalIdeal PP := by
    rw [ValuationSubring.valuation_lt_one_iff]; convert hPP using 2
  have h2 : ((2 : ℕ) : PP) ∈ nonunits PP := hm
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨g, hg⟩ : ∃ g : F, orderOf g = 63 := ⟨g0, by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]⟩
  have hgne0 : g ≠ 0 := by rintro h; rw [h] at hg; simp at hg
  have hgne1 : g ≠ 1 := by rintro h; rw [h] at hg; simp at hg
  have hg21 : g ^ 21 ≠ 1 := by
    intro h; have := orderOf_dvd_of_pow_eq_one h; rw [hg] at this; norm_num at this
  have hg63 : g ^ 63 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  let ψ : F → AlgebraicClosure ℚ := fun y =>
    (((-1 : PP) ^ (Algebra.trace (ZMod 2) F y).val : PP) : AlgebraicClosure ℚ)
  let χ : F → AlgebraicClosure ℚ := fun x => (((InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 : PP) : AlgebraicClosure ℚ)
  have hpm : ∀ y : F, (-1 : PP) ^ (Algebra.trace (ZMod 2) F y).val =
      1 - 2 * (((Algebra.trace (ZMod 2) F y).val : ℕ) : PP) := by
    intro y
    have hl := ZMod.val_lt (Algebra.trace (ZMod 2) F y)
    interval_cases (Algebra.trace (ZMod 2) F y).val <;> norm_num
  have hχsum : ∑ x : F, (InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 = 0 := sum_invTeichmullerCharacter_pow_eq_zero PP τ.toRingHom g hg 3 (by norm_num)
  have hS : ∀ t : F, TwistedKloostermanSum ψ χ t = ((-2 * ∑ x : F,
      (((Algebra.trace (ZMod 2) F (x + t * x⁻¹)).val : ℕ) : PP) * (InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 : PP) :
        AlgebraicClosure ℚ) := by
    intro t
    have e : TwistedKloostermanSum ψ χ t = ((∑ x : F, (-1 : PP) ^ (Algebra.trace (ZMod 2) F (x + t * x⁻¹)).val *
        (InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 : PP) : AlgebraicClosure ℚ) := by simp [TwistedKloostermanSum, ψ, χ]
    rw [e]; congr 1
    simp_rw [hpm, sub_mul, sum_sub_distrib, one_mul, hχsum, mul_assoc, ← mul_sum]
    ring
  have hχ1 : InvTeichmullerCharacter PP τ.toRingHom 1 = 1 := invTeichmullerCharacter_one PP τ.toRingHom
  have h4 : IsLocalRing.residue PP (4 : PP) = 0 := by
    have : ((4 : ℕ) : IsLocalRing.ResidueField PP) = 0 := by
      rw [CharP.cast_eq_zero_iff _ 2]; norm_num
    rw [map_ofNat]; exact_mod_cast this
  have c2 : ((2 : PP) : AlgebraicClosure ℚ) = 2 := map_ofNat PP.subtype 2
  have c4 : ((4 : PP) : AlgebraicClosure ℚ) = 4 := map_ofNat PP.subtype 4
  have h2r : IsLocalRing.residue PP (2 : PP) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]; simpa using hm
  have hT1 : NormalizedKloostermanSq ψ χ 1 ∈ PP := by
    obtain ⟨E, hE⟩ := kloostermanSum_eq_two_mul_add_four_mul PP τ hq g hg 1
    have hr := residue_sum_teichmullerTraceCrossTerm_mul_cube PP τ hq 1
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact CharTwo.two_eq_zero
    rw [h11, map_zero] at hr
    obtain ⟨d, hd⟩ := exists_eq_two_mul_of_isPow64FixedModTwo PP _ (isPow64FixedModTwo_sum_crossTerm PP τ h2 hq 1) hr
    have e : NormalizedKloostermanSq ψ χ 1 = (((d + E) ^ 2 : PP) : AlgebraicClosure ℚ) := by
      unfold NormalizedKloostermanSq
      rw [one_pow, hS, hE, hd]
      simp only [χ, hχ1]
      push_cast
      simp only [c2, c4]
      field_simp
      ring
    rw [e]; exact SetLike.coe_mem _
  have hTg : NormalizedKloostermanSq ψ χ g ∉ PP := by
    obtain ⟨E, hE⟩ := kloostermanSum_eq_two_mul_add_four_mul PP τ hq g hg (g ^ 21)
    have hr := residue_sum_teichmullerTraceCrossTerm_mul_cube PP τ hq (g ^ 21)
    have hne : (1 : F) + g ^ 21 ≠ 0 := by
      intro h; apply hg21
      have : g ^ 21 = -1 := by linear_combination h
      rw [this, CharTwo.neg_eq]
    have hU : IsLocalRing.residue PP
        (∑ x : F, TeichmullerTraceCrossTerm PP τ (g ^ 21) x * (InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 + 2 * E) ≠ 0 := by
      rw [map_add, map_mul, h2r, zero_mul, add_zero, hr]
      intro h; apply hne
      exact (map_eq_zero_iff τ.toRingHom τ.toRingHom.injective).mp h
    have hχg : (InvTeichmullerCharacter PP τ.toRingHom) (g ^ 21) ^ 3 = 1 := by
      rw [← invTeichmullerCharacter_pow PP τ.toRingHom (g ^ 21) 3, ← pow_mul, hg63, hχ1]
    intro hmem
    have e : NormalizedKloostermanSq ψ χ g = (((∑ x : F, TeichmullerTraceCrossTerm PP τ (g ^ 21) x * (InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 + 2 * E) ^ 2 :
        PP) : AlgebraicClosure ℚ) / 4 := by
      unfold NormalizedKloostermanSq
      rw [hS, hE]
      simp only [χ, hχg]
      push_cast
      simp only [c2, c4]
      field_simp
      ring
    rw [e] at hmem
    have hw : (∑ x : F, TeichmullerTraceCrossTerm PP τ (g ^ 21) x * (InvTeichmullerCharacter PP τ.toRingHom) x ^ 3 + 2 * E) ^ 2 =
        4 * (⟨_, hmem⟩ : PP) := by
      apply Subtype.ext
      push_cast
      simp only [c2, c4]
      field_simp
    have := congrArg (IsLocalRing.residue PP) hw
    rw [map_pow, map_mul, h4, zero_mul] at this
    exact hU ((pow_eq_zero_iff two_ne_zero).mp this)
  refine ⟨ψ, χ, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, g, hgne0, hgne1, hT1, hTg⟩
  · simp [ψ]
  · intro a b
    have hsq : (-1 : PP) ^ 2 = 1 := by norm_num
    simp only [ψ, map_add, ZMod.val_add]
    rw [← pow_eq_pow_mod _ hsq, pow_add]; push_cast; rfl
  · obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod 2) F 1
    refine ⟨c, ?_⟩
    have : Fact (1 < 2) := ⟨by norm_num⟩
    simp only [ψ, hc, ZMod.val_one, pow_one]
    push_cast
    norm_num
  · intro a; simp only [ψ, trace_sq_eq_trace_of_card_eq_64 hq]
  · simp [χ, invTeichmullerCharacter_zero]
  · simp only [χ]; rw [hχ1]; simp
  · intro a b; simp only [χ, invTeichmullerCharacter_mul, mul_pow]; push_cast; rfl
  · intro a ha
    constructor
    · intro h
      have h' : (InvTeichmullerCharacter PP τ.toRingHom) (a ^ 3) = 1 := by rw [invTeichmullerCharacter_pow]; exact Subtype.ext h
      exact eq_one_of_invTeichmullerCharacter_eq_one PP τ.toRingHom _ (pow_ne_zero _ ha) h'
    · intro h
      simp only [χ]
      rw [← invTeichmullerCharacter_pow, h, invTeichmullerCharacter_one]; rfl

end G
end PadicSections
