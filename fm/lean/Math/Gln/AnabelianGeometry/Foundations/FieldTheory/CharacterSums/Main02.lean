import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.GaussSumNondivisibilityKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.QuadraticSumNonzero

namespace PadicSections
namespace G

theorem character_sums_valuation : TwistedQuadraticSumValuation := by
  intro p hp hp2 F _ _ _ hq PP hPP
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have : CharP (IsLocalRing.ResidueField PP) p := charP_residueField_of_valuation_lt_one PP hp hPP
  have : IsAlgClosed (IsLocalRing.ResidueField PP) := isAlgClosed_residueField_algebraicClosure_rat PP
  let : Algebra (ZMod p) (IsLocalRing.ResidueField PP) := ZMod.algebra _ p
  let τ : F →ₐ[ZMod p] IsLocalRing.ResidueField PP := IsAlgClosed.lift
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_algebraicClosure_rat hp.pos
  let ζ : PP := ⟨ξ, mem_valuationSubring_of_pow_eq_one₂ PP ξ hp.ne_zero hξ.pow_eq_one⟩
  have hζ : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.of_map_of_injective (f := PP.subtype) hξ Subtype.val_injective
  let ψ : F → AlgebraicClosure ℚ := fun y => ((ζ ^ (Algebra.trace (ZMod p) F (y)).val : PP) : AlgebraicClosure ℚ)
  let χ : F → AlgebraicClosure ℚ := fun x => (InvTeichmullerCharacter PP τ.toRingHom x : AlgebraicClosure ℚ)
  have h2F : (2 : F) ≠ 0 := HhpSumsKey_two (F := F) hp2
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  have hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b := by
    intro a b
    simp only [ψ, map_add, ZMod.val_add]
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]; push_cast; rfl
  obtain ⟨c, hc⟩ := exists_trace_ne_zero_of_card_eq_sq (p := p) hq
  have hψc : ψ c ≠ 1 := by
    intro h
    have h' : ζ ^ (Algebra.trace (ZMod p) F (c)).val = 1 := Subtype.ext h
    rw [hζ.pow_eq_one_iff_dvd] at h'
    have hlt := ZMod.val_lt (Algebra.trace (ZMod p) F c)
    have h0 : (Algebra.trace (ZMod p) F (c)).val = 0 := Nat.eq_zero_of_dvd_of_lt h' hlt
    exact hc ((ZMod.val_eq_zero _).mp h0)
  have hχmul : ∀ a b, χ (a * b) = χ a * χ b := by
    intro a b; simp only [χ, invTeichmullerCharacter_mul]; push_cast; rfl
  have hχm1 : χ (-1) = -1 := by
    have hne : χ (-1) ≠ 1 := by
      intro h
      have h' : InvTeichmullerCharacter PP τ.toRingHom (-1) = 1 := Subtype.ext h
      have := eq_one_of_invTeichmullerCharacter_eq_one PP τ.toRingHom (-1) (neg_ne_zero.mpr one_ne_zero) h'
      exact h2F (by linear_combination -this)
    have hsq : χ (-1) * χ (-1) = 1 := by
      rw [← hχmul]; simp [χ, invTeichmullerCharacter_one]
    have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
    have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    linear_combination this
  have hqK : ((Fintype.card F : ℕ) : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : ∑ n : F, ψ (-2 * n) * χ n =
      ((∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (-2 * x)).val * InvTeichmullerCharacter PP τ.toRingHom x : PP) :
        AlgebraicClosure ℚ) := by simp [ψ, χ]
  have hGne : ∑ n : F, ψ (-2 * n) * χ n ≠ 0 := by
    rw [hG]; exact_mod_cast HhpSumsKeyB_Gne PP τ hq hp2 hζ
  refine ⟨ψ, χ, ⟨hψ0, hψadd, ⟨c, hψc⟩, fun a => by simp only [ψ, frobenius_trace_pow_char_of_card_eq_sq hq]⟩,
    ⟨by simp [χ, invTeichmullerCharacter_zero], by simp [χ, invTeichmullerCharacter_one], hχmul, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha h
    have h' : InvTeichmullerCharacter PP τ.toRingHom a = 1 := Subtype.ext h
    exact eq_one_of_invTeichmullerCharacter_eq_one PP τ.toRingHom a ha h'
  · have e : TwistedQuadraticSum ψ χ 0 = ∑ x : F, ψ ((-x) ^ 2 + 0 * (-x)) * χ (-x) :=
      (Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)).symm
    have e2 : ∑ x : F, ψ ((-x) ^ 2 + 0 * (-x)) * χ (-x) = -TwistedQuadraticSum ψ χ 0 := by
      rw [TwistedQuadraticSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : χ (-x) = χ (-1) * χ x := by rw [← hχmul]; simp
      rw [this, hχm1]; ring_nf
    rw [e2] at e
    have : (2 : AlgebraicClosure ℚ) * TwistedQuadraticSum ψ χ 0 = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · exact mul_ne_zero (sum_addChar_sq_add_mul_ne_zero ψ hψ0 hψadd c hψc h2F hqK 0) hGne
  · intro hmem
    have hDne : QuadraticGaussSumProduct ψ χ 1 ≠ 0 :=
      mul_ne_zero (sum_addChar_sq_add_mul_ne_zero ψ hψ0 hψadd c hψc h2F hqK 1) hGne
    have hS : TwistedQuadraticSum ψ χ 1 = ((∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (x ^ 2 + x)).val * InvTeichmullerCharacter PP τ.toRingHom x :
        PP) : AlgebraicClosure ℚ) := by simp [TwistedQuadraticSum, ψ, χ]
    have hD : QuadraticGaussSumProduct ψ χ 1 = (((∑ s : F, ζ ^ (Algebra.trace (ZMod p) F (s ^ 2 + s)).val) *
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (-2 * x)).val * InvTeichmullerCharacter PP τ.toRingHom x : PP) :
          AlgebraicClosure ℚ) := by rw [QuadraticGaussSumProduct, hG]; simp [ψ]
    apply HhpSumsKeyB_main PP τ hq hp2 hζ ⟨_, hmem⟩
    apply Subtype.val_injective
    have key : TwistedQuadraticSum ψ χ 1 ^ 2 = QuadraticGaussSumProduct ψ χ 1 * (TwistedQuadraticSum ψ χ 1 ^ 2 / QuadraticGaussSumProduct ψ χ 1) := by
      field_simp
    rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← hS, ← hD]
    exact key

end G
end PadicSections
