import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.GaussSumNonzero

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticWeightCharSum

open Classical

variable {F : Type} [Field F] [Fintype F]

lemma chi_sum_inv {χ : F → AlgebraicClosure ℚ} (hχ : IsFaithfulMulChar χ) (hF : 2 < Fintype.card F) :
    ∑ ζ : Fˣ, χ ((ζ⁻¹ : Fˣ) : F) = 0 := by
  classical
  obtain ⟨c0, c1, cmul, cfaith⟩ := hχ
  have hU : 1 < Fintype.card Fˣ := by rw [Fintype.card_units]; omega
  obtain ⟨ζ₀, hζ₀⟩ := Fintype.exists_ne_of_one_lt_card hU 1
  have hinv : ∑ ζ : Fˣ, χ ((ζ⁻¹ : Fˣ) : F) = ∑ ζ : Fˣ, χ (ζ : F) :=
    Fintype.sum_equiv (Equiv.inv Fˣ) _ _ (fun _ => rfl)
  rw [hinv]
  have hsh : ∑ ζ : Fˣ, χ (ζ : F) = χ (ζ₀ : F) * ∑ ζ : Fˣ, χ (ζ : F) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft ζ₀) _ _ (fun ζ => ?_)).symm
    simp [cmul]
  have hne : χ (ζ₀ : F) ≠ 1 := fun h => hζ₀ (Units.ext (cfaith _ ζ₀.ne_zero h))
  have h2 : (1 - χ (ζ₀ : F)) * ∑ ζ : Fˣ, χ (ζ : F) = 0 := by
    rw [sub_mul, one_mul, ← hsh, sub_self]
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hne
  · exact h

lemma wt_sum (p : ℕ) [NeZero p] {ψ χ : F → AlgebraicClosure ℚ} (hχ : IsFaithfulMulChar χ) (hF : 2 < Fintype.card F) :
    ∑ h : ShiftScaleGroup p F, QuadraticFamilyWeight p ψ χ h = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [QuadraticFamilyWeight, ← Finset.mul_sum, chi_sum_inv hχ hF, mul_zero, Finset.sum_const_zero]

lemma psi_half {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2) {ψ : F → AlgebraicClosure ℚ}
    (hψ : IsTraceAddChar p ψ) (u : F) : ψ ((u + u ^ p) / 2) = ψ u := by
  have := Fact.mk hp
  obtain ⟨h0, hadd, -, hpow⟩ := hψ
  have h2 : (2 : F) ≠ 0 := GaussSumProductNonzero.two_ne hp hp2
  have h2p : (2 : F) ^ p = 2 := by
    have := map_natCast (frobenius F p) 2
    rw [frobenius_def] at this
    exact_mod_cast this
  have e : (u + u ^ p) / 2 = u / 2 + (u / 2) ^ p := by
    rw [div_pow, h2p, add_div]
  have e2 : u / 2 + u / 2 = u := by
    rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ h2]
  rw [e, hadd, hpow, ← hadd, e2]

end QuadraticWeightCharSum
end G
end PadicSections
