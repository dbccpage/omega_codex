import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.CommutatorStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem eq_one_of_pow_eq_one_linearOrderedCommGroupWithZero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · have := pow_lt_one₀ zero_le h1 hn
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact h1
  · have := one_lt_pow₀ h1 hn
    rw [h] at this
    exact absurd this (lt_irrefl _)

theorem eq_of_pow_eq_one_of_valuation_sub_lt_one {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (u : ValuationSubring F) (M : ℕ) (hM : 0 < M) (hc : Nat.Coprime M p) (α β : F)
    (hα : α ^ M = 1) (hβ : β ^ M = 1) (hv : u.valuation (α - β) < 1) : α = β := by
  have hp : p.Prime := Fact.out
  by_contra hne
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hβ
    exact zero_ne_one hβ
  have vβ : u.valuation β = 1 := eq_one_of_pow_eq_one_linearOrderedCommGroupWithZero _ M hM.ne' (by rw [← map_pow, hβ, map_one])
  have hξM : (α * β⁻¹) ^ M = 1 := by rw [mul_pow, hα, inv_pow, hβ, inv_one, one_mul]
  have hξ1 : α * β⁻¹ ≠ 1 := fun h => hne ((mul_inv_eq_one₀ hβ0).1 h)
  have vξ : u.valuation (α * β⁻¹) = 1 := eq_one_of_pow_eq_one_linearOrderedCommGroupWithZero _ M hM.ne' (by rw [← map_pow, hξM, map_one])
  have hvξ : u.valuation (α * β⁻¹ - 1) < 1 := by
    have e : α - β = β * (α * β⁻¹ - 1) := by field_simp
    rw [e, map_mul, vβ, one_mul] at hv
    exact hv
  have hvξk : ∀ k, u.valuation (1 - (α * β⁻¹) ^ k) < 1 := by
    intro k
    rw [← mul_neg_geom_sum, map_mul]
    have hS : u.valuation (∑ i ∈ Finset.range k, (α * β⁻¹) ^ i) ≤ 1 := by
      apply Valuation.map_sum_le
      intro i _
      rw [map_pow, vξ, one_pow]
    have h1 : u.valuation (1 - α * β⁻¹) < 1 := by rw [Valuation.map_sub_swap]; exact hvξ
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hS) h1
  have hsum : ∑ k ∈ Finset.range M, (α * β⁻¹) ^ k = 0 := by
    rw [geom_sum_eq hξ1, hξM, sub_self, zero_div]
  have hMv : u.valuation (M : F) < 1 := by
    have e : (M : F) = ∑ k ∈ Finset.range M, (1 - (α * β⁻¹) ^ k) := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    rw [e]
    exact Valuation.map_sum_lt _ one_ne_zero (fun k _ => hvξk k)
  have hZ0 : (M : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm
  have hZ : (M : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hZ0
  have hF : (M : F) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) F) hZ
    rw [map_pow, map_natCast, map_one] at this
    exact this
  have hM1 : u.valuation (M : F) = 1 :=
    eq_one_of_pow_eq_one_linearOrderedCommGroupWithZero _ (p - 1) (by have := hp.two_le; omega) (by rw [← map_pow, hF, map_one])
  rw [hM1] at hMv
  exact lt_irrefl _ hMv

theorem existsFrobeniusOnRootsOfUnity_holds : ExistsFrobeniusOnRootsOfUnity := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m'
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have : Fact p.Prime := ⟨hp⟩
  have hOm : HE.OmAx l D := hR.2.1
  have : FiniteDimensional K (D.Km m') := (hOm.2.2.2.2.2.2.2.1 m').1
  have hopen := IntermediateField.fixingSubgroup_isOpen (D.Km m')
  have hNorm : (D.Km m').fixingSubgroup.Normal := by
    have : Normal K (D.Km m') := (hOm.2.2.2.2.2.2.2.1 m').2.to_normal
    rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  obtain ⟨u, -, -, ph, n, -, hFr, hph⟩ := hR.1.2.2 _ hopen hNorm 1 ∅ Set.finite_empty
  rw [inv_one, one_mul] at hph
  refine ⟨ph, hph, n, hFr.1, fun ω M hM hc hω => ?_⟩
  have hv1 : u.valuation ω = 1 := eq_one_of_pow_eq_one_linearOrderedCommGroupWithZero _ M hM.ne' (by rw [← map_pow, hω, map_one])
  have hωu : ω ∈ u := (u.valuation_le_one_iff ω).1 (le_of_eq hv1)
  exact eq_of_pow_eq_one_of_valuation_sub_lt_one p u M hM hc (ph ω) (ω ^ (p ^ n))
    (by rw [← map_pow, hω, map_one]) (by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow])
    (hFr.2.2 ω hωu)

end G
end PadicSections
