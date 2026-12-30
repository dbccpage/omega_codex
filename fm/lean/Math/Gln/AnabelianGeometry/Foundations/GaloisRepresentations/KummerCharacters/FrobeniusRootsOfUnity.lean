import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FiniteOrder

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem rootOfUnity_eq_one_of_valuation_sub_one_lt_one₃ {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (w : ValuationSubring E) (ξ : E) (M : ℕ)
    (hM : 0 < M) (hpM : ¬ p ∣ M) (hξ : ξ ^ M = 1) (hv : w.valuation (ξ - 1) < 1) : ξ = 1 := by
  by_contra hne
  have hξw : ξ ∈ w := by
    have h1 : w.valuation ξ ^ M = 1 := by rw [← map_pow, hξ, map_one]
    exact (w.valuation_le_one_iff _).1 (le_of_eq (pow_eq_one_iff_of_nonneg zero_le hM.ne' |>.1 h1))
  have hS : ∑ j ∈ Finset.range M, ξ ^ j = 0 := by
    have : (ξ - 1) * ∑ j ∈ Finset.range M, ξ ^ j = 0 := by
      rw [mul_comm, geom_sum_mul, hξ, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hj : ∀ j ∈ Finset.range M, w.valuation (ξ ^ j - 1) < 1 := by
    intro j _
    have : ξ ^ j - 1 = (ξ - 1) * ∑ i ∈ Finset.range j, ξ ^ i := by rw [mul_comm, geom_sum_mul]
    rw [this, map_mul]
    have hle : w.valuation (∑ i ∈ Finset.range j, ξ ^ i) ≤ 1 :=
      (w.valuation_le_one_iff _).2 (w.sum_mem (fun i _ => w.pow_mem hξw i))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hle) hv
  have hMv : w.valuation ((M : E)) < 1 := by
    have : (M : E) = -∑ j ∈ Finset.range M, (ξ ^ j - 1) := by
      rw [Finset.sum_sub_distrib, hS]; simp
    rw [this, Valuation.map_neg]
    exact Valuation.map_sum_lt _ (by simp) hj
  have hM0 : (M : E) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff E p]; exact hpM
  have hunit : ((M : E)) ^ (p - 1) = 1 := by
    have : ((M : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpM)
    have h2 := congrArg (ZMod.castHom (dvd_refl p) E) this
    simpa using h2
  have hv1 : w.valuation ((M : E)) ^ (p - 1) = 1 := by rw [← map_pow, hunit, map_one]
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have : w.valuation ((M : E)) = 1 := (pow_eq_one_iff_of_nonneg zero_le hp1).1 hv1
  rw [this] at hMv
  exact lt_irrefl _ hMv

theorem frobenius_rootOfUnity_eq_pow_card_residueField {C : Type} [Field C] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl C) p] (g : HE.GK C)
    (w : ValuationSubring (HE.Cl C)) (hF : HE.FrobAt g w) (c : HE.Cl C) (M : ℕ) (hM : 0 < M) (hpM : ¬ p ∣ M)
    (hc : c ^ M = 1) : g c = c ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  set Q := Nat.card (IsLocalRing.ResidueField (HE.below w))
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hM.ne'] at hc; exact zero_ne_one hc
  have hv1 : w.valuation c = 1 := by
    have h1 : w.valuation c ^ M = 1 := by rw [← map_pow, hc, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hM.ne').1 h1
  have hcw : c ∈ w := (w.valuation_le_one_iff _).1 (le_of_eq hv1)
  have hlt := hF.2 c hcw
  have hcQ0 : c ^ Q ≠ 0 := pow_ne_zero _ hc0
  set ξ := g c * (c ^ Q)⁻¹ with hξ
  have hξM : ξ ^ M = 1 := by
    rw [hξ, mul_pow, ← map_pow, hc, map_one, one_mul, inv_pow, ← pow_mul, mul_comm, pow_mul, hc, one_pow, inv_one]
  have hξv : w.valuation (ξ - 1) < 1 := by
    have : ξ - 1 = (g c - c ^ Q) * (c ^ Q)⁻¹ := by rw [hξ]; field_simp
    rw [this, map_mul, map_inv₀, map_pow, hv1, one_pow, inv_one, mul_one]
    exact hlt
  have := rootOfUnity_eq_one_of_valuation_sub_one_lt_one₃ p w ξ M hM hpM hξM hξv
  rw [hξ] at this
  exact (mul_inv_eq_one₀ hcQ0).1 this

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
