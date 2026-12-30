import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.FrobeniusFixed
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.PrimitiveRootGenerator

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersUniformizer

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits CyclotomicIntegersLocal CyclotomicIntegersFinite CyclotomicUniformizerCandidate CyclotomicFrobeniusFixed

variable (l : ℕ) [Fact l.Prime]

theorem dvd_of_fix {N q : ℕ} (hN : 1 ≤ N) (hq : 2 ≤ q) {p : PadicAlgCl l}
    (hfix : ∀ x ∈ PadicCyclotomicIntegers l N, Dvd l N p (x ^ q - x)) {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N)
    (hlt : ‖x‖ < 1) : Dvd l N p x := by
  obtain ⟨y, hy, e⟩ := hfix x hx
  set u := x ^ (q - 1) - 1 with hu
  have huO : u ∈ PadicCyclotomicIntegers l N := Subring.sub_mem _ (Subring.pow_mem _ hx _) (Subring.one_mem _)
  have hpow : ‖x ^ (q - 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
  have hu1 : ‖u‖ = 1 := by
    apply le_antisymm (norm_le_one l hN huO)
    have h := PadicAlgCl.isNonarchimedean l (x ^ (q - 1)) (-u)
    rw [hu, neg_sub, add_sub_cancel, norm_one, norm_sub_rev] at h
    rcases le_max_iff.1 h with h' | h'
    · exact absurd h' (not_le.2 hpow)
    · exact h'
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hxu : x ^ q - x = x * u := by
    rw [hu, mul_sub, mul_one, ← pow_succ']; congr 2; omega
  refine ⟨y * u⁻¹, Subring.mul_mem _ hy (inv_mem l hN huO hu1), ?_⟩
  rw [hxu] at e
  calc x = x * u * u⁻¹ := by field_simp
    _ = p * (y * u⁻¹) := by rw [e]; ring

theorem exists_unif {N : ℕ} (hN : 1 ≤ N) : ∃ p ∈ PadicCyclotomicIntegers l N, p ≠ 0 ∧ ‖p‖ < 1 ∧
    ∀ x ∈ PadicCyclotomicIntegers l N, ‖x‖ < 1 → Dvd l N p x := by
  have hl := (Fact.out : l.Prime)
  set a := N.factorization l
  set m := N / l ^ a
  have hNm : l ^ a * m = N := Nat.ordProj_mul_ordCompl_eq_self N l
  have cop : Nat.Coprime l m := Nat.coprime_ordCompl hl (by omega)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hNm; omega
    · exact h
  have hmod := Nat.ModEq.pow_totient cop
  have h1 : 1 ≤ l ^ Nat.totient m := Nat.one_le_pow _ _ hl.pos
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1).1 hmod.symm
  have hq : l ^ Nat.totient m = 1 + m * t := by omega
  have hq2 : 2 ≤ l ^ Nat.totient m :=
    le_trans hl.two_le (Nat.le_self_pow (Nat.totient_pos.2 hm).ne' l)
  obtain ⟨ζ, hζ⟩ := exists_prim l N hN
  by_cases ha : a = 0
  · have hmN : m = N := by rw [ha, pow_zero, one_mul] at hNm; exact hNm
    refine ⟨(l : PadicAlgCl l), natCast_mem l N l, Nat.cast_ne_zero.2 hl.ne_zero, norm_l_lt l, ?_⟩
    have hfix := frob_fix l hN (natCast_mem l N l) ⟨1, Subring.one_mem _, by ring⟩ hζ hq
      ⟨0, Subring.zero_mem _, by rw [hmN, hζ.pow_eq_one]; ring⟩
    exact fun x hx hlt => dvd_of_fix l hN hq2 hfix hx hlt
  · have hη : IsPrimitiveRoot (ζ ^ m) (l ^ a) := hζ.pow (by omega) (by rw [← hNm, mul_comm])
    have hηN : (ζ ^ m) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hpO : ζ ^ m - 1 ∈ PadicCyclotomicIntegers l N := Subring.sub_mem _ (root_mem l hηN) (Subring.one_mem _)
    refine ⟨ζ ^ m - 1, hpO, sub_ne_zero.2 (hη.ne_one (Nat.one_lt_pow ha hl.one_lt)),
      norm_sub_one_lt l hN hη.pow_eq_one hηN, ?_⟩
    have hfix := frob_fix l hN hpO (l_dvd l (by omega) hη hηN) hζ hq
      ⟨1, Subring.one_mem _, by ring⟩
    exact fun x hx hlt => dvd_of_fix l hN hq2 hfix hx hlt

end CyclotomicIntegersUniformizer
end G
end PadicSections
