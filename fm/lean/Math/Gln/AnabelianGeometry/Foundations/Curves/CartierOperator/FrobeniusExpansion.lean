import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]

theorem isExp_pow_char {V : C.CurvePlace₂} {t b : C.F} (ht : B.IsUnif V t) {a : ℤ → Ω}
    (ha : C.IsExp V t b a) :
    C.IsExp V t (b ^ p) (fun m => if (p : ℤ) ∣ m then a (m / p) ^ p else 0) := by
  obtain ⟨M, hM, hN⟩ := ha
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hγ0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  refine ⟨M * p, fun i hi => ?_, fun N => ?_⟩
  · dsimp only
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left q hp0.ne', hM q (by nlinarith), zero_pow hp.out.ne_zero]
    · rfl
  · set N0 := N / p
    have h1 := hN N0
    set S := ∑ i ∈ Finset.Icc (-(N0 : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i)
    have hS : S ^ p = ∑ m ∈ Finset.Icc (-(N : ℤ)) (M * p),
        algebraMap Ω C.F (if (p : ℤ) ∣ m then a (m / p) ^ p else 0) * t ^ (-m) := by
      have himg : (Finset.Icc (-(N0 : ℤ)) M).image (· * (p : ℤ)) ⊆ Finset.Icc (-(N : ℤ)) (M * p) := by
        intro m hm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
        rw [Finset.mem_Icc] at hi ⊢
        have hN0 : ((N0 : ℕ) : ℤ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
        constructor <;> nlinarith
      have hzero : ∀ m ∈ Finset.Icc (-(N : ℤ)) (M * p),
          m ∉ (Finset.Icc (-(N0 : ℤ)) M).image (· * (p : ℤ)) →
          algebraMap Ω C.F (if (p : ℤ) ∣ m then a (m / p) ^ p else 0) * t ^ (-m) = 0 := by
        intro m hm hni
        split_ifs with hd
        · exfalso
          obtain ⟨q, rfl⟩ := hd
          apply hni
          refine Finset.mem_image.2 ⟨q, ?_, by ring⟩
          rw [Finset.mem_Icc] at hm ⊢
          constructor
          · have : -q ≤ (N : ℤ) / p := Int.le_ediv_of_mul_le hp0 (by nlinarith)
            have e : (N : ℤ) / p = ((N / p : ℕ) : ℤ) := (Int.natCast_div N p).symm
            rw [e] at this; omega
          · nlinarith
        · rw [map_zero, zero_mul]
      rw [← Finset.sum_subset himg hzero, Finset.sum_image (fun x _ y _ h =>
        mul_right_cancel₀ hp0.ne' h), sum_pow_char]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (dvd_mul_left _ _), Int.mul_ediv_cancel _ hp0.ne', mul_pow, map_pow]
      congr 1
      rw [← zpow_natCast, ← zpow_mul]; ring_nf
    rw [← hS, ← sub_pow_char, map_pow]
    have h2 : V.1.valuation (b - S) ^ p ≤ (V.1.valuation t ^ ((N0 : ℤ) + 1)) ^ p :=
      pow_le_pow_left₀ zero_le h1 p
    refine h2.trans ?_
    rw [← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ hγ0 ht.1]
    have : N < (N / p) * p + p := Nat.lt_div_mul_add hp.out.pos
    have : ((N : ℕ) : ℤ) + 1 ≤ ((N0 : ℕ) : ℤ) * p + p := by exact_mod_cast this
    nlinarith

end PadicSections.G.Mv
