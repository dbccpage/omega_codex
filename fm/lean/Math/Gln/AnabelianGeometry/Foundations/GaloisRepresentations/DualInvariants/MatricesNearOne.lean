import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.RootsOfUnityNearOne

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Matrix

theorem eq_one_of_pow_prime_pow_eq_one_of_norm_lt {l : ℕ} [Fact l.Prime] (a : ℕ) : ∀ η : EllAdicAlgClosure l,
    ‖η - 1‖ ^ (l - 1) < ‖(l : EllAdicAlgClosure l)‖ → η ^ (l ^ a) = 1 → η = 1 := by
  induction a with
  | zero => intro η _ h; simpa using h
  | succ a ih =>
    intro η hη h
    have hη1 : ‖η - 1‖ < 1 := by
      by_contra hc
      push Not at hc
      have : 1 ≤ ‖η - 1‖ ^ (l - 1) := one_le_pow₀ hc
      linarith [ellAdicAlgClosure_norm_prime_lt_one l]
    have hν : (η ^ (l ^ a)) ^ l = 1 := by rw [← pow_mul, ← pow_succ]; exact h
    have hb : ‖η ^ (l ^ a) - 1‖ ^ (l - 1) < ‖(l : EllAdicAlgClosure l)‖ :=
      lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_sub_one_le_norm_sub_one₅ η hη1 _) _) hη
    exact ih η hη (eq_one_of_pow_prime_eq_one_of_norm_lt _ hν hb)

theorem rootOfUnity_eq_one_of_norm_sub_one_lt₂ {l : ℕ} [Fact l.Prime] (η : EllAdicAlgClosure l) (N : ℕ) (hN : 1 ≤ N) (hη : η ^ N = 1)
    (h1 : ‖η - 1‖ ^ (l - 1) < ‖(l : EllAdicAlgClosure l)‖) : η = 1 := by
  have hη1 : ‖η - 1‖ < 1 := by
    by_contra hc
    push Not at hc
    have : 1 ≤ ‖η - 1‖ ^ (l - 1) := one_le_pow₀ hc
    linarith [ellAdicAlgClosure_norm_prime_lt_one l]
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) l
    (Fact.out : l.Prime).one_lt.ne'
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hNm; omega
    · exact h
  have hμ : (η ^ (l ^ a)) ^ m = 1 := by rw [← pow_mul, ← hNm]; exact hη
  have hμ1 := eq_one_of_pow_eq_one_of_not_dvd_of_norm_sub_one_lt _ m hm0 hm hμ (lt_of_le_of_lt (norm_pow_sub_one_le_norm_sub_one₅ η hη1 _) hη1)
  exact eq_one_of_pow_prime_pow_eq_one_of_norm_lt a η h1 hμ1

theorem mul_self_eq_trace_smul_sub_one_of_det_eq_one {F : Type} [CommRing F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | ring1 | linear_combination -hdet

theorem trace_pow_eq_of_det_one {F : Type} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det = 1)
    (ζ : F) (hζ0 : ζ ≠ 0) (ht : A.trace = ζ + ζ⁻¹) (n : ℕ) :
    (A ^ n).trace = ζ ^ n + ζ⁻¹ ^ n := by
  have hrec : ∀ n, (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - (A ^ n).trace := by
    intro n
    rw [show A ^ (n + 2) = A ^ n * (A * A) by rw [pow_add, pow_two],
      mul_self_eq_trace_smul_sub_one_of_det_eq_one A hdet, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, ← pow_succ]
  have key : ∀ n, (A ^ n).trace = ζ ^ n + ζ⁻¹ ^ n ∧
      (A ^ (n + 1)).trace = ζ ^ (n + 1) + ζ⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp; norm_num
      · simpa using ht
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
      rw [show n + 1 + 1 = n + 2 from rfl, hrec, ih.1, ih.2, ht]
      linear_combination (ζ⁻¹ ^ n + ζ ^ n) * hz
  exact (key n).1

theorem traceSqEqFourOfPowFixedRowVector_holds : TraceSqEqFourOfPowFixedRowVector := by
  intro l _ A hdet hclose w hw N hN hfix
  obtain ⟨t, htdef⟩ : ∃ t : EllAdicAlgClosure l, t = A.trace := ⟨_, rfl⟩
  have h2 : (2 : EllAdicAlgClosure l) ≠ 0 := two_ne_zero
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) (by norm_num : 0 < 2)
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : EllAdicAlgClosure l, ζ = (t + d) / 2 := ⟨_, rfl⟩
  have hζ : ζ ^ 2 - t * ζ + 1 = 0 := by
    rw [hζdef]; linear_combination (1 / 4 : EllAdicAlgClosure l) * hd
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h] at hζ; simp at hζ
  have ht : t = ζ + ζ⁻¹ := by
    field_simp; linear_combination -hζ
  have htr := trace_pow_eq_of_det_one A hdet ζ hζ0 (htdef ▸ ht) N
  have hdet0 : (A ^ N - 1).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw, ?_⟩
    rw [Matrix.vecMul_sub, hfix, Matrix.vecMul_one, sub_self]
  have hdB : (A ^ N - 1).det = (A ^ N).det - (A ^ N).trace + 1 := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  rw [hdB, Matrix.det_pow, hdet, one_pow, htr] at hdet0
  have hzN : ζ ^ N = 1 := by
    have hz0 : ζ ^ N ≠ 0 := pow_ne_zero _ hζ0
    have : (ζ ^ N - 1) ^ 2 = 0 := by
      rw [inv_pow] at hdet0
      field_simp at hdet0
      linear_combination -hdet0
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one_of_pos ζ N (by omega) hzN
  have ht2 : ‖t - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
    have : t - 2 = (A 0 0 - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) 0 0) +
        (A 1 1 - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) 1 1) := by
      rw [htdef, Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.one_apply_eq]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hclose 0 0) (hclose 1 1))
  have hz1 : ‖ζ - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ := by
    have hsq : (ζ - 1) ^ 2 = ζ * (t - 2) := by linear_combination hζ
    have : ‖ζ - 1‖ ^ 2 ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
      rw [← norm_pow, hsq, norm_mul, hζn, one_mul]; exact ht2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hlt1 := ellAdicAlgClosure_norm_prime_lt_one l
  have hlpos := ellAdicAlgClosure_norm_prime_pos l
  have hp : l.Prime := Fact.out
  have hη : ‖ζ ^ 2 - 1‖ ^ (l - 1) < ‖(l : EllAdicAlgClosure l)‖ := by
    have hfac : ζ ^ 2 - 1 = (ζ - 1) * (ζ + 1) := by ring
    rcases hp.eq_two_or_odd' with hl | hodd
    · have hc : ((l : ℕ) : EllAdicAlgClosure l) = ((2 : ℕ) : EllAdicAlgClosure l) := congrArg (Nat.cast : ℕ → EllAdicAlgClosure l) hl
      have hplus : ‖ζ + 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ := by
        have : ζ + 1 = (ζ - 1) + (2 : EllAdicAlgClosure l) := by ring
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz1 ?_)
        rw [hc]; norm_num
      have hb : ‖ζ ^ 2 - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
        rw [hfac, norm_mul, pow_two]
        exact mul_le_mul hz1 hplus (norm_nonneg _) (norm_nonneg _)
      rw [show l - 1 = 1 by omega, pow_one]
      exact lt_of_le_of_lt hb (by nlinarith)
    · have hl3 : 3 ≤ l := by
        rcases hodd with ⟨k, hk⟩
        have := hp.two_le; omega
      have hplus : ‖ζ + 1‖ ≤ 1 := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hζn.le (by simp))
      have hb : ‖ζ ^ 2 - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ := by
        rw [hfac, norm_mul]
        calc ‖ζ - 1‖ * ‖ζ + 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ * 1 :=
              mul_le_mul hz1 hplus (norm_nonneg _) hlpos.le
          _ = _ := mul_one _
      calc ‖ζ ^ 2 - 1‖ ^ (l - 1) ≤ ‖(l : EllAdicAlgClosure l)‖ ^ (l - 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hb _
        _ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := pow_le_pow_of_le_one hlpos.le hlt1.le (by omega)
        _ < ‖(l : EllAdicAlgClosure l)‖ := by nlinarith
  have hη1 : ζ ^ 2 = 1 :=
    rootOfUnity_eq_one_of_norm_sub_one_lt₂ (ζ ^ 2) N hN (by rw [← pow_mul, mul_comm, pow_mul, hzN, one_pow]) hη
  have hinv : ζ⁻¹ = ζ := by
    have hm : ζ * ζ = 1 := by rw [← pow_two]; exact hη1
    exact (eq_inv_of_mul_eq_one_left hm).symm
  rw [← htdef, ht, hinv]
  linear_combination 4 * hη1

end FunctionFieldLFunctionRoots
end G
end PadicSections
