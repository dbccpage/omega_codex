import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceNormPow

lemma geo (q m : ℕ) (hq : 1 ≤ q) : (q - 1) * ∑ i ∈ Finset.range m, q ^ i = q ^ m - 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have hA : 1 ≤ (r + 1) ^ m := Nat.one_le_pow _ _ (by omega)
    generalize (r + 1) ^ m = A at *
    rw [mul_add, mul_one, mul_comm r A]
    omega

variable {F : Type} [Field F] [Fintype F]

lemma frobeniusOrbitNorm_pow_card_sub_one (m : ℕ) (z : AlgebraicClosure F) :
    FrobeniusOrbitNorm F m (z ^ (Fintype.card F - 1)) = z ^ (Fintype.card F ^ m - 1) := by
  unfold FrobeniusOrbitNorm
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, geo _ _ Fintype.card_pos]

variable {p : ℕ} [Fact p.Prime] [CharP F p]

lemma charP_algebraicClosure_finiteField : CharP (AlgebraicClosure F) p :=
  charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p

lemma sum_pow_q (hq : Fintype.card F = p ^ 2) (s : Finset ℕ) (f : ℕ → AlgebraicClosure F) :
    (∑ i ∈ s, f i) ^ Fintype.card F = ∑ i ∈ s, f i ^ Fintype.card F := by
  have := charP_algebraicClosure_finiteField (F := F) (p := p)
  rw [hq]
  exact sum_pow_char_pow p 2 s f

lemma tr_pow (hq : Fintype.card F = p ^ 2) (m : ℕ) (w : AlgebraicClosure F)
    (hw : w ^ (Fintype.card F ^ m) = w) : FrobeniusOrbitTrace F m w ^ Fintype.card F = FrobeniusOrbitTrace F m w := by
  unfold FrobeniusOrbitTrace
  rw [sum_pow_q hq]
  simp_rw [← pow_mul, ← pow_succ]
  have h1 := Finset.sum_range_succ' (fun i => w ^ (Fintype.card F ^ i)) m
  have h2 := Finset.sum_range_succ (fun i => w ^ (Fintype.card F ^ i)) m
  simp only [pow_zero, pow_one, hw] at h1 h2
  rw [h1] at h2
  exact add_right_cancel h2

lemma frobeniusOrbitNorm_pow_card_eq_self (m : ℕ) (x : AlgebraicClosure F)
    (hx : x ^ (Fintype.card F ^ m) = x) : FrobeniusOrbitNorm F m x ^ Fintype.card F = FrobeniusOrbitNorm F m x := by
  unfold FrobeniusOrbitNorm
  rw [← Finset.prod_pow]
  simp_rw [← pow_mul, ← pow_succ]
  have h1 := Finset.prod_range_succ' (fun i => x ^ (Fintype.card F ^ i)) m
  have h2 := Finset.prod_range_succ (fun i => x ^ (Fintype.card F ^ i)) m
  simp only [pow_zero, pow_one, hx] at h1 h2
  rw [h1] at h2
  by_cases h0 : x = 0
  · subst h0
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have : (0 : AlgebraicClosure F) ^ (Fintype.card F ^ m) = 0 := zero_pow (by positivity)
      simp [Finset.prod_eq_zero (Finset.mem_range.mpr hm), zero_pow, Fintype.card_ne_zero]
  · exact mul_right_cancel₀ h0 h2

end FrobeniusTraceNormPow
end G
end PadicSections
