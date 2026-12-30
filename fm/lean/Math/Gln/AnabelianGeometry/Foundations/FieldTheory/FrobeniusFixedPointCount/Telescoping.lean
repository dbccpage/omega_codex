import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.TraceNorm
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.FiniteSubfield

noncomputable section

namespace PadicSections
namespace G
namespace ArtinSchreierTelescoping

variable {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

lemma pow_p_pow (y w : AlgebraicClosure F) (hy : y ^ p - y = w) (k : ℕ) :
    y ^ (p ^ k) = y + ∑ j ∈ Finset.range k, w ^ (p ^ j) := by
  have := FrobeniusTraceNormPow.charP_algebraicClosure_finiteField (F := F) (p := p)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, sum_pow_char, Finset.sum_range_succ']
    simp_rw [← pow_mul, ← pow_succ]
    rw [pow_zero, pow_one, ← hy]
    ring

lemma pow_card_pow_sub_eq_orbitTrace_add_pow (hq : Fintype.card F = p ^ 2) (m : ℕ) (y w : AlgebraicClosure F)
    (hy : y ^ p - y = w) :
    y ^ (Fintype.card F ^ m) - y = FrobeniusOrbitTrace F m w + FrobeniusOrbitTrace F m w ^ p := by
  have := FrobeniusTraceNormPow.charP_algebraicClosure_finiteField (F := F) (p := p)
  have e : Fintype.card F ^ m = p ^ (2 * m) := by rw [hq, pow_mul]
  rw [e, pow_p_pow y w hy, add_sub_cancel_left]
  unfold FrobeniusOrbitTrace
  rw [sum_pow_char, hq]
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp_rw [← pow_mul]
    ring

lemma exists_zmod (v : AlgebraicClosure F) (hv : v ^ p = v) :
    ∃ a : ZMod p, (((a.val : ℕ)) : AlgebraicClosure F) = v := by
  have := FrobeniusTraceNormPow.charP_algebraicClosure_finiteField (F := F) (p := p)
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨a, ha⟩ := BaseFieldPreimage.exists_of_pow_card (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))
    v (by rw [hc]; exact hv)
  exact ⟨a, by rw [ZMod.natCast_val]; exact ha⟩

end ArtinSchreierTelescoping
end G
end PadicSections
