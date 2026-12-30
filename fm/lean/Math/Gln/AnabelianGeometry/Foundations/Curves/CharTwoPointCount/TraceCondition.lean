import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.Trace
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.FiniteSubfield
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.ArtinSchreierIteration

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace KloostermanFixedCondY

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

lemma charP_algebraicClosure_two : CharP (AlgebraicClosure F) 2 :=
  charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2

lemma split (hq : Fintype.card F = 64) (m : ℕ) (w : AlgebraicClosure F) :
    ∑ j ∈ Finset.range (6 * m), w ^ (2 ^ j) =
      ∑ k ∈ Finset.range 6, (FrobeniusOrbitTrace F m w) ^ (2 ^ k) := by
  haveI := charP_algebraicClosure_two (F := F)
  induction m with
  | zero => simp [FrobeniusOrbitTrace]
  | succ m ih =>
    rw [show 6 * (m + 1) = 6 * m + 6 by ring, Finset.sum_range_add, ih]
    unfold FrobeniusOrbitTrace
    rw [Finset.sum_range_succ (fun i => w ^ (Fintype.card F ^ i)) m]
    rw [Finset.sum_congr rfl (fun k _ => add_pow_char_pow _ _ 2 k), Finset.sum_add_distrib]
    refine (add_right_inj _).mpr (Finset.sum_congr rfl fun k _ => ?_)
    rw [hq, ← pow_mul]
    refine congrArg (w ^ ·) ?_
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]

lemma tr_fix (hq : Fintype.card F = 64) (m : ℕ) (w : AlgebraicClosure F)
    (hw : w ^ (Fintype.card F ^ m) = w) : FrobeniusOrbitTrace F m w ^ Fintype.card F = FrobeniusOrbitTrace F m w := by
  haveI := charP_algebraicClosure_two (F := F)
  unfold FrobeniusOrbitTrace
  rw [hq, show (64 : ℕ) = 2 ^ 6 by norm_num, sum_pow_char_pow]
  rw [hq, show (64 : ℕ) = 2 ^ 6 by norm_num] at hw
  have e : ∀ i, (w ^ ((2 ^ 6) ^ i)) ^ 2 ^ 6 = w ^ ((2 ^ 6) ^ (i + 1)) := by
    intro i; rw [← pow_mul, ← pow_succ]
  simp_rw [e]
  have h1 := Finset.sum_range_succ' (fun i => w ^ ((2 ^ 6 : ℕ) ^ i)) m
  have h2 := Finset.sum_range_succ (fun i => w ^ ((2 ^ 6 : ℕ) ^ i)) m
  simp only [pow_zero, pow_one] at h1 h2
  rw [hw] at h2
  exact add_right_cancel (h1.symm.trans h2)

lemma ty (hq : Fintype.card F = 64) (m : ℕ) (w : AlgebraicClosure F)
    (hw : w ^ (Fintype.card F ^ m) = w) :
    ∑ k ∈ Finset.range 6, (FrobeniusOrbitTrace F m w) ^ (2 ^ k) =
      algebraMap F _ (AdditiveCharTraceCharTwo.tr (PreimageInBaseField (FrobeniusOrbitTrace F m w))) := by
  rw [AdditiveCharTraceCharTwo.tr, map_sum]
  simp_rw [map_pow, BaseFieldPreimage.map_down _ (tr_fix hq m w hw)]

lemma artinSchreier_root_pow_card_pow_eq (hq : Fintype.card F = 64) (m : ℕ) (y w : AlgebraicClosure F) (hy : y ^ 2 + y = w) :
    y ^ (Fintype.card F ^ m) = y + ∑ k ∈ Finset.range 6, (FrobeniusOrbitTrace F m w) ^ (2 ^ k) := by
  haveI := charP_algebraicClosure_two (F := F)
  have h2 : (2 : AlgebraicClosure F) = 0 := CharTwo.two_eq_zero
  have hy' : y ^ 2 = y + w := by linear_combination hy - y * h2
  rw [← split hq, hq, show (64 : ℕ) ^ m = 2 ^ (6 * m) by rw [pow_mul]; norm_num]
  exact pow_prime_pow_eq_add_sum_of_artinSchreier 2 y w hy' (6 * m)

theorem pow_add_eq_self_iff_trace_add_eq_zero (hq : Fintype.card F = 64) (m : ℕ) (y w : AlgebraicClosure F) (hy : y ^ 2 + y = w)
    (hw : w ^ (Fintype.card F ^ m) = w) (c : AlgebraicClosure F) :
    y ^ (Fintype.card F ^ m) + c = y ↔
      algebraMap F _ (AdditiveCharTraceCharTwo.tr (PreimageInBaseField (FrobeniusOrbitTrace F m w))) + c = 0 := by
  rw [artinSchreier_root_pow_card_pow_eq hq m y w hy, ty hq m w hw]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

end KloostermanFixedCondY
end G
end PadicSections
