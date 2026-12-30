import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.MagnusSeries
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section

section ring
variable {K : Type} [CommRing K] {R n : ℕ}

theorem truncMul_apply (x y : W0 R n → K) (w : W0 R n) : truncMul x y w =
    ∑ i ∈ Finset.range (w.1.length + 1),
      x ⟨w.1.take i, (List.length_take_le' i w.1).trans w.2⟩ *
        y ⟨w.1.drop i, by have := w.2; simp; omega⟩ := by
  have key : ∀ u v : W0 R n, (if u.1 ++ v.1 = w.1 then x u * y v else 0) =
      ∑ i ∈ Finset.range (w.1.length + 1),
        if u.1 = w.1.take i ∧ v.1 = w.1.drop i then x u * y v else 0 := by
    intro u v
    split_ifs with h
    · rw [Finset.sum_eq_single u.1.length]
      · rw [if_pos]
        rw [← h]; simp
      · intro i _ hi
        rw [if_neg]
        rintro ⟨h1, -⟩
        apply hi
        have h2 := congrArg List.length h1
        have h3 := congrArg List.length h
        by_contra hne
        rename_i hm
        simp only [Finset.mem_range] at hm
        simp only [List.length_take, List.length_append] at h2 h3
        omega
      · intro hm
        exfalso; apply hm
        have h3 := congrArg List.length h
        simp only [List.length_append] at h3
        simp only [Finset.mem_range]; omega
    · symm
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply h
      rw [h1, h2, List.take_append_drop]
  simp only [truncMul, key]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (⟨w.1.take i, (List.length_take_le' i w.1).trans w.2⟩ : W0 R n)]
  · rw [Finset.sum_eq_single (⟨w.1.drop i, by have := w.2; simp; omega⟩ : W0 R n)]
    · simp
    · intro v _ hv
      rw [if_neg]
      rintro ⟨-, h2⟩
      exact hv (Subtype.ext h2)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hu (Subtype.ext h1)
  · intro h; exact absurd (Finset.mem_univ _) h

def wordExtendByZero₂ (x : W0 R n → K) : List (Fin R) → K := fun w => if h : w.length ≤ n then x ⟨w, h⟩ else 0

theorem wordExtendByZero_val (x : W0 R n → K) (w : W0 R n) : wordExtendByZero₂ x w.1 = x w := by
  simp [wordExtendByZero₂, w.2]

theorem wordExtendByZero_of_length_le (x : W0 R n → K) (w : List (Fin R)) (h : w.length ≤ n) : wordExtendByZero₂ x w = x ⟨w, h⟩ := by
  simp [wordExtendByZero₂, h]

theorem truncMul_eq_wordSeriesMul (x y : W0 R n → K) (w : W0 R n) :
    truncMul x y w = wordSeriesMul (wordExtendByZero₂ x) (wordExtendByZero₂ y) w.1 := by
  rw [truncMul_apply]
  simp only [wordSeriesMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordExtendByZero_of_length_le, wordExtendByZero_of_length_le]

theorem wordExtendByZero_truncMul (x y : W0 R n → K) :
    wordExtendByZero₂ (truncMul x y) = wordSeriesTrunc n (wordSeriesMul (wordExtendByZero₂ x) (wordExtendByZero₂ y)) := by
  funext w
  by_cases h : w.length ≤ n
  · rw [wordExtendByZero_of_length_le _ _ h, truncMul_eq_wordSeriesMul, wordSeriesTrunc_of_le _ h]
  · simp [wordExtendByZero₂, wordSeriesTrunc, h]

theorem truncMul_assoc (x y z : W0 R n → K) : truncMul (truncMul x y) z = truncMul x (truncMul y z) := by
  funext w
  rw [truncMul_eq_wordSeriesMul, truncMul_eq_wordSeriesMul, wordExtendByZero_truncMul, wordExtendByZero_truncMul,
    ← wordSeriesTrunc_of_le (N := n) (wordSeriesMul (wordSeriesTrunc n _) _) w.2, wordSeriesTrunc_mul_left, wordSeriesMul_assoc,
    ← wordSeriesTrunc_mul_right, wordSeriesTrunc_of_le _ w.2]

theorem truncOne_truncMul (x : W0 R n → K) : truncMul truncOne x = x := by
  funext w
  rw [truncMul_apply, Finset.sum_eq_single 0]
  · simp [truncOne]
  · intro i hi h0
    rw [Finset.mem_range] at hi
    have : w.1.take i ≠ [] := by
      intro he
      have := congrArg List.length he
      simp only [List.length_take, List.length_nil] at this
      omega
    simp [truncOne, this]
  · intro h; simp at h

theorem truncMul_truncOne (x : W0 R n → K) : truncMul x truncOne = x := by
  funext w
  rw [truncMul_apply, Finset.sum_eq_single w.1.length]
  · simp [truncOne]
  · intro i hi h0
    rw [Finset.mem_range] at hi
    have : w.1.drop i ≠ [] := by
      intro he
      have := congrArg List.length he
      simp only [List.length_drop, List.length_nil] at this
      omega
    simp [truncOne, this]
  · intro h; simp at h

theorem truncMul_add (x y z : W0 R n → K) : truncMul x (y + z) = truncMul x y + truncMul x z := by
  funext w
  simp only [truncMul_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem add_truncMul (x y z : W0 R n → K) : truncMul (x + y) z = truncMul x z + truncMul y z := by
  funext w
  simp only [truncMul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem truncMul_smul (a : K) (x y : W0 R n → K) : truncMul x (a • y) = a • truncMul x y := by
  funext w
  simp only [truncMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem smul_truncMul (a : K) (x y : W0 R n → K) : truncMul (a • x) y = a • truncMul x y := by
  funext w
  simp only [truncMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem truncMul_zero (x : W0 R n → K) : truncMul x 0 = 0 := by
  funext w
  simp [truncMul_apply]
theorem zero_truncMul (x : W0 R n → K) : truncMul 0 x = 0 := by
  funext w
  simp [truncMul_apply]
theorem truncMul_neg (x y : W0 R n → K) : truncMul x (-y) = -truncMul x y := by
  funext w
  simp [truncMul_apply]
theorem neg_truncMul (x y : W0 R n → K) : truncMul (-x) y = -truncMul x y := by
  funext w
  simp [truncMul_apply]
theorem truncMul_sub (x y z : W0 R n → K) : truncMul x (y - z) = truncMul x y - truncMul x z := by
  rw [sub_eq_add_neg, truncMul_add, truncMul_neg, ← sub_eq_add_neg]
theorem sub_truncMul (x y z : W0 R n → K) : truncMul (x - y) z = truncMul x z - truncMul y z := by
  rw [sub_eq_add_neg, add_truncMul, neg_truncMul, ← sub_eq_add_neg]
theorem truncMul_emptyWord (x y : W0 R n → K) : truncMul x y emptyWord = x emptyWord * y emptyWord := by
  simp [truncMul_apply]
theorem truncMul_apply_one_letter (x y : W0 R n → K) (i : Fin R) (h : [i].length ≤ n) :
    truncMul x y ⟨[i], h⟩ = x emptyWord * y ⟨[i], h⟩ + x ⟨[i], h⟩ * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]
theorem truncMul_apply_two_letters (x y : W0 R n → K) (i j : Fin R) (h : [i, j].length ≤ n) :
    truncMul x y ⟨[i, j], h⟩ = x emptyWord * y ⟨[i, j], h⟩ +
      x ⟨[i], by simp at h ⊢; omega⟩ * y ⟨[j], by simp at h ⊢; omega⟩ + x ⟨[i, j], h⟩ * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]
theorem truncMul_apply_three_letters (x y : W0 R n → K) (i j k : Fin R) (h : [i, j, k].length ≤ n) :
    truncMul x y ⟨[i, j, k], h⟩ = x emptyWord * y ⟨[i, j, k], h⟩ +
      x ⟨[i], by simp at h ⊢; omega⟩ * y ⟨[j, k], by simp at h ⊢; omega⟩ +
      x ⟨[i, j], by simp at h ⊢; omega⟩ * y ⟨[k], by simp at h ⊢; omega⟩ +
      x ⟨[i, j, k], h⟩ * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]

end ring
end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
