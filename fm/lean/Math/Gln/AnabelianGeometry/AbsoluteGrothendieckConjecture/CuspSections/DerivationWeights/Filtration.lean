import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable {K : Type} [Field K] {R : ℕ}

abbrev wordOneLetter (i : Fin R) : W0 R 3 := ⟨[i], by simp⟩
abbrev wordTwoLetters (i j : Fin R) : W0 R 3 := ⟨[i, j], by simp⟩
abbrev wordThreeLetters (i j k : Fin R) : W0 R 3 := ⟨[i, j, k], by simp⟩

def lengthFiltration (K : Type) [Field K] (R k : ℕ) : Submodule K (W0 R 3 → K) where
  carrier := {x | ∀ w : W0 R 3, w.1.length < k → x w = 0}
  add_mem' := by intro a b ha hb w hw; simp [ha w hw, hb w hw]
  zero_mem' := by intro w _; rfl
  smul_mem' := by intro c x hx w hw; simp [hx w hw]

theorem mem_lengthFiltration_iff {k : ℕ} {x : W0 R 3 → K} :
    x ∈ lengthFiltration K R k ↔ ∀ w : W0 R 3, w.1.length < k → x w = 0 := Iff.rfl

theorem word_length_le_three_cases (w : W0 R 3) : w = emptyWord ∨ (∃ i, w = wordOneLetter i) ∨ (∃ i j, w = wordTwoLetters i j) ∨
    ∃ i j k, w = wordThreeLetters i j k := by
  obtain ⟨l, hl⟩ := w
  match l, hl with
  | [], _ => left; rfl
  | [i], _ => right; left; exact ⟨i, rfl⟩
  | [i, j], _ => right; right; left; exact ⟨i, j, rfl⟩
  | [i, j, k], _ => right; right; right; exact ⟨i, j, k, rfl⟩
  | _ :: _ :: _ :: _ :: _, h => simp at h; omega

theorem mem_J1 {x : W0 R 3 → K} : x ∈ lengthFiltration K R 1 ↔ x emptyWord = 0 := by
  constructor
  · intro h; exact h _ (by simp)
  · intro h w hw
    rcases word_length_le_three_cases w with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
    · exact h
    all_goals simp at hw

theorem mem_J2 {x : W0 R 3 → K} :
    x ∈ lengthFiltration K R 2 ↔ x emptyWord = 0 ∧ ∀ i, x (wordOneLetter i) = 0 := by
  constructor
  · intro h; exact ⟨h _ (by simp), fun i => h _ (by simp)⟩
  · rintro ⟨h, h1⟩ w hw
    rcases word_length_le_three_cases w with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
    · exact h
    · exact h1 i
    all_goals simp at hw

theorem mem_J3 {x : W0 R 3 → K} :
    x ∈ lengthFiltration K R 3 ↔ x emptyWord = 0 ∧ (∀ i, x (wordOneLetter i) = 0) ∧ ∀ i j, x (wordTwoLetters i j) = 0 := by
  constructor
  · intro h; exact ⟨h _ (by simp), fun i => h _ (by simp), fun i j => h _ (by simp)⟩
  · rintro ⟨h, h1, h2⟩ w hw
    rcases word_length_le_three_cases w with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
    · exact h
    · exact h1 i
    · exact h2 i j
    · simp at hw

theorem eq_zero_of_mem_lengthFiltration_four {x : W0 R 3 → K} (h : x ∈ lengthFiltration K R 4) : x = 0 := by
  funext w
  exact h w (by have := w.2; omega)

theorem lengthFiltration_mono₃ {j k : ℕ} (h : j ≤ k) : lengthFiltration K R k ≤ lengthFiltration K R j :=
  fun _ hx w hw => hx w (by omega)

theorem lengthFiltration_mul {a b : ℕ} {x y : W0 R 3 → K} (hx : x ∈ lengthFiltration K R a) (hy : y ∈ lengthFiltration K R b) :
    truncMul x y ∈ lengthFiltration K R (a + b) := by
  intro w hw
  rw [truncMul_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : min i w.1.length < a
  · rw [hx _ (by simp only [List.length_take]; omega), zero_mul]
  · rw [hy _ (by simp only [List.length_drop]; omega), mul_zero]

def letterSeries (i : Fin R) : W0 R 3 → K := fun w => if w.1 = [i] then 1 else 0

theorem letterSeries_mem (i : Fin R) : (letterSeries i : W0 R 3 → K) ∈ lengthFiltration K R 1 := by
  rw [mem_J1]; simp [letterSeries]

def prefixShift (i : Fin R) (x : W0 R 3 → K) : W0 R 3 → K := fun w =>
  if h : w.1.length + 1 ≤ 3 then x ⟨i :: w.1, by simpa using h⟩ else 0

theorem prefixShift_nil (i : Fin R) (x : W0 R 3 → K) : prefixShift i x emptyWord = x (wordOneLetter i) := by
  simp [prefixShift]
theorem prefixShift_w1 (i j : Fin R) (x : W0 R 3 → K) : prefixShift i x (wordOneLetter j) = x (wordTwoLetters i j) := by
  simp [prefixShift]
theorem prefixShift_w2 (i j k : Fin R) (x : W0 R 3 → K) :
    prefixShift i x (wordTwoLetters j k) = x (wordThreeLetters i j k) := by
  simp [prefixShift]

theorem prefixShift_mem {k : ℕ} {x : W0 R 3 → K} (hx : x ∈ lengthFiltration K R (k + 1)) (i : Fin R) :
    prefixShift i x ∈ lengthFiltration K R k := by
  intro w hw
  simp only [prefixShift]
  split_ifs with h
  · exact hx _ (by simp only [List.length_cons]; omega)
  · rfl

theorem eq_sum_letterSeries_mul_prefixShift {x : W0 R 3 → K} (hx : x emptyWord = 0) :
    x = ∑ i, truncMul (letterSeries i) (prefixShift i x) := by
  funext w
  rw [Finset.sum_apply]
  rcases word_length_le_three_cases w with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
  · simp [truncMul_emptyWord, letterSeries, hx]
  · simp [truncMul_apply_one_letter, letterSeries, prefixShift]
  · simp [truncMul_apply_two_letters, letterSeries, prefixShift]
  · simp [truncMul_apply_three_letters, letterSeries, prefixShift]

structure IsAugmentedDerivation (T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)) : Prop where
  der : ∀ x y, T (truncMul x y) = truncMul (T x) y + truncMul x (T y)
  aug : ∀ i, T (letterSeries i) emptyWord = 0

variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

theorem seriesMatrixToLin_J (hT : IsAugmentedDerivation T) (k : ℕ) {x : W0 R 3 → K} (hx : x ∈ lengthFiltration K R k) :
    T x ∈ lengthFiltration K R k := by
  induction k generalizing x with
  | zero => intro w hw; omega
  | succ k ih =>
    have h0 : x emptyWord = 0 := hx _ (by simp)
    rw [eq_sum_letterSeries_mul_prefixShift h0, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hT.der]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm k 1]
      exact lengthFiltration_mul (mem_J1.2 (hT.aug i)) (prefixShift_mem hx i)
    · rw [add_comm k 1]
      exact lengthFiltration_mul (letterSeries_mem i) (ih (prefixShift_mem hx i))

theorem seriesMatrixToLin_one [CharZero K] (hT : IsAugmentedDerivation T) : T truncOne = 0 := by
  have h := hT.der truncOne truncOne
  rw [truncOne_truncMul, truncMul_truncOne, truncOne_truncMul] at h
  have h2 : T truncOne + T truncOne = T truncOne + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem sub_const_mem_lengthFiltration_one (x : W0 R 3 → K) : x - x emptyWord • truncOne ∈ lengthFiltration K R 1 := by
  rw [mem_J1]; simp [truncOne]

theorem seriesMatrixToLin_nil [CharZero K] (hT : IsAugmentedDerivation T) (x : W0 R 3 → K) : T x emptyWord = 0 := by
  have h := seriesMatrixToLin_J hT 1 (sub_const_mem_lengthFiltration_one x)
  rw [map_sub, map_smul, seriesMatrixToLin_one hT, smul_zero, sub_zero] at h
  exact mem_J1.1 h

theorem seriesMatrixToLin_J1 [CharZero K] (hT : IsAugmentedDerivation T) (x : W0 R 3 → K) : T x ∈ lengthFiltration K R 1 :=
  mem_J1.2 (seriesMatrixToLin_nil hT x)

def derivationLinearPart (T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)) : Matrix (Fin R) (Fin R) K :=
  Matrix.of fun i a => T (letterSeries a) (wordOneLetter i)

theorem seriesMatrixToLin_w1 [CharZero K] (hT : IsAugmentedDerivation T) {x : W0 R 3 → K} (hx : x ∈ lengthFiltration K R 1) (i : Fin R) :
    T x (wordOneLetter i) = ∑ a, derivationLinearPart T i a * x (wordOneLetter a) := by
  have h0 : x emptyWord = 0 := mem_J1.1 hx
  conv_lhs => rw [eq_sum_letterSeries_mul_prefixShift h0, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hT.der, Pi.add_apply, truncMul_apply_one_letter, truncMul_apply_one_letter, seriesMatrixToLin_nil hT, seriesMatrixToLin_nil hT, prefixShift_nil]
  simp [letterSeries, derivationLinearPart]

theorem seriesMatrixToLin_w2 [CharZero K] (hT : IsAugmentedDerivation T) {x : W0 R 3 → K} (hx : x ∈ lengthFiltration K R 2) (i j : Fin R) :
    T x (wordTwoLetters i j) = ∑ a, derivationLinearPart T i a * x (wordTwoLetters a j) + ∑ b, derivationLinearPart T j b * x (wordTwoLetters i b) := by
  have h0 : x emptyWord = 0 := (mem_J2.1 hx).1
  have h1 : ∀ a, x (wordOneLetter a) = 0 := (mem_J2.1 hx).2
  have e : ∀ a, T (truncMul (letterSeries a) (prefixShift a x)) (wordTwoLetters i j) =
      derivationLinearPart T i a * x (wordTwoLetters a j) +
        if a = i then ∑ b, derivationLinearPart T j b * x (wordTwoLetters i b) else 0 := by
    intro a
    rw [hT.der, Pi.add_apply, truncMul_apply_two_letters, truncMul_apply_two_letters, seriesMatrixToLin_nil hT, seriesMatrixToLin_nil hT, prefixShift_nil, h1 a]
    have e2 := seriesMatrixToLin_w1 hT (prefixShift_mem (k := 1) hx a) j
    simp only [prefixShift_w1] at e2
    change _ + _ * prefixShift a x (wordOneLetter j) + _ + (_ + _ * T (prefixShift a x) (wordOneLetter j) + _) = _
    rw [e2, prefixShift_w1]
    by_cases ha : a = i
    · subst ha; simp [letterSeries, derivationLinearPart]
    · have : i ≠ a := fun h => ha h.symm
      simp [letterSeries, derivationLinearPart, ha, this]
  conv_lhs => rw [eq_sum_letterSeries_mul_prefixShift h0, map_sum, Finset.sum_apply]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
