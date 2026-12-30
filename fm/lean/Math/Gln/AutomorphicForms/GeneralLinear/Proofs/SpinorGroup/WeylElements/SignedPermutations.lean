import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLongWeylElement
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

section gen
variable {M : Type} [Ring M] {ι : Type} [DecidableEq ι]

theorem conj_list_prod (a b c : ι → M) (h : ∀ j i, c j * a i = -((if i = j then -b i else a i) * c j))
    (h' : ∀ j i, i ≠ j → c j * b i = -(b i * c j)) (i : ι) (l : List ι) (hl : l.Nodup) :
    (l.map c).prod * a i = (-1 : M) ^ l.length * ((if i ∈ l then -b i else a i) * (l.map c).prod) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    have key : c j * (if i ∈ l then -b i else a i) = -((if i ∈ j :: l then -b i else a i) * c j) := by
      by_cases hi : i ∈ l
      · have hij : i ≠ j := fun e => hj (e ▸ hi)
        simp [hi, h' j i hij]
      · rw [if_neg hi, h j i]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, hi]
    have cm : ∀ (k : ℕ) (x : M), x * (-1 : M) ^ k = (-1 : M) ^ k * x := fun k x =>
      ((Commute.neg_one_left x).pow_left k).eq.symm
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_assoc, ih hl', ← mul_assoc, cm, mul_assoc, ← mul_assoc (c j), key, pow_succ]
    simp only [neg_mul, mul_neg, mul_one, mul_assoc]

theorem list_prod_mul_of_anticomm (c : ι → M) (p : M) (h : ∀ j, c j * p = -(p * c j)) (l : List ι) :
    (l.map c).prod * p = (-1 : M) ^ l.length * (p * (l.map c).prod) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have cm : ∀ (k : ℕ) (x : M), x * (-1 : M) ^ k = (-1 : M) ^ k * x := fun k x =>
      ((Commute.neg_one_left x).pow_left k).eq.symm
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_assoc, ih, ← mul_assoc, cm, mul_assoc, ← mul_assoc (c j), h, pow_succ]
    simp [mul_assoc]
end gen

theorem tr_list {ι : Type} (c : ι → SpinorMatrix R n) (h1 : ∀ j, (c j)ᵀ = c j) (h2 : ∀ j, c j * c j = 1) (l : List ι) :
    (l.map c).prod * ((l.map c).prod)ᵀ = 1 ∧ ((l.map c).prod)ᵀ * (l.map c).prod = 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, transpose_mul, h1]
    constructor
    · rw [mul_assoc, ← mul_assoc _ _ (c j), ih.1, one_mul, h2]
    · rw [mul_assoc, ← mul_assoc (c j), h2, one_mul, ih.2]

def IsSymmDiffSignedPermutation (X : SpinorMatrix R n) (I : Finset (Fin n)) : Prop := ∀ A B : Finset (Fin n), ∃ s : R, (s = 1 ∨ s = -1) ∧
  X (ix n A) (ix n B) = if B = A ∆ I then s else 0

theorem signedPermutation_one : IsSymmDiffSignedPermutation (1 : SpinorMatrix R n) ∅ := fun A B => ⟨1, .inl rfl, by
  have : A ∆ ∅ = A := by ext; simp [Finset.mem_symmDiff]
  rw [this]; simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]; exact if_congr eq_comm rfl rfl⟩

theorem signedPermutation_mul_symmDiff {X Y : SpinorMatrix R n} {I J} (hX : IsSymmDiffSignedPermutation X I) (hY : IsSymmDiffSignedPermutation Y J) : IsSymmDiffSignedPermutation (X * Y) (I ∆ J) := by
  intro A B
  obtain ⟨s, hs, h1⟩ := hX A (A ∆ I)
  obtain ⟨t, ht, h2⟩ := hY (A ∆ I) B
  refine ⟨s * t, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  · rw [Matrix.mul_apply, Finset.sum_eq_single (ix n (A ∆ I))]
    · rw [h1, h2, if_pos rfl, symmDiff_assoc]; split_ifs <;> simp
    · intro C _ hC
      obtain ⟨u, -, h3⟩ := hX A ((ix n).symm C)
      rw [Equiv.apply_symm_apply] at h3
      rw [h3, if_neg, zero_mul]
      intro e; exact hC (by rw [← e, Equiv.apply_symm_apply])
    · simp

theorem sd_single (A : Finset (Fin n)) (j : Fin n) : A ∆ {j} = if j ∈ A then A.erase j else insert j A := by
  ext x
  by_cases hj : j ∈ A <;> by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hj, hx]

theorem signedPermutation_eM_add_fM (j : Fin n) : IsSymmDiffSignedPermutation (eM R j + fM R j) {j} := by
  intro A B
  simp only [eM, fM, Matrix.add_apply, transpose_apply, of_apply, Equiv.symm_apply_apply, sd_single]
  by_cases hj : j ∈ A
  · refine ⟨(-1) ^ (B.filter (j < ·)).card, neg_one_pow_eq_or R _, ?_⟩
    have : (j ∉ B ∧ A = insert j B) ↔ B = A.erase j := by
      constructor
      · rintro ⟨h, rfl⟩; simp [Finset.erase_insert h]
      · rintro rfl; simp [Finset.insert_erase hj]
    simp [hj, this]
  · refine ⟨(-1) ^ (A.filter (j < ·)).card, neg_one_pow_eq_or R _, ?_⟩
    have : ¬ (j ∉ B ∧ A = insert j B) := by
      rintro ⟨-, rfl⟩; simp at hj
    simp [hj, this]

theorem signedPermutation_list_prod (l : List (Fin n)) (hl : l.Nodup) : IsSymmDiffSignedPermutation ((l.map (eM R + fM R)).prod) l.toFinset := by
  induction l with
  | nil => simpa using signedPermutation_one
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    have := signedPermutation_mul_symmDiff (signedPermutation_eM_add_fM (R := R) j) (ih hl')
    rw [Disjoint.symmDiff_eq_sup (by simpa using hj)] at this
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.insert_eq, Pi.add_apply]
    exact this

end GeneralLinearForms.Proofs₂.SpinorLongWeylElement
