import Gln.AutomorphicForms.GeneralLinear.SpinorDefinitions.Defs

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CliffordSpinMatrices
open GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def sg (i : Fin n) (T : Finset (Fin n)) : R := (-1) ^ (T.filter (i < ·)).card

theorem sg_empty_eq_one (i : Fin n) : sg R i ∅ = 1 := by simp [sg]

theorem spinSign_mul_self (i : Fin n) (T : Finset (Fin n)) : sg R i T * sg R i T = 1 := by
  rw [sg, ← mul_pow]; simp

theorem spinSign_erase (i : Fin n) (T : Finset (Fin n)) : sg R i (T.erase i) = sg R i T := by
  unfold sg
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨(ne_of_lt h').symm, h⟩, h'⟩

theorem spinSign_insert {i j : Fin n} {T : Finset (Fin n)} (hj : j ∉ T) :
    sg R i (insert j T) = (if i < j then -1 else 1) * sg R i T := by
  unfold sg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]; ring
  · ring

theorem spinSign_anticomm {i j : Fin n} {T : Finset (Fin n)} (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) :
    sg R i T * sg R j (insert i T) + sg R j T * sg R i (insert j T) = 0 := by
  rw [spinSign_insert hi, spinSign_insert hj]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg (lt_asymm h), if_pos h]; ring
  · exact absurd h hij
  · rw [if_pos h, if_neg (lt_asymm h)]; ring

theorem sg_mul_sg_add_sg_insert_mul_sg_insert {i j : Fin n} {T : Finset (Fin n)} (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) :
    sg R i T * sg R j T + sg R j (insert i T) * sg R i (insert j T) = 0 := by
  rw [spinSign_insert hi, spinSign_insert hj]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg (lt_asymm h), if_pos h]; ring
  · exact absurd h hij
  · rw [if_pos h, if_neg (lt_asymm h)]; ring

theorem fM_ix_ix_eq_ite_sg (i : Fin n) (S T : Finset (Fin n)) :
    fM R i (ix n S) (ix n T) = if i ∉ S ∧ T = insert i S then sg R i S else 0 := by
  simp only [fM, Matrix.of_apply, Equiv.symm_apply_apply, sg]

theorem eM_apply (i : Fin n) (A B : Fin (2 ^ n)) : eM R i A B = fM R i B A := rfl

theorem fM_mul_apply (i : Fin n) (N : SpinorMatrix R n) (S : Finset (Fin n)) (B : Fin (2 ^ n)) :
    (fM R i * N) (ix n S) B = if i ∉ S then sg R i S * N (ix n (insert i S)) B else 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (ix n)]
  simp only [fM_ix_ix_eq_ite_sg, ite_and, ite_mul, zero_mul]
  split_ifs with h
  · simp
  · simp

theorem mem_iff_erase {i : Fin n} {S T : Finset (Fin n)} :
    (i ∉ T ∧ S = insert i T) ↔ (i ∈ S ∧ T = S.erase i) := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨Finset.mem_insert_self i T, (Finset.erase_insert h).symm⟩
  · rintro ⟨h, rfl⟩; exact ⟨Finset.notMem_erase i S, (Finset.insert_erase h).symm⟩

theorem eM_mul (i : Fin n) (N : SpinorMatrix R n) (S : Finset (Fin n)) (B : Fin (2 ^ n)) :
    (eM R i * N) (ix n S) B = if i ∈ S then sg R i S * N (ix n (S.erase i)) B else 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (ix n)]
  simp only [eM_apply, fM_ix_ix_eq_ite_sg, mem_iff_erase, ite_and, ite_mul, zero_mul]
  split_ifs with h
  · simp [spinSign_erase]
  · simp

theorem insert_cancel {i : Fin n} {S T : Finset (Fin n)} (hS : i ∉ S) (hT : i ∉ T)
    (h : insert i S = insert i T) : S = T := by
  rw [← Finset.erase_insert hS, h, Finset.erase_insert hT]

theorem ff (i j : Fin n) : fM R i * fM R j + fM R j * fM R i = 0 := by
  ext A B
  obtain ⟨S, rfl⟩ := (ix n).surjective A
  obtain ⟨T, rfl⟩ := (ix n).surjective B
  rw [Matrix.add_apply, fM_mul_apply, fM_mul_apply, fM_ix_ix_eq_ite_sg, fM_ix_ix_eq_ite_sg, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ S
  · simp [hi]
  by_cases hj : j ∈ S
  · simp [hj]
  have h1 : j ∉ insert i S := by simp [hj, Ne.symm hij]
  have h2 : i ∉ insert j S := by simp [hi, hij]
  rw [if_pos hi, if_pos hj, Finset.insert_comm j i S]
  by_cases hT : T = insert i (insert j S)
  · rw [if_pos ⟨h1, hT⟩, if_pos ⟨h2, hT⟩]; exact spinSign_anticomm hij hi hj
  · rw [if_neg (fun h => hT h.2), if_neg (fun h => hT h.2)]; simp

theorem fM_mul_self_eq_zero (i : Fin n) : fM R i * fM R i = 0 := by
  ext A B
  obtain ⟨S, rfl⟩ := (ix n).surjective A
  obtain ⟨T, rfl⟩ := (ix n).surjective B
  rw [fM_mul_apply, fM_ix_ix_eq_ite_sg, Matrix.zero_apply]
  simp

theorem ee (i j : Fin n) : eM R i * eM R j + eM R j * eM R i = 0 := by
  have h := ff (R := R) i j
  unfold eM
  rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h, transpose_zero]

theorem eM_mul_self (i : Fin n) : eM R i * eM R i = 0 := by
  unfold eM
  rw [← transpose_mul, fM_mul_self_eq_zero, transpose_zero]

theorem ef (i j : Fin n) : eM R i * fM R j + fM R j * eM R i = if i = j then 1 else 0 := by
  ext A B
  obtain ⟨S, rfl⟩ := (ix n).surjective A
  obtain ⟨T, rfl⟩ := (ix n).surjective B
  rw [Matrix.add_apply, eM_mul, fM_mul_apply, fM_ix_ix_eq_ite_sg, eM_apply, fM_ix_ix_eq_ite_sg]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Matrix.one_apply]
    simp only [(ix n).apply_eq_iff_eq]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_neg (not_not.mpr hi), add_zero, Finset.insert_erase hi]
      by_cases hT : S = T
      · subst hT
        rw [if_pos ⟨Finset.notMem_erase i S, rfl⟩, if_pos rfl, spinSign_erase, spinSign_mul_self]
      · rw [if_neg (fun h => hT h.2.symm), if_neg hT, mul_zero]
    · rw [if_neg hi, if_pos hi, zero_add]
      by_cases hT : S = T
      · subst hT
        rw [if_pos ⟨hi, rfl⟩, if_pos rfl, spinSign_mul_self]
      · rw [if_neg (fun h => hT (insert_cancel hi h.1 h.2)), if_neg hT, mul_zero]
  · rw [if_neg hij, Matrix.zero_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have : ¬ j ∉ S.erase i := by simp [hj, Ne.symm hij]
        rw [if_pos hi, if_neg (fun h => this h.1), if_neg (not_not.mpr hj)]; simp
      · rw [if_pos hi, if_pos hj]
        set U := S.erase i with hU
        have hiU : i ∉ U := Finset.notMem_erase i S
        have hjU : j ∉ U := by simp [hU, hj]
        have hSU : S = insert i U := (Finset.insert_erase hi).symm
        by_cases hT : T = insert j U
        · have hiT : i ∉ T := by simp [hT, hij, hiU]
          have hins : insert j S = insert i T := by rw [hSU, hT, Finset.insert_comm]
          rw [if_pos ⟨hjU, hT⟩, if_pos ⟨hiT, hins⟩, hT]
          rw [show sg R i S = sg R i U by rw [hU, spinSign_erase], hSU]
          have := sg_mul_sg_add_sg_insert_mul_sg_insert (R := R) hij hiU hjU
          linear_combination this
        · have hne : ¬ (i ∉ T ∧ insert j S = insert i T) := by
            rintro ⟨hiT, h⟩
            apply hT
            rw [← Finset.erase_insert hiT, ← h, Finset.erase_insert_of_ne (Ne.symm hij)]
          rw [if_neg (fun h => hT h.2), if_neg hne]; simp
    · rw [if_neg hi, zero_add]
      by_cases hj : j ∈ S
      · rw [if_neg (not_not.mpr hj)]
      · have hne : ¬ (i ∉ T ∧ insert j S = insert i T) := by
          rintro ⟨_, h⟩
          have : i ∈ insert j S := by rw [h]; exact Finset.mem_insert_self i T
          rcases Finset.mem_insert.mp this with h' | h'
          · exact hij h'
          · exact hi h'
        rw [if_pos hj, if_neg hne, mul_zero]

theorem pM_ix_ix_eq_ite_neg_one_pow_card (S T : Finset (Fin n)) :
    pM R n (ix n S) (ix n T) = if S = T then (-1) ^ S.card else 0 := by
  rw [pM, diagonal_apply]
  simp only [(ix n).apply_eq_iff_eq, Equiv.symm_apply_apply]

theorem pM_mul_self : pM R n * pM R n = 1 := by
  unfold pM
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext A
  rw [← mul_pow]; simp

theorem pM_mul_eM_eq_neg (i : Fin n) : pM R n * eM R i = -(eM R i * pM R n) := by
  ext A B
  obtain ⟨S, rfl⟩ := (ix n).surjective A
  obtain ⟨T, rfl⟩ := (ix n).surjective B
  rw [Matrix.neg_apply, pM, diagonal_mul, mul_diagonal, eM_apply, fM_ix_ix_eq_ite_sg]
  simp only [Equiv.symm_apply_apply]
  by_cases h : i ∉ T ∧ S = insert i T
  · rw [if_pos h]
    obtain ⟨h1, rfl⟩ := h
    rw [Finset.card_insert_of_notMem h1, pow_succ]; ring
  · rw [if_neg h]; simp

theorem pM_mul_fM_eq_neg (i : Fin n) : pM R n * fM R i = -(fM R i * pM R n) := by
  ext A B
  obtain ⟨S, rfl⟩ := (ix n).surjective A
  obtain ⟨T, rfl⟩ := (ix n).surjective B
  rw [Matrix.neg_apply, pM, diagonal_mul, mul_diagonal, fM_ix_ix_eq_ite_sg]
  simp only [Equiv.symm_apply_apply]
  by_cases h : i ∉ S ∧ T = insert i S
  · rw [if_pos h]
    obtain ⟨h1, rfl⟩ := h
    rw [Finset.card_insert_of_notMem h1, pow_succ]; ring
  · rw [if_neg h]; simp

theorem fM_oo_ix_eq_ite_singleton (j : Fin n) (T : Finset (Fin n)) : fM R j (oo n) (ix n T) = if T = {j} then 1 else 0 := by
  rw [fM_ix_ix_eq_ite_sg]; simp [sg_empty_eq_one]

theorem fM_ix_oo_eq_zero (j : Fin n) (S : Finset (Fin n)) : fM R j (ix n S) (oo n) = 0 := by
  rw [fM_ix_ix_eq_ite_sg, if_neg]
  rintro ⟨_, h⟩
  exact Finset.insert_ne_empty j S h.symm

theorem eM_row_empty (i : Fin n) : eM R i (oo n) = 0 := by
  funext B
  obtain ⟨T, rfl⟩ := (ix n).surjective B
  show fM R i (ix n T) (ix n ∅) = 0
  exact fM_ix_oo_eq_zero i T

theorem pM_oo_row_eq_single : pM R n (oo n) = Pi.single (oo n) 1 := by
  funext B
  rw [pM, diagonal_apply, Pi.single_apply]
  by_cases h : oo n = B
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem one_row (A : Fin (2 ^ n)) : (1 : SpinorMatrix R n) A = Pi.single A 1 := by
  funext B
  rw [Matrix.one_apply, Pi.single_apply]
  by_cases h : A = B
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem prod_map_fM_row_eq_single (l : List (Fin n)) (S : Finset (Fin n)) (hl : l.Pairwise (· ≤ ·)) (hn : l.Nodup)
    (hS : ∀ s ∈ S, ∀ x ∈ l, s < x) :
    (l.map (fM R)).prod (ix n S) = Pi.single (ix n (S ∪ l.toFinset)) 1 := by
  induction l generalizing S with
  | nil => simp [one_row]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.nodup_cons] at hn
    have haS : a ∉ S := fun h => lt_irrefl a (hS a h a List.mem_cons_self)
    have hsg : sg R a S = 1 := by
      unfold sg
      rw [Finset.filter_eq_empty_iff.mpr (fun x hx => lt_asymm (hS x hx a List.mem_cons_self))]
      simp
    have hS' : ∀ s ∈ insert a S, ∀ x ∈ l, s < x := by
      intro s hs x hx
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact lt_of_le_of_ne (hl.1 x hx) (fun h => hn.1 (by subst h; exact hx))
      · exact hS s hs x (List.mem_cons_of_mem _ hx)
    funext B
    rw [List.map_cons, List.prod_cons, fM_mul_apply, if_pos haS, hsg, one_mul, ih (insert a S) hl.2 hn.2 hS',
      List.toFinset_cons, Finset.insert_union, Finset.union_insert]

theorem orderedProduct_fM_row_empty (I : Finset (Fin n)) : pr (fM R) I (oo n) = Pi.single (ix n I) 1 := by
  unfold pr
  rw [prod_map_fM_row_eq_single _ ∅ (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _) (by simp), Finset.empty_union,
    Finset.sort_toFinset]

theorem lc_apply (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (A B : Fin (2 ^ n)) :
    lc γ x A B = ∑ i, x i * γ i A B := by
  unfold lc
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]

theorem co (x y : Fin n → R) (t : R) (A : SpinorMatrix R n) (hA : A = lc (eM R) x + lc (fM R) y + t • pM R n) :
    A (oo n) (oo n) = t ∧ ∀ i, A (oo n) (ix n {i}) = y i ∧ A (ix n {i}) (oo n) = x i := by
  subst hA
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, lc_apply, eM_apply, fM_ix_oo_eq_zero, pM_ix_ix_eq_ite_neg_one_pow_card, smul_eq_mul]
    simp
  · simp only [Matrix.add_apply, Matrix.smul_apply, lc_apply, eM_apply, fM_ix_oo_eq_zero, fM_oo_ix_eq_ite_singleton, pM_ix_ix_eq_ite_neg_one_pow_card,
      smul_eq_mul]
    simp [Finset.singleton_inj]
  · simp only [Matrix.add_apply, Matrix.smul_apply, lc_apply, eM_apply, fM_ix_oo_eq_zero, fM_oo_ix_eq_ite_singleton, pM_ix_ix_eq_ite_neg_one_pow_card,
      smul_eq_mul]
    simp [Finset.singleton_inj]
