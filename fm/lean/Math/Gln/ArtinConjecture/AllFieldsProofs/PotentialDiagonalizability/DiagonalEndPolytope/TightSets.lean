import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalChainTightSets
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Matrix Classical

section comb
variable {n : ℕ}

theorem card_le (a k : ℕ) (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) (hk : I.card = k) :
    (Finset.univ.filter fun l : Fin n => n ≤ l.val + k ∧ l.val < a).card ≤
      (I.filter fun l => (σ⁻¹ l).val < a).card := by
  set B := Finset.univ.filter fun l : Fin n => l.val < a
  set C := Finset.univ.filter fun l : Fin n => n ≤ l.val + k
  set A := Finset.univ.filter fun l : Fin n => (σ⁻¹ l).val < a
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun l _ => σ⁻¹ l) (fun l hl => by simpa [A, B] using hl)
      (fun l _ l' _ h => σ⁻¹.injective h) (fun l hl => ⟨σ l, by simpa [A, B] using hl, by simp⟩)
  have e1 : (Finset.univ.filter fun l : Fin n => n ≤ l.val + k ∧ l.val < a) = C ∩ B := by
    ext l; simp [C, B]
  have e2 : (I.filter fun l => (σ⁻¹ l).val < a) = I ∩ A := by
    ext l; simp [A]
  rw [e1, e2]
  have hC : C.card ≤ k := by
    rw [← Finset.card_map Fin.valEmbedding]
    refine (Finset.card_le_card (t := Finset.Ico (n - k) n) ?_).trans (by rw [Nat.card_Ico]; omega)
    intro x hx
    simp only [Finset.mem_map, C, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    simp only [Finset.mem_Ico]
    omega
  have u1 := Finset.card_union_add_card_inter I A
  have u2 := Finset.card_union_add_card_inter C B
  have hIA : (I ∪ A).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  by_cases h : (C ∩ B).Nonempty
  · have hU : C ∪ B = Finset.univ := by
      obtain ⟨l, hl⟩ := h
      simp only [C, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      ext m
      simp only [C, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hU, Finset.card_univ, Fintype.card_fin] at u2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]
    simp

theorem indicator_perm_mem_polytope (a : ℕ) (σ : Equiv.Perm (Fin n)) :
    PhiModuleTheory.P.InP (fun l : Fin n => if l.val < a then (1 : ℤ) else 0)
      (fun l => if (σ⁻¹ l).val < a then (1 : ℤ) else 0) := by
  refine ⟨Equiv.sum_comp σ⁻¹ (fun l : Fin n => if l.val < a then (1 : ℤ) else 0), fun I => ?_⟩
  simp only [PhiModuleTheory.P.gSum, Finset.sum_boole, Finset.filter_filter]
  exact_mod_cast card_le a I.card σ I rfl

theorem tight_one (a : ℕ) (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    PhiModuleTheory.P.Tight (fun l : Fin n => if l.val < a then (1 : ℤ) else 0)
      (fun l => if (σ⁻¹ l).val < a then (1 : ℤ) else 0) I ↔
    (I.filter fun l => (σ⁻¹ l).val < a).card =
      (Finset.univ.filter fun l : Fin n => n ≤ l.val + I.card ∧ l.val < a).card := by
  simp only [PhiModuleTheory.P.Tight, PhiModuleTheory.P.gSum, Finset.sum_boole, Finset.filter_filter]
  constructor <;> intro h <;> exact_mod_cast h

theorem tight_empty (Λ r : Fin n → ℤ) : PhiModuleTheory.P.Tight Λ r ∅ := by
  simp only [PhiModuleTheory.P.Tight, PhiModuleTheory.P.gSum, Finset.sum_empty, Finset.card_empty, add_zero]
  refine (Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.1 hl).2 (by omega)).symm

theorem tight_univ (Λ r : Fin n → ℤ) (h : PhiModuleTheory.P.InP Λ r) : PhiModuleTheory.P.Tight Λ r Finset.univ := by
  simp only [PhiModuleTheory.P.Tight, PhiModuleTheory.P.gSum, Finset.card_univ, Fintype.card_fin]
  rw [h.1]
  congr 1
  ext l; simp

theorem sLeast_eq (i : ℕ) (v : Fin n → ℕ) (hv : Antitone v) :
    sLeast i v = ∑ l with n ≤ l.val + i, v l := by
  have h1 : (List.ofFn v).reverse.Pairwise (fun a b => decide (a ≤ b) = true) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_ofFn.2 fun a b hab => by simpa using hv hab.le
  have h2 := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at h h' ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.ofFn v)
  have hs : (List.ofFn v).mergeSort (fun a b => decide (a ≤ b)) = (List.ofFn v).reverse :=
    List.Perm.eq_of_pairwise (fun a b _ _ h h' => by simp only [decide_eq_true_eq] at h h'; omega) h2 h1
      ((List.mergeSort_perm _ _).trans (List.reverse_perm _).symm)
  unfold sLeast
  rw [hs, List.take_reverse, List.sum_reverse]
  have := List.sum_take_add_sum_drop (List.ofFn v) (List.length (List.ofFn v) - i)
  rw [List.sum_ofFn, List.sum_take_ofFn] at this
  rw [List.length_ofFn] at this ⊢
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < n - i)] at this
  have e : (Finset.univ.filter fun j : Fin n => ¬ j.val < n - i) =
      Finset.univ.filter fun j : Fin n => n ≤ j.val + i := by
    ext j; simp
  rw [e] at this
  omega

theorem minorsM_diag {R : Type} [CommRing R] (i : ℕ) (e : Fin n → R)
    (s t : {s : Finset (Fin n) // s.card = i}) :
    minorsM i (Matrix.diagonal e) s t = if s = t then ∏ l ∈ s.1, e l else 0 := by
  unfold minorsM
  split_ifs with h
  · subst h
    rw [Matrix.submatrix_diagonal _ _ (s.1.orderEmbOfFin s.2).injective, Matrix.det_diagonal,
      ← Finset.prod_coe_sort s.1]
    exact Fintype.prod_equiv (s.1.orderIsoOfFin s.2).toEquiv _ _ fun j => by
      simp [Finset.coe_orderIsoOfFin_apply]
  · obtain ⟨l, hl, hlt⟩ : ∃ l ∈ s.1, l ∉ t.1 := by
      by_contra c
      push Not at c
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le c (by rw [s.2, t.2])))
    obtain ⟨j, hj⟩ : ∃ j, s.1.orderEmbOfFin s.2 j = l := by
      have : l ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hl
      exact this
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro k
    simp only [Matrix.submatrix_apply, hj]
    rw [Matrix.diagonal_apply_ne]
    intro e'
    apply hlt
    rw [e']
    exact Finset.orderEmbOfFin_mem _ _ _

theorem not_nil_diag {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R] (β : ι → R) (s : ι)
    (hs : IsUnit (β s)) : ¬ IsNilpotent (Matrix.diagonal β) := by
  rintro ⟨m, hm⟩
  rw [Matrix.diagonal_pow] at hm
  have := congrFun (congrFun hm s) s
  rw [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at this
  exact (hs.pow m).ne_zero this

theorem list_prod_diag {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (L : List ℕ) (g : ℕ → ι → R) :
    (L.map fun k => Matrix.diagonal (g k)).prod = Matrix.diagonal fun s => (L.map fun k => g k s).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Matrix.diagonal_mul_diagonal]

theorem prod_ite_one' {α R : Type} [CommMonoid R] (s : Finset α) (P : α → Prop) [DecidablePred P] (d : R) :
    ∏ l ∈ s, (if P l then d else 1) = d ^ (s.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem unit_of_cancel {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (d : Fin N → R) (act : Fin N → Prop)
    (hact : ∀ t, act t → d t ≠ 0) (hin : ∀ t, ¬ act t → IsUnit (d t)) (m k : Fin N → ℕ)
    (hk : ∀ t, act t → k t = m t) (V B : R) (hV : IsUnit V)
    (h : (∏ t, d t ^ m t) * B = (∏ t, d t ^ k t) * V) : IsUnit B := by
  have e1 := Finset.prod_filter_mul_prod_filter_not Finset.univ act (fun t => d t ^ m t)
  have e2 := Finset.prod_filter_mul_prod_filter_not Finset.univ act (fun t => d t ^ k t)
  rw [← e1, ← e2] at h
  have e3 : ∏ t ∈ Finset.univ.filter act, d t ^ k t = ∏ t ∈ Finset.univ.filter act, d t ^ m t :=
    Finset.prod_congr rfl fun t ht => by rw [hk t (Finset.mem_filter.1 ht).2]
  rw [e3] at h
  have h0 : (∏ t ∈ Finset.univ.filter act, d t ^ m t) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t ht => pow_ne_zero _ (hact t (Finset.mem_filter.1 ht).2)
  rw [mul_assoc, mul_assoc] at h
  have h2 := mul_left_cancel₀ h0 h
  have hu : IsUnit ((∏ t ∈ Finset.univ.filter (fun t => ¬ act t), d t ^ k t) * V) :=
    (IsUnit.prod_iff.2 fun t ht => (hin t (Finset.mem_filter.1 ht).2).pow _).mul hV
  rw [← h2] at hu
  exact isUnit_of_mul_isUnit_right hu

end comb
