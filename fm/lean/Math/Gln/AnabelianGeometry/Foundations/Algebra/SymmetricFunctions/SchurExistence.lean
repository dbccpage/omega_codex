import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.BidiagonalMatrix
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
variable {R : Type} [Field R] {k : ℕ}

private theorem pos {A : Multiset R} {s s' : (Fin k → ℤ) → R} (h : IsSch A s) (h' : IsSch A s') (a : Lex (Fin k → ℕ)) :
    s (fun i => ofLex a i) = s' fun i => ofLex a i := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨a, rfl⟩ := toLex.surjective a
    simp only [ofLex_toLex]
    by_cases d : Dom fun i => (a i : ℤ)
    swap
    · rw [h.2.1 _ d, h'.2.1 _ d]
    by_cases z : a = 0
    · subst z; exact h.1.trans h'.1.symm
    have da : ∀ i j, i ≤ j → a j ≤ a i := fun i j l => Nat.cast_le.1 (d l)
    let J := Finset.univ.filter fun i => 0 < a i
    have key : ∀ I : Finset (Fin k), ¬ J ⊆ I → s ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ I then 1 else 0) =
        s' ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ I then 1 else 0) := fun I q => by
      obtain ⟨i, hi, mn⟩ := Finset.exists_min_image (J \ I) id (Finset.sdiff_nonempty.2 q)
      simp only [J, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, id] at hi mn
      have := ih (toLex fun i => a i - 1 + if i ∈ I then 1 else 0) ⟨i, fun l t => ?_, ?_⟩
      · convert this using 2 <;> ext <;> simp
      · have := da l i (le_of_lt t)
        have m : l ∈ I := by_contra fun u => (mn l ⟨by omega, u⟩).not_gt t
        change a l - 1 + _ = a l
        rw [if_pos m]; omega
      · change a i - 1 + _ < a i
        rw [if_neg hi.2]; omega
    have db : Dom fun i => ((a i - 1 : ℕ) : ℤ) := fun i j l => by have := da i j l; simp only; omega
    have k0 := key ∅ fun q => z (funext fun i => by simpa [J] using @q i)
    simp only [Finset.notMem_empty, if_false, ← Pi.zero_def, add_zero] at k0
    have e := h.2.2 _ db J.card
    have m : J ∈ Finset.powersetCard J.card Finset.univ := by simp
    rw [k0, ← h'.2.2 _ db, ← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ _ m, Finset.sum_congr rfl fun I hI => key I fun q =>
      Finset.ne_of_mem_erase hI (Finset.eq_of_subset_of_card_le q (Finset.mem_powersetCard.1 (Finset.mem_of_mem_erase hI)).2.le).symm,
      add_left_inj] at e
    have : ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ J then 1 else 0) = fun i => (a i : ℤ) := funext fun i => by
      simp only [J, Pi.add_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rwa [this] at e
theorem schurFunctionExistsUnique_holds : SchurFunctionExistsUnique := by
  intro R _ k A c z
  obtain ⟨α, h, rfl⟩ := exists_fin_enumeration_ne_zero A c z
  refine existsUnique_of_exists_of_unique ⟨_, isSchur_bidiagonalOrbitDet h⟩ fun s s' p p' => funext fun a => ?_
  have pc : Finset.powersetCard k (Finset.univ : Finset (Fin k)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin k))
  have ne : (Finset.univ.val.map α).esymm k ≠ 0 := by
    rw [Finset.esymm_map_val, pc, Finset.sum_singleton]; exact Finset.prod_ne_zero_iff.2 fun i _ => h i
  have key : ∀ (n : ℕ) (a : Fin k → ℤ), (∀ i, 0 ≤ a i + n) → s a = s' a := fun n => by
    induction n with
    | zero =>
      intro a q
      convert pos p p' (toLex fun i => (a i).toNat) using 2 <;> ext i <;> simpa using q i
    | succ n ih =>
      intro a q
      by_cases d : Dom a
      · apply mul_left_cancel₀ ne
        rw [← p.2.2 a d, ← p'.2.2 a d, pc, Finset.sum_singleton, Finset.sum_singleton]
        exact ih _ fun i => by have := q i; simp; omega
      · rw [p.2.1 _ d, p'.2.1 _ d]
  obtain ⟨t, ht⟩ := Finite.bddBelow_range a
  exact key t.natAbs a fun i => by have : t ≤ a i := ht ⟨i, rfl⟩; omega
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
