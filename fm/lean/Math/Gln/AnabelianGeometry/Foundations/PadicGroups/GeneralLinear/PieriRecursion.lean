import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.Pieri
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

private theorem sym (φ : (Fin (k + 1) → ℤ) → Om) (S : ∀ a i l, i ≠ 0 → l ≠ 0 → φ (a ∘ Equiv.swap i l) = φ a)
    (b : Fin (k + 1) → ℤ) (t : ℤ) (J : Finset (Fin (k + 1))) (n : ℕ) : ∀ I : Finset (Fin (k + 1)), (I \ J).card = n → I.card = J.card →
    (∀ i, ¬ (i ∈ I ↔ i ∈ J) → i ≠ 0 ∧ b i = t) → φ (b + pieriA_i I) = φ (b + pieriA_i J) := by
  induction n with
  | zero =>
    intro I h c _
    rw [Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)) c.ge]
  | succ n ih =>
    intro I h c H
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < (I \ J).card by omega)
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (show 0 < (J \ I).card by rw [← Finset.card_sdiff_comm c]; omega)
    have hi' := Finset.mem_sdiff.1 hi
    have hl' := Finset.mem_sdiff.1 hl
    have p := H i (by tauto)
    have q := H l (by tauto)
    rw [← ih (insert l (I.erase i)) ?_ ?_ fun x hx => H x ?_, ← S _ i l p.1 q.1]
    · congr 1
      funext x
      simp only [Function.comp, Pi.add_apply, pieriA_i, Finset.mem_insert, Finset.mem_erase]
      have n : i ≠ l := fun r => hi'.2 (r ▸ hl'.1)
      by_cases x1 : x = i
      · simp [x1, p.2, q.2, hl'.2, n]
      by_cases x2 : x = l
      · simp [x2, p.2, q.2, hi'.1]
      simp [x1, x2, Equiv.swap_apply_of_ne_of_ne]
    · rw [Finset.insert_sdiff_of_mem _ hl'.1, Finset.erase_sdiff_comm, Finset.card_erase_of_mem hi, h]; rfl
    · rw [Finset.card_insert_of_notMem (fun r => hl'.2 (Finset.mem_of_mem_erase r)), Finset.card_erase_add_one hi'.1, c]
    · intro r
      have x1 : x ≠ i := by rintro rfl; exact hi'.2 (r.1 hi'.1)
      have x2 : x ≠ l := by rintro rfl; exact hl'.2 (r.2 hl'.1)
      simp [x1, x2, r] at hx
theorem eq_zero_of_pieri_recursion [CharZero Om] (φ : (Fin (k + 1) → ℤ) → Om) (e : ℕ → Om) (he : e (k + 1) ≠ 0)
    (S : ∀ a i l, i ≠ 0 → l ≠ 0 → φ (a ∘ Equiv.swap i l) = φ a)
    (T : ∀ b j, ∃ c : Finset (Fin (k + 1)) → ℕ, (∀ I, c I ≠ 0) ∧
      ∑ I ∈ Finset.powersetCard j Finset.univ, c I * φ (b + pieriA_i I) = e j * φ b)
    (B : ∀ a : Fin (k + 1) → ℤ, a 0 = -1 → (∀ i, a i = 0 ∨ a i = -1) → φ a = 0) (a) : φ a = 0 := by
  have c1 : ∀ b, φ (b + 1) = 0 ↔ φ b = 0 := fun b => by
    obtain ⟨c, c0, h⟩ := T b (k + 1)
    rw [show Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (k + 1))) = {Finset.univ} by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (k + 1))), Finset.sum_singleton,
      show pieriA_i (Finset.univ : Finset (Fin (k + 1))) = 1 by ext; simp] at h
    rw [← mul_eq_zero_iff_left he (b := φ b), ← h, mul_eq_zero_iff_left (Nat.cast_ne_zero.2 (c0 _))]
  have cn : ∀ (n : ℕ) b, φ (b + n) = 0 ↔ φ b = 0 := fun n b => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, c1, ih]
  let δ : Fin (k + 1) → ℤ := fun i => if i = 0 then 1 else 0
  have key : ∀ (n : ℕ) (a : Fin (k + 1) → ℤ), (∀ i, 0 ≤ a i) → ∑ i, (2 * a i + δ i) ^ 2 < (n : ℤ) → φ a = 0 := fun n => by
    induction n with
    | zero => exact fun a _ h => absurd h (Finset.sum_nonneg fun _ _ => sq_nonneg _).not_gt
    | succ n ih =>
      intro a a0 h
      by_cases q : ∀ i, a i = a 0 ∨ a i = a 0 + 1
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a0 0)
        rw [← sub_add_cancel a (m + 1 : ℕ), cn]
        refine B _ (by simp [hm]) fun i => ?_
        have := q i
        simp only [Pi.sub_apply, Pi.natCast_apply]
        omega
      obtain ⟨t, t0, t1, u, hu⟩ : ∃ t, 0 ≤ t ∧ a 0 ≠ t ∧ ∃ u, t < a u := by
        obtain ⟨i, hi⟩ := not_forall.1 q
        have := a0 i
        have := a0 0
        rcases lt_or_ge (a i) (a 0) with l | l
        exacts [⟨a i, by omega, by omega, 0, l⟩, ⟨a 0 + 1, by omega, by omega, i, by omega⟩]
      let J := Finset.univ.filter fun i => t < a i
      have mJ : ∀ i, i ∈ J ↔ t < a i := fun i => by simp [J]
      obtain ⟨b, hb⟩ : ∃ b, a = b + pieriA_i J := ⟨_, (sub_add_cancel _ _).symm⟩
      have hb' : ∀ i, a i = b i + if i ∈ J then 1 else 0 := congrFun hb
      have b0 : ∀ i, 0 ≤ b i := fun i => by
        have := a0 i
        have := hb' i
        simp only [mJ] at this
        split_ifs at this <;> omega
      have d0 : ∀ i, 0 ≤ δ i := fun i => by simp only [δ]; split_ifs <;> omega
      have z : φ b = 0 := ih b b0 (by
        have : ∑ i, (2 * b i + δ i) ^ 2 < ∑ i, (2 * a i + δ i) ^ 2 := by
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨u, Finset.mem_univ _, ?_⟩
          · rw [hb']; split_ifs <;> linarith [b0 i, d0 i]
          · rw [hb', if_pos ((mJ u).2 hu)]; linarith [b0 u, d0 u]
        omega)
      obtain ⟨c, c0, s⟩ := T b J.card
      rw [z, mul_zero, Finset.sum_congr rfl (g := fun I => ((if ∀ i, ¬ (i ∈ I ↔ i ∈ J) → i ≠ 0 ∧ b i = t then c I else 0 : ℕ) : Om) * φ a)
        fun I hI => ?_, ← Finset.sum_mul, ← Nat.cast_sum, mul_eq_zero, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at s
      · exact s.resolve_left fun s => c0 J (by simpa using s J (by simp))
      have cI := (Finset.mem_powersetCard.1 hI).2
      split_ifs with w
      · rw [sym φ S b t J _ I rfl cI w, ← hb]
      rw [ih _ (fun i => by have := b0 i; simp only [Pi.add_apply, pieriA_i]; split_ifs <;> omega), Nat.cast_zero, zero_mul, mul_zero]
      have : ∑ i, ((2 * (b + pieriA_i I) i + δ i) ^ 2 + (8 * t + 4) * pieriA_i J i) <
          ∑ i, ((2 * a i + δ i) ^ 2 + (8 * t + 4) * pieriA_i I i) := by
        obtain ⟨v, hv⟩ := not_forall.1 w
        have A : ∀ i, (i ∈ J → 2 * t ≤ 2 * b i + δ i) ∧ (i ∉ J → 2 * b i + δ i ≤ 2 * t) := fun i => by
          have := hb' i
          simp only [mJ, δ] at this ⊢
          by_cases r : i = 0
          · subst r
            simp only [if_true]
            split_ifs at this <;> omega
          · simp only [if_neg r]
            split_ifs at this <;> omega
        have A' : 2 * b v + δ v ≠ 2 * t := fun r => hv fun _ => by
          simp only [δ] at r
          split_ifs at r with x
          exacts [by omega, ⟨x, by omega⟩]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨v, Finset.mem_univ _, ?_⟩
        · have := A i
          simp only [hb', Pi.add_apply, pieriA_i]
          split_ifs with x y y
          exacts [le_rfl, by linarith [this.2 y], by linarith [this.1 y], le_rfl]
        · have := A v
          simp only [hb', Pi.add_apply, pieriA_i]
          split_ifs with x y y
          exacts [absurd (fun r => absurd (iff_of_true x y) r) hv, by linarith [(this.2 y).lt_of_ne A'], by linarith [(this.1 y).lt_of_ne' A'],
            absurd (fun r => absurd (iff_of_false x y) r) hv]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pieriA_i, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, cI, add_lt_add_iff_right] at this
      exact this.trans_le (by omega)
  obtain ⟨t, ht⟩ := Finite.bddBelow_range a
  rw [← cn t.natAbs]
  exact key _ _ (fun i => by have : t ≤ a i := ht ⟨i, rfl⟩; simp only [Pi.add_apply, Pi.natCast_apply]; omega) (exists_nat_gt _).choose_spec
end PadicSections.G.FunctionFieldLanglands.Lo
