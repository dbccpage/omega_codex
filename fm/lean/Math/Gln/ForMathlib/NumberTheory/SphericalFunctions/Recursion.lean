import Gln.ForMathlib.NumberTheory.SphericalFunctions.AltBasic

open Finset

namespace Science.SphericalFunctions

variable {n : ℕ}

theorem twoRho_add (l m : Fin n → ℤ) : twoRho (l + m) = twoRho l + twoRho m := by
  simp [twoRho, add_mul, sum_add_distrib]

theorem twoRho_zero : twoRho (0 : Fin n → ℤ) = 0 := by simp [twoRho]

theorem twoRho_comp_rev (l : Fin n → ℤ) : twoRho (l ∘ Fin.rev) = -twoRho l := by
  unfold twoRho
  rw [← Equiv.sum_comp Fin.revPerm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := i.2
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [← mul_neg]
  congr 1
  omega

theorem twoRho_comp_swap {m : Fin n → ℤ} {i j : Fin n} (hij : j.val = i.val + 1)
    (hm : m j = m i + 1) : twoRho (m ∘ Equiv.swap i j) = twoRho m + 2 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have h : m ∘ Equiv.swap i j = m + (Pi.single i 1 - Pi.single j 1) := by
    funext k
    by_cases hi : k = i
    · subst hi; simp [hm, hne]
    by_cases hj : k = j
    · subst hj; simp [hm, hne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  rw [h, twoRho_add]
  simp only [twoRho, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true, hij]
  push_cast
  ring

theorem twoRho_indicator (S : Finset (Fin n)) :
    twoRho (fun i => if i ∈ S then 1 else 0) + (#S * (n - #S) : ℕ) =
      2 * #{p : Fin n × Fin n | p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S} := by
  let s : Fin n → Fin n → ℤ := fun i j => (if i < j then 1 else 0) - (if j < i then 1 else 0)
  have h1 (i : Fin n) : ((n : ℤ) - 1 - 2 * (i : ℕ)) = ∑ j, s i j := by
    have := i.2
    simp only [s, sum_sub_distrib, sum_boole, filter_lt_eq_Ioi, filter_gt_eq_Iio, Fin.card_Ioi,
      Fin.card_Iio]
    omega
  have h2 : ∑ i ∈ S, ∑ j ∈ S, s i j = 0 := by
    simp only [s, sum_sub_distrib]
    rw [sum_comm, sub_self]
  have h3 : twoRho (fun i => if i ∈ S then 1 else 0) = ∑ i ∈ S, ∑ j ∈ Sᶜ, s i j := by
    simp only [twoRho, h1, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    simp only [← sum_add_sum_compl S (s _), sum_add_distrib, h2, zero_add]
  have h4 : ((#S * (n - #S) : ℕ) : ℤ) = ∑ i ∈ S, ∑ j ∈ Sᶜ, 1 := by
    simp [card_compl]
  have h5 : ({p : Fin n × Fin n | p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S} : Finset _) =
      {p ∈ S ×ˢ Sᶜ | p.1 < p.2} := by
    ext p; simp [and_comm]
  rw [h3, h4, h5, ← sum_boole, sum_product, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := fun h => by simp [← h, hi] at hj
  rcases lt_or_gt_of_ne hne with h | h <;> simp [s, h, h.not_gt]

variable {A : Type*} [CommRing A] [Algebra ℂ A] {τ : ℝ} {D : (Fin n → ℤ) → A}

private theorem exists_straighten
    (hswap : ∀ (m : Fin n → ℤ) (i j : Fin n), j.val = i.val + 1 → m j = m i + 1 →
      D m = (τ : ℂ) • D (m ∘ Equiv.swap i j))
    {l : Fin n → ℤ} (hl : Antitone l) (S : Finset (Fin n)) :
    ∃ S' : Finset (Fin n), #S' = #S ∧ Antitone (l + fun i => if i ∈ S' then 1 else 0) ∧
      ∃ k : ℕ, D (l + fun i => if i ∈ S then 1 else 0) =
        ((τ ^ k : ℝ) : ℂ) • D (l + fun i => if i ∈ S' then 1 else 0) := by
  induction h : ∑ i ∈ S, i.val using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    by_cases ha : Antitone (l + fun i => if i ∈ S then 1 else 0)
    · exact ⟨S, rfl, ha, 0, by simp⟩
    obtain ⟨i, j, hij, hlt⟩ := exists_lt_of_not_antitone ha
    have hle : l j ≤ l i := hl (by rw [Fin.le_def]; omega)
    simp only [Pi.add_apply] at hlt
    have hi : i ∉ S := fun hi => by simp only [hi, if_true] at hlt; split_ifs at hlt <;> omega
    have hj : j ∈ S := by by_contra hj; simp only [hi, hj, if_false] at hlt; omega
    simp only [hi, hj, if_true, if_false] at hlt
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    have hi' : i ∉ S.erase j := fun h => hi (mem_of_mem_erase h)
    obtain ⟨S', hc, ha', k, hk⟩ := ih (∑ x ∈ insert i (S.erase j), x.val) (by
      rw [sum_insert hi', ← h, ← add_sum_erase S _ hj]; omega) _ rfl
    refine ⟨S', ?_, ha', k + 1, ?_⟩
    · rw [hc, card_insert_of_notMem hi', card_erase_add_one hj]
    · rw [hswap _ i j hij (by simp only [Pi.add_apply, hi, hj, if_true, if_false]; omega),
        pow_succ', Complex.ofReal_mul, mul_smul, ← hk]
      congr 2
      funext x
      by_cases hxi : x = i
      · subst hxi; simp [hj]; omega
      by_cases hxj : x = j
      · subst hxj; simp [hi, hne.symm]; omega
      simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

private theorem sum_lt_of_isLowerSet {S T : Finset (Fin n)} (hT : ∀ i ∈ T, ∀ j ≤ i, j ∈ T)
    (hc : #S = #T) (hne : S ≠ T) :
    ∑ i ∈ S, ((n : ℤ) - i.val) < ∑ i ∈ T, ((n : ℤ) - i.val) := by
  have hTne : T.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hne (card_eq_zero.1 hc)
  set a := T.max' hTne
  have key : ∑ i ∈ S, ((a.val : ℤ) + 1 - i.val) < ∑ i ∈ T, ((a.val : ℤ) + 1 - i.val) := by
    have hpos : ∀ i ∈ T, (0 : ℤ) < a.val + 1 - i.val := fun i hi => by
      have : i.val ≤ a.val := T.le_max' i hi
      omega
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ T, b ∉ S := by
      by_contra! h
      exact hne (eq_of_subset_of_card_le h hc.le).symm
    calc _ ≤ ∑ i ∈ S ∩ T, ((a.val : ℤ) + 1 - i.val) := by
          refine sum_le_sum_of_subset_of_nonpos' inter_subset_left fun i hi hi' => ?_
          have : ¬ i ≤ a := fun h => hi' (mem_inter.2 ⟨hi, hT a (T.max'_mem hTne) i h⟩)
          rw [Fin.le_def] at this
          omega
      _ < _ := sum_lt_sum_of_subset inter_subset_right hb (by simp [hb']) (hpos b hb)
          fun j hj _ => (hpos j hj).le
  simp only [sum_sub_distrib, sum_const, hc] at key ⊢
  omega

theorem eq_zero_of_pieri (hτ : 0 ≤ τ) {e : ℕ → A} (he : IsUnit (e n))
    (hswap : ∀ (m : Fin n → ℤ) (i j : Fin n), j.val = i.val + 1 → m j = m i + 1 →
      D m = (τ : ℂ) • D (m ∘ Equiv.swap i j))
    (hpieri : ∀ l, Antitone l → ∀ r, 1 ≤ r → r ≤ n →
      e r * D l = ∑ S ∈ powersetCard r univ, D (l + fun i => if i ∈ S then 1 else 0))
    (h0 : D 0 = 0) {l : Fin n → ℤ} (hl : Antitone l) : D l = 0 := by
  have hpos : ∀ (N : ℕ) (l : Fin n → ℤ), Antitone l → (∀ i, 0 ≤ l i) →
      ∑ i, l i * ((n : ℤ) - i.val) < N → D l = 0 := by
    intro N
    induction N with
    | zero =>
      intro l _ h hN
      exact absurd hN (not_lt.2 (sum_nonneg fun i _ => mul_nonneg (h i) (by have := i.2; omega)))
    | succ N ih =>
      intro l hl h hN
      set T : Finset (Fin n) := {i | 0 < l i} with hT
      rcases T.eq_empty_or_nonempty with hE | hE
      · have : l = 0 := funext fun i => le_antisymm (not_lt.1 fun hi => by
          have : i ∈ T := by simpa [hT] using hi
          simp [hE] at this) (h i)
        rw [this, h0]
      set m : Fin n → ℤ := l - fun i => if i ∈ T then 1 else 0 with hm
      have hm0 : ∀ i, 0 ≤ m i := fun i => by
        have := h i
        simp only [hm, hT, Pi.sub_apply, mem_filter_univ]; split_ifs <;> omega
      have hma : Antitone m := fun i j hij => by
        have := hl hij
        have := h j
        simp only [hm, hT, Pi.sub_apply, mem_filter_univ]; split_ifs <;> omega
      have hlm : l = m + fun i => if i ∈ T then 1 else 0 := by simp [hm]
      have hw (S : Finset (Fin n)) :
          ∑ i, (m + fun i => if i ∈ S then 1 else 0 : Fin n → ℤ) i * ((n : ℤ) - i.val) =
            ∑ i, m i * ((n : ℤ) - i.val) + ∑ i ∈ S, ((n : ℤ) - i.val) := by
        simp [add_mul, sum_add_distrib]
      rw [hlm, hw] at hN
      have hParameterPos : 0 < ∑ i ∈ T, ((n : ℤ) - i.val) :=
        sum_pos (fun i _ => by have := i.2; omega) hE
      have hp := hpieri m hma #T hE.card_pos (by simpa using card_le_univ T)
      rw [ih m hma hm0 (by push_cast at hN; omega), mul_zero] at hp
      have hc : ∀ S : Finset (Fin n), ∃ c : ℝ, 0 ≤ c ∧ (S = T → c = 1) ∧ (#S = #T →
          D (m + fun i => if i ∈ S then 1 else 0) = (c : ℂ) • D l) := fun S => by
        by_cases hS : S = T
        · exact ⟨1, zero_le_one, fun _ => rfl, fun _ => by rw [hS, ← hlm]; simp⟩
        obtain ⟨S', hc, ha, k, hk⟩ := exists_straighten hswap hma S
        by_cases hS' : S' = T
        · exact ⟨τ ^ k, by positivity, fun h => absurd h hS, fun _ => by rw [hk, hS', ← hlm]⟩
        refine ⟨0, le_rfl, fun h => absurd h hS, fun hcard => ?_⟩
        have := sum_lt_of_isLowerSet (T := T) (fun i hi j hj => by
          simp only [hT, mem_filter_univ] at hi ⊢; exact hi.trans_le (hl hj)) (hc.trans hcard) hS'
        rw [hk, ih _ ha (fun i => by
          have := hm0 i; simp only [Pi.add_apply]; split_ifs <;> omega)
          (by rw [hw]; push_cast at hN; omega)]
        simp
      choose c hc0 hc1 hc using hc
      rw [sum_congr rfl fun S hS => hc S (mem_powersetCard.1 hS).2, ← sum_smul,
        ← Complex.ofReal_sum] at hp
      have : 0 < ∑ S ∈ powersetCard #T univ, c S :=
        sum_pos' (fun S _ => hc0 S) ⟨T, by simp, by rw [hc1 T rfl]; exact one_pos⟩
      exact (IsUnit.smul_eq_zero (Ne.isUnit (by exact_mod_cast this.ne'))).1 hp.symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim l 0, h0]
  have hshift : ∀ (k : ℕ) (l : Fin n → ℤ), Antitone l → D (l + fun _ => (k : ℤ)) = 0 → D l = 0 := by
    intro k
    induction k with
    | zero => intro l _ h; simpa [← Pi.zero_def] using h
    | succ k ih =>
      intro l hl h
      apply ih l hl
      have hp := hpieri (l + fun _ => (k : ℤ)) (fun i j hij => by simpa using hl hij) n hn le_rfl
      have hu : powersetCard n (univ : Finset (Fin n)) = {univ} := by
        simpa using powersetCard_self (univ : Finset (Fin n))
      rw [hu, sum_singleton] at hp
      rw [← he.mul_right_eq_zero, hp, ← h]
      congr 1
      funext i
      simp [add_assoc]
  have hlt (a : ℤ) : a < (a.toNat + 1 : ℕ) := by omega
  refine hshift (∑ i, (l i).natAbs) l hl (hpos _ _ (fun i j hij => by simpa using hl hij)
    (fun i => ?_) (hlt _))
  have : (l i).natAbs ≤ ∑ i, (l i).natAbs :=
    single_le_sum (f := fun i => (l i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  simp only [Pi.add_apply]
  omega

end Science.SphericalFunctions
