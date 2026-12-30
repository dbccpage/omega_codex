import Gln.ForMathlib.NumberTheory.SphericalFunctions.Proof.Defs

open Finset

namespace Science.SphericalFunctions

variable {M : Type*} [CommMonoid M] {n m : ℕ}

@[to_additive]
theorem prod_pairs_comp {g : Fin n → Fin n → M} (hg : ∀ a b, g a b = g b a)
    (w : Equiv.Perm (Fin n)) :
    ∏ i, ∏ j ∈ Ioi i, g (w i) (w j) = ∏ i, ∏ j ∈ Ioi i, g i j := by
  rw [← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp),
    ← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp)]
  have key (w : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (hp : p.1 < p.2) :
      min (w p.1) (w p.2) < max (w p.1) (w p.2) := min_lt_max.2 (w.injective.ne hp.ne)
  have key₂ (w : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (hp : p.1 < p.2) :
      (min (w.symm (min (w p.1) (w p.2))) (w.symm (max (w p.1) (w p.2))),
        max (w.symm (min (w p.1) (w p.2))) (w.symm (max (w p.1) (w p.2)))) = p := by
    rcases le_total (w p.1) (w p.2) with h | h <;> simp [h, hp.le]
  refine prod_nbij' (fun p => (min (w p.1) (w p.2), max (w p.1) (w p.2)))
    (fun p => (min (w.symm p.1) (w.symm p.2), max (w.symm p.1) (w.symm p.2))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa using key w p (by simpa using hp)
  · intro p hp
    simpa using key w.symm p (by simpa using hp)
  · intro p hp
    exact key₂ w p (by simpa using hp)
  · intro p hp
    exact key₂ w.symm p (by simpa using hp)
  · intro p _
    rcases le_total (w p.1) (w p.2) with h | h
    · simp [h]
    · simp [h, hg (w p.1)]

theorem prod_outer_comp {B : Set (Fin n)} [DecidablePred (· ∈ B)] (hB : B.OrdConnected)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ x ∉ B, σ x = x) (g : Fin n → Fin n → M) :
    ∏ p : Fin n × Fin n with p.1 < p.2 ∧ ¬ (p.1 ∈ B ∧ p.2 ∈ B), g (σ p.1) (σ p.2) =
      ∏ p : Fin n × Fin n with p.1 < p.2 ∧ ¬ (p.1 ∈ B ∧ p.2 ∈ B), g p.1 p.2 := by
  have hm (a : Fin n) : σ a ∈ B ↔ a ∈ B := by
    by_cases ha : a ∈ B
    · refine iff_of_true ?_ ha
      by_contra h
      exact h ((σ.injective (hσ _ h)).symm ▸ ha)
    · rw [hσ a ha]
  have h₁ {a a' b : Fin n} (ha : a ∈ B) (ha' : a' ∈ B) (hb : b ∉ B) (h : a < b) : a' < b := by
    by_contra h'
    exact hb (hB.out ha ha' ⟨h.le, not_lt.1 h'⟩)
  have h₂ {a a' b : Fin n} (ha : a ∈ B) (ha' : a' ∈ B) (hb : b ∉ B) (h : b < a) : b < a' := by
    by_contra h'
    exact hb (hB.out ha' ha ⟨not_lt.1 h', h.le⟩)
  refine prod_equiv (σ.prodCongr σ) (fun ⟨a, b⟩ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hm]
  refine and_congr_left fun h => ?_
  by_cases ha : a ∈ B
  · have hb : b ∉ B := fun hb => h ⟨ha, hb⟩
    rw [hσ b hb]
    exact ⟨h₁ ha ((hm a).2 ha) hb, h₁ ((hm a).2 ha) ha hb⟩
  · rw [hσ a ha]
    by_cases hb : b ∈ B
    · exact ⟨h₂ hb ((hm b).2 hb) ha, h₂ ((hm b).2 hb) hb ha⟩
    · rw [hσ b hb]

theorem prod_pairs_split {ι : Fin m → Fin n} (hι : StrictMono ι) (g : Fin n → Fin n → M) :
    ∏ i, ∏ j ∈ Ioi i, g i j =
      (∏ p : Fin n × Fin n with p.1 < p.2 ∧ ¬ (p.1 ∈ Set.range ι ∧ p.2 ∈ Set.range ι),
        g p.1 p.2) * ∏ i, ∏ j ∈ Ioi i, g (ι i) (ι j) := by
  rw [← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp),
    ← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp), mul_comm,
    ← prod_filter_mul_prod_filter_not _
    (fun p : Fin n × Fin n => p.1 ∈ Set.range ι ∧ p.2 ∈ Set.range ι), filter_filter, filter_filter]
  congr 1
  symm
  refine prod_nbij (fun p => (ι p.1, ι p.2)) ?_ ?_ ?_ fun _ _ => rfl
  · intro p hp
    simpa [hι.lt_iff_lt] using hp
  · intro p _ q _ h
    simpa [hι.injective.eq_iff, Prod.ext_iff] using h
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨h, ⟨a, rfl⟩, b, rfl⟩ := h
    exact ⟨(a, b), by simpa [hι.lt_iff_lt] using h, rfl⟩

@[simp] theorem insertPerm_same (p q : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertPerm p q σ p = q := by
  simp [insertPerm]

@[simp] theorem insertPerm_succAbove (p q : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertPerm p q σ (p.succAbove i) = q.succAbove (σ i) := by
  simp [insertPerm]

theorem sum_perm_fix_left {N : Type*} [AddCommMonoid N] (p : Fin (n + 1))
    (F : Equiv.Perm (Fin (n + 1)) → N) : ∑ w, F w = ∑ q, ∑ σ, F (insertPerm p q σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun x => insertPerm p x.1 x.2) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨q, σ⟩ ⟨q', σ'⟩ h => ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have h₁ : q = q' := by simpa using DFunLike.congr_fun h p
  subst h₁
  refine Prod.ext rfl (Equiv.ext fun i => ?_)
  simpa using DFunLike.congr_fun h (p.succAbove i)

theorem sum_perm_fix_right {N : Type*} [AddCommMonoid N] (q : Fin (n + 1))
    (F : Equiv.Perm (Fin (n + 1)) → N) : ∑ w, F w = ∑ p, ∑ σ, F (insertPerm p q σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun x => insertPerm x.1 q x.2) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨p, σ⟩ ⟨p', σ'⟩ h => ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have h₁ : p = p' := by
    apply (insertPerm p q σ).injective
    rw [insertPerm_same, show insertPerm p q σ = insertPerm p' q σ' from h, insertPerm_same]
  subst h₁
  refine Prod.ext rfl (Equiv.ext fun i => ?_)
  simpa using DFunLike.congr_fun h (p.succAbove i)

theorem prod_pairs_succAbove (p : Fin (n + 1)) (g : Fin (n + 1) → Fin (n + 1) → M) :
    ∏ i, ∏ j ∈ Ioi i, g i j =
      (∏ i : Fin n, if p.succAbove i < p then g (p.succAbove i) p else g p (p.succAbove i)) *
        ∏ i, ∏ j ∈ Ioi i, g (p.succAbove i) (p.succAbove j) := by
  have h (k : ℕ) (f : Fin k → Fin k → M) :
      ∏ i, ∏ j ∈ Ioi i, f i j = ∏ i, ∏ j, if i < j then f i j else 1 := by
    rw [← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp), prod_filter, Fintype.prod_prod_type]
  rw [h, h, Fin.prod_univ_succAbove _ p, Fin.prod_univ_succAbove _ p]
  simp only [Fin.prod_univ_succAbove _ p, lt_irrefl, if_false, one_mul, prod_mul_distrib,
    Fin.succAbove_lt_succAbove_iff]
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rcases lt_or_gt_of_ne (p.succAbove_ne i) with h | h <;> simp [h, h.not_gt]

theorem exists_lt_of_not_antitone {n : ℕ} {α : Type*} [LinearOrder α]
    {m : Fin n → α} (h : ¬ Antitone m) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ m i < m j := by
  cases n with
  | zero => exact absurd (fun i => i.elim0) h
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i.castSucc, i.succ, by simp, hi⟩

end Science.SphericalFunctions
