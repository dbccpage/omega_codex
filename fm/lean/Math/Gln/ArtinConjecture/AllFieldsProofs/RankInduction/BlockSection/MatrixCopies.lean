import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocusBlockSection
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble Matrix
open scoped Classical
variable {n m : ℕ} {R : Type} [CommRing R]

def InBlockInterval (m c i : ℕ) : Prop := c ≤ i ∧ i ≤ c + m
structure DisjointIntervals (n m : ℕ) (C : Finset ℕ) : Prop where
  le : ∀ c ∈ C, c + m ≤ n
  disj : ∀ c ∈ C, ∀ c' ∈ C, ∀ i, InBlockInterval m c i → InBlockInterval m c' i → c = c'
def ix (m c i : ℕ) : Fin (m + 1) := ⟨(i - c) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
theorem indexInInterval_val {c i : ℕ} (h : InBlockInterval m c i) : (ix m c i).1 = i - c := Nat.mod_eq_of_lt (by obtain ⟨a, b⟩ := h; omega)
theorem indexInInterval_injective {c i k : ℕ} (hi : InBlockInterval m c i) (hk : InBlockInterval m c k) (e : ix m c i = ix m c k) : i = k := by
  have := congrArg Fin.val e
  rw [indexInInterval_val hi, indexInInterval_val hk] at this
  obtain ⟨a, _⟩ := hi; obtain ⟨a', _⟩ := hk; omega

variable (C : Finset ℕ)
def emb (Y : Mat m R) : Mat n R := .of fun i k =>
  if h : ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k then Y (ix m h.choose i) (ix m h.choose k) else if i = k then 1 else 0
def dl (a : Fin (m + 1) → R) (i : Fin (n + 1)) : R := if h : ∃ c ∈ C, InBlockInterval m c i then a (ix m h.choose i) else 1

variable {C} (hC : DisjointIntervals n m C)
include hC
theorem emb_in (Y : Mat m R) {i k : Fin (n + 1)} {c : ℕ} (hc : c ∈ C) (hi : InBlockInterval m c i) (hk : InBlockInterval m c k) :
    emb C Y i k = Y (ix m c i) (ix m c k) := by
  have h : ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k := ⟨c, hc, hi, hk⟩
  have e := hC.disj _ h.choose_spec.1 _ hc _ h.choose_spec.2.1 hi
  rw [emb, of_apply, dif_pos h, e]
theorem dl_apply_of_mem_interval (a : Fin (m + 1) → R) {i : Fin (n + 1)} {c : ℕ} (hc : c ∈ C) (hi : InBlockInterval m c i) : dl C a i = a (ix m c i) := by
  have h : ∃ c ∈ C, InBlockInterval m c i := ⟨c, hc, hi⟩
  rw [dl, dif_pos h, hC.disj _ h.choose_spec.1 _ hc _ h.choose_spec.2 hi]
omit hC
theorem emb_out (Y : Mat m R) {i k : Fin (n + 1)} (h : ¬ ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k) :
    emb C Y i k = if i = k then 1 else 0 := by rw [emb, of_apply, dif_neg h]
theorem dl_eq_one_of_not_mem_interval (a : Fin (m + 1) → R) {i : Fin (n + 1)} (h : ¬ ∃ c ∈ C, InBlockInterval m c i) : dl C a i = 1 := by rw [dl, dif_neg h]
include hC

theorem emb_diag (Y : Mat m R) (a : Fin (m + 1) → R) (e : ∀ j, Y j j = a j) (i : Fin (n + 1)) : emb C Y i i = dl C a i := by
  by_cases h : ∃ c ∈ C, InBlockInterval m c i
  · obtain ⟨c, hc, hi⟩ := h
    rw [emb_in hC Y hc hi hi, dl_apply_of_mem_interval hC a hc hi, e]
  · rw [emb_out Y fun ⟨c, hc, hi, _⟩ => h ⟨c, hc, hi⟩, dl_eq_one_of_not_mem_interval a h, if_pos rfl]
theorem emb_one : emb (n := n) C (1 : Mat m R) = 1 := by
  ext i k
  by_cases h : ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k
  · obtain ⟨c, hc, hi, hk⟩ := h
    rw [emb_in hC _ hc hi hk, one_apply, one_apply]
    exact if_congr ⟨fun e => Fin.ext (indexInInterval_injective hi hk e), fun e => by rw [e]⟩ rfl rfl
  · rw [emb_out _ h, one_apply]

theorem emb_mul (X Y : Mat m R) : emb (n := n) C (X * Y) = emb C X * emb C Y := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases h : ∃ c ∈ C, InBlockInterval m c i
  · obtain ⟨c, hc, hi⟩ := h
    have v (a : Fin (m + 1)) : c + a.1 < n + 1 := by have := hC.le c hc; have := a.2; omega
    let e (a : Fin (m + 1)) : Fin (n + 1) := ⟨c + a.1, v a⟩
    have he (a) : InBlockInterval m c (e a) := ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ a.2) _⟩
    have hx (a) : ix m c (e a) = a := Fin.ext ((indexInInterval_val (he a)).trans (by simp [e]))
    have z (j : Fin (n + 1)) (hj : j ∉ Set.range e) : emb C X i j * emb C Y j k = 0 := by
      rw [emb_out X, if_neg, zero_mul]
      · rintro rfl
        exact hj ⟨ix m c i, Fin.ext (by have := indexInInterval_val hi; obtain ⟨a, b⟩ := hi; simp only [e]; omega)⟩
      · rintro ⟨c', hc', a, b⟩
        obtain rfl := hC.disj c' hc' c hc _ a hi
        exact hj ⟨ix m c' j, Fin.ext (by have := indexInInterval_val b; obtain ⟨a, b⟩ := b; simp only [e]; omega)⟩
    have inj : Function.Injective e := fun a a' q => Fin.ext (by simpa [e] using q)
    rw [← Fintype.sum_of_injective e inj _ _ z fun _ => rfl]
    by_cases hk : InBlockInterval m c k
    · rw [emb_in hC _ hc hi hk, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [emb_in hC X hc hi (he a), emb_in hC Y hc (he a) hk, hx]
    · have o {i' : Fin (n + 1)} (hi' : InBlockInterval m c i') : ¬ ∃ c' ∈ C, InBlockInterval m c' i' ∧ InBlockInterval m c' k := by
        rintro ⟨c', hc', a, b⟩
        exact hk (hC.disj c' hc' c hc _ a hi' ▸ b)
      have ne {i' : Fin (n + 1)} (hi' : InBlockInterval m c i') : i' ≠ k := fun q => hk (q ▸ hi')
      rw [emb_out _ (o hi), if_neg (ne hi)]
      exact (Finset.sum_eq_zero fun a _ => by rw [emb_out Y (o (he a)), if_neg (ne (he a)), mul_zero]).symm
  · have o (j : Fin (n + 1)) : ¬ ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c j := fun ⟨c, hc, hi, _⟩ => h ⟨c, hc, hi⟩
    simp only [emb_out _ (o _), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem emb_tri {u : Bool} (Y : Mat m R) (hY : Y ∈ tri m R u) : emb C Y ∈ tri n R u := by
  intro i k o
  by_cases h : ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k
  · obtain ⟨c, hc, hi, hk⟩ := h
    rw [emb_in hC Y hc hi hk]
    refine hY _ _ ?_
    have a := indexInInterval_val hi; have a' := indexInInterval_val hk
    obtain ⟨x, _⟩ := hi; obtain ⟨x', _⟩ := hk
    cases u <;> simp only [Out, Fin.lt_def, Bool.false_eq_true, if_true, if_false] at o ⊢ <;> omega
  · rw [emb_out Y h, if_neg]
    rintro rfl
    cases u <;> simp [Out] at o
omit hC

theorem emb_mem (I : Ideal R) (hC : DisjointIntervals n m C) (Y : Mat m R) (hY : ∀ a a', (Y - 1) a a' ∈ I) (i k : Fin (n + 1)) :
    (emb C Y - 1 : Mat n R) i k ∈ I := by
  by_cases h : ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k
  · obtain ⟨c, hc, hi, hk⟩ := h
    have := hY (ix m c i) (ix m c k)
    rw [Matrix.sub_apply, emb_in hC Y hc hi hk, ← congrFun₂ (emb_one (R := R) hC) i k, emb_in hC 1 hc hi hk]
    simpa only [Matrix.sub_apply] using this
  · rw [Matrix.sub_apply, emb_out Y h, one_apply, sub_self]; exact zero_mem _
theorem emb_off (I : Ideal R) (hC : DisjointIntervals n m C) (Y : Mat m R) (hY : ∀ a a', a ≠ a' → Y a a' ∈ I) {i k : Fin (n + 1)} (e : i ≠ k) :
    emb C Y i k ∈ I := by
  by_cases h : ∃ c ∈ C, InBlockInterval m c i ∧ InBlockInterval m c k
  · obtain ⟨c, hc, hi, hk⟩ := h
    rw [emb_in hC Y hc hi hk]
    exact hY _ _ fun q => e (Fin.ext (indexInInterval_injective hi hk q))
  · rw [emb_out Y h, if_neg e]; exact zero_mem _
end ArtinAllFieldsProofs.LocusBlockSection
