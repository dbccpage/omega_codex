import Mathlib

set_option autoImplicit false

namespace ArtinGaloisProofs.VertexWeightTable

def wt1 (b κ : ℕ) (e : Bool) {p : ℕ} (a : Fin p) : ℤ :=
  if e then ((a : ℤ) - b) * κ else ((b : ℤ) - a) * κ

def wt0 (b κ : ℕ) (e : Bool) {p : ℕ} (a : Fin p) : ℤ :=
  if (a : ℕ) = 0 then -((b : ℤ) * κ) else if e then ((a : ℤ) - b) * κ else ((b : ℤ) + 1 - a) * κ

lemma map_univ_eq_Icc {p b : ℕ} (hb : p = 2 * b + 1) (f : Fin p → ℤ) (hf : Function.Injective f)
    (hr : ∀ a, -(b : ℤ) ≤ f a ∧ f a ≤ b) :
    Finset.univ.val.map f = (Finset.Icc (-(b : ℤ)) b).val := by
  have h1 : Finset.univ.val.map f = (Finset.univ.map ⟨f, hf⟩).val := rfl
  rw [h1]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
    obtain ⟨a, rfl⟩ := hx
    simpa [Finset.mem_Icc] using hr a
  · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    omega

end ArtinGaloisProofs.VertexWeightTable

namespace ArtinGaloisProofs.VertexWeightTable

lemma map_weightOne_eq_Icc {p b : ℕ} (hb : p = 2 * b + 1) (κ : ℕ) (e : Bool) :
    Finset.univ.val.map (fun a : Fin p => wt1 b κ e a) = (Finset.Icc (-(b : ℤ)) b).val.map (· * (κ : ℤ)) := by
  cases e
  · have h := map_univ_eq_Icc hb (fun a : Fin p => (b : ℤ) - a)
      (fun x y h => by simp only at h; exact Fin.ext (by omega))
      (fun a => by have := a.2; constructor <;> omega)
    rw [← h, Multiset.map_map]; rfl
  · have h := map_univ_eq_Icc hb (fun a : Fin p => (a : ℤ) - b)
      (fun x y h => by simp only at h; exact Fin.ext (by omega))
      (fun a => by have := a.2; constructor <;> omega)
    rw [← h, Multiset.map_map]; rfl

lemma map_weightZero_eq_Icc {p b : ℕ} (hb : p = 2 * b + 1) (κ : ℕ) (e : Bool) :
    Finset.univ.val.map (fun a : Fin p => wt0 b κ e a) = (Finset.Icc (-(b : ℤ)) b).val.map (· * (κ : ℤ)) := by
  cases e
  · have h := map_univ_eq_Icc hb (fun a : Fin p => if (a : ℕ) = 0 then -(b : ℤ) else (b : ℤ) + 1 - a)
      (fun x y h => by
        simp only at h
        apply Fin.ext
        split_ifs at h with h1 h2 h2 <;> omega)
      (fun a => by have := a.2; split_ifs <;> constructor <;> omega)
    rw [← h, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp, wt0]
    by_cases h0 : (a : ℕ) = 0 <;> simp [h0] <;> ring
  · have h := map_univ_eq_Icc hb (fun a : Fin p => (a : ℤ) - b)
      (fun x y h => by simp only at h; exact Fin.ext (by omega))
      (fun a => by have := a.2; constructor <;> omega)
    rw [← h, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp, wt0]
    split_ifs with h0 <;> simp [h0]

lemma weightZero_of_eq_zero (b κ : ℕ) (e : Bool) {p : ℕ} (a : Fin p) (ha : (a : ℕ) = 0) : wt0 b κ e a = -((b : ℤ) * κ) := by
  simp [wt0, ha]

lemma weightOne_true_add_false (b κ : ℕ) {p : ℕ} (a : Fin p) : wt1 b κ true a + wt1 b κ false a = 0 := by
  simp [wt1] <;> ring

lemma weightZero_true_add_false (b κ : ℕ) {p : ℕ} (a : Fin p) :
    wt0 b κ true a + wt0 b κ false a = κ ∨ (wt0 b κ true a = -((b : ℤ) * κ) ∧ wt0 b κ false a = wt0 b κ true a) := by
  by_cases h : (a : ℕ) = 0
  · right; simp [wt0, h]
  · left; simp [wt0, h] <;> ring

lemma exists_weightOne_lt {p b κ : ℕ} (hκ : 0 < κ) (I : Finset (Fin p)) (h0 : 0 < I.card) (h1 : I.card < p) :
    ∃ e : Bool, ∃ a ∈ I, ∃ a' ∉ I, wt1 b κ e a' < wt1 b κ e a := by
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 h0
  have : ∃ a', a' ∉ I := by
    by_contra hc
    push_neg at hc
    have : I = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a1, ha1⟩ := this
  have hκ' : (0 : ℤ) < κ := by exact_mod_cast hκ
  by_cases hx : ∃ a ∈ I, ∃ a' ∉ I, a' < a
  · obtain ⟨a, ha, a', ha', hlt⟩ := hx
    refine ⟨true, a, ha, a', ha', ?_⟩
    simp only [wt1, if_true]
    have : (a' : ℤ) < a := by exact_mod_cast hlt
    nlinarith
  · push_neg at hx
    refine ⟨false, a0, ha0, a1, ha1, ?_⟩
    have hle := hx a0 ha0 a1 ha1
    have hne : a0 ≠ a1 := fun h => ha1 (h ▸ ha0)
    have hlt : (a0 : ℤ) < a1 := by
      have : (a0 : ℕ) < a1 := lt_of_le_of_ne (by exact_mod_cast hle) (fun h => hne (Fin.ext h))
      exact_mod_cast this
    simp only [wt1]
    simp only [Bool.false_eq_true, if_false]
    nlinarith

lemma exists_weightZero_lt {p b κ : ℕ} (hb : p = 2 * b + 1) (hb1 : 1 ≤ b) (hκ : 0 < κ) (I : Finset (Fin p)) (h0 : 1 < I.card)
    (h1 : I.card < p) :
    ∃ e : Bool, ∃ a ∈ I, ∃ a' ∉ I, wt0 b κ e a' < wt0 b κ e a := by
  have : ∃ a', a' ∉ I := by
    by_contra hc
    push_neg at hc
    have : I = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a1, ha1⟩ := this
  have hκ' : (0 : ℤ) < κ := by exact_mod_cast hκ
  have w0 : ∀ a : Fin p, wt0 b κ true a = ((a : ℤ) - b) * κ := by
    intro a; simp only [wt0, if_true]; split_ifs with h <;> simp [h]
  by_cases hx : ∃ a ∈ I, ∃ a' ∉ I, a' < a
  · obtain ⟨a, ha, a', ha', hlt⟩ := hx
    refine ⟨true, a, ha, a', ha', ?_⟩
    rw [w0, w0]
    have : (a' : ℤ) < a := by exact_mod_cast hlt
    nlinarith
  · push_neg at hx
    have h1p : 1 < p := by omega
    let one : Fin p := ⟨1, h1p⟩
    have hone : one ∈ I := by
      by_contra hc
      have hsub : I ⊆ {⟨0, by omega⟩} := by
        intro a ha
        have := hx a ha one hc
        simp only [Finset.mem_singleton]
        apply Fin.ext
        have h' : (a : ℕ) ≤ 1 := this
        have hne : (a : ℕ) ≠ 1 := fun h => hc (by have : a = one := Fin.ext h; exact this ▸ ha)
        show (a : ℕ) = 0
        omega
      have := Finset.card_le_card hsub
      simp at this
      omega
    refine ⟨false, one, hone, a1, ha1, ?_⟩
    have hne : a1 ≠ one := fun h => ha1 (h ▸ hone)
    have hne' : (a1 : ℕ) ≠ 1 := fun h => hne (Fin.ext h)
    simp only [wt0, one, Bool.false_eq_true, if_false, one_ne_zero]
    push_cast
    split_ifs with h
    · nlinarith
    · have : (2 : ℤ) ≤ a1 := by omega
      nlinarith

end ArtinGaloisProofs.VertexWeightTable
