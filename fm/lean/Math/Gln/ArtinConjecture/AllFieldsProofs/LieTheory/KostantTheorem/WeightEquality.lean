import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightEqualityStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantWeightEquality
open ArtinAllFieldsProofs.P3_11.KosA

lemma rho_sum {n : ℕ} (k : Fin n) :
    ((n - 1 - (k : ℕ) : ℕ) : ℤ) = ∑ l : Fin n, if k < l then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]

lemma sum_mul_rho {n : ℕ} (f : Fin n → ℤ) :
    ∑ k, f k * ((n - 1 - (k : ℕ) : ℕ) : ℤ) = ∑ k, ∑ l, if k < l then f k else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rho_sum, Finset.mul_sum]
  simp [mul_ite]

def pairMax {n : ℕ} (f : Fin n → ℤ) : ℤ := ∑ k, ∑ l, if k < l then max (f k) (f l) else 0

lemma two_pairMax {n : ℕ} (f : Fin n → ℤ) :
    2 * pairMax f + ∑ k, f k = ∑ k, ∑ l, max (f k) (f l) := by
  have hswap : pairMax f = ∑ k, ∑ l, if l < k then max (f k) (f l) else 0 := by
    rw [pairMax, Finset.sum_comm]
    simp [max_comm]
  have hdiag : ∑ k, f k = ∑ k, ∑ l, if k = l then max (f k) (f l) else 0 := by
    simp
  rw [two_mul]
  nth_rewrite 2 [hswap]
  rw [hdiag, pairMax, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy k l with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

lemma pairMax_sorted {n : ℕ} (f : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hs : Antitone (f ∘ σ)) :
    pairMax f = ∑ k, f (σ k) * ((n - 1 - (k : ℕ) : ℕ) : ℤ) := by
  have h1 := two_pairMax f
  have h2 := two_pairMax (f ∘ σ)
  have e1 : ∑ k, (f ∘ σ) k = ∑ k, f k := Equiv.sum_comp σ f
  have e2 : ∑ k, ∑ l, max ((f ∘ σ) k) ((f ∘ σ) l) = ∑ k, ∑ l, max (f k) (f l) := by
    rw [← Equiv.sum_comp σ (fun k => ∑ l, max (f k) (f l))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Equiv.sum_comp σ (fun l => max (f (σ k)) (f l))
  have h3 : pairMax f = pairMax (f ∘ σ) := by linarith
  rw [h3, sum_mul_rho (fun k => f (σ k)), pairMax]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · exact max_eq_left (hs h.le)
  · rfl

lemma cross_le {a b : ℕ} (f : Fin (a + b) → ℤ) :
    ∑ k, f k * ((a + b - 1 - (k : ℕ) : ℕ) : ℤ) +
      ∑ x : Fin a, ∑ y : Fin b, max 0 (f (Fin.natAdd a y) - f (Fin.castAdd b x)) ≤ pairMax f := by
  let g : Fin (a + b) → Fin (a + b) → ℤ := fun k l => if k < l then max (f k) (f l) - f k else 0
  have hg : ∀ k l, 0 ≤ g k l := by
    intro k l
    simp only [g]
    split_ifs
    · exact sub_nonneg.2 (le_max_left _ _)
    · exact le_rfl
  have hD : pairMax f = ∑ k, f k * ((a + b - 1 - (k : ℕ) : ℕ) : ℤ) + ∑ k, ∑ l, g k l := by
    rw [sum_mul_rho, pairMax, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [g]
    split_ifs <;> ring
  have hc : ∀ (x : Fin a) (y : Fin b), max 0 (f (Fin.natAdd a y) - f (Fin.castAdd b x)) =
      g (Fin.castAdd b x) (Fin.natAdd a y) := by
    intro x y
    have h : Fin.castAdd b x < Fin.natAdd a y := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp only [g, if_pos h]
    omega
  have h1 : ∑ x : Fin a, ∑ y : Fin b, g (Fin.castAdd b x) (Fin.natAdd a y) ≤ ∑ k, ∑ l, g k l := by
    rw [Fin.sum_univ_add]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun l _ => hg _ _))
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => hg _ _)
  simp only [hc]
  linarith

lemma card_cast_mul {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℤ) :
    c * ((Finset.univ.filter p).card : ℤ) = ∑ i, if p i then c else 0 := by
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  simp [mul_ite]

lemma inner_nu {a b : ℕ} (f μ ν : Fin (a + b) → ℤ) (A : Finset (Fin a × Fin b))
    (hx : ∀ x, μ (Fin.castAdd b x) = ν (Fin.castAdd b x) - ((Finset.univ.filter fun y => (x, y) ∈ A).card : ℤ))
    (hy : ∀ y, μ (Fin.natAdd a y) = ν (Fin.natAdd a y) + ((Finset.univ.filter fun x => (x, y) ∈ A).card : ℤ)) :
    ∑ k, f k * ν k = ∑ k, f k * μ k -
      ∑ x : Fin a, ∑ y : Fin b, if (x, y) ∈ A then f (Fin.natAdd a y) - f (Fin.castAdd b x) else 0 := by
  have e1 : ∀ x : Fin a, f (Fin.castAdd b x) * μ (Fin.castAdd b x) = f (Fin.castAdd b x) * ν (Fin.castAdd b x) -
      ∑ y : Fin b, if (x, y) ∈ A then f (Fin.castAdd b x) else 0 := by
    intro x
    rw [hx x, mul_sub, card_cast_mul]
  have e2 : ∀ y : Fin b, f (Fin.natAdd a y) * μ (Fin.natAdd a y) = f (Fin.natAdd a y) * ν (Fin.natAdd a y) +
      ∑ x : Fin a, if (x, y) ∈ A then f (Fin.natAdd a y) else 0 := by
    intro y
    rw [hy y, mul_add, card_cast_mul]
  have e3 : (∑ x : Fin a, ∑ y : Fin b, if (x, y) ∈ A then f (Fin.natAdd a y) - f (Fin.castAdd b x) else 0) =
      (∑ y : Fin b, ∑ x : Fin a, if (x, y) ∈ A then f (Fin.natAdd a y) else 0) -
        ∑ x : Fin a, ∑ y : Fin b, if (x, y) ∈ A then f (Fin.castAdd b x) else 0 := by
    rw [Finset.sum_comm (γ := Fin b), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [e3, Fin.sum_univ_add, Fin.sum_univ_add, Finset.sum_congr rfl (fun x _ => e1 x),
    Finset.sum_congr rfl (fun y _ => e2 y), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end ArtinAllFieldsLemmas.KostantWeightEquality

open ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsLemmas.KostantWeightEquality in
theorem ArtinAllFieldsProofs.P3_11.kosFin_holds : ArtinAllFieldsProofs.P3_11.KosFin := by
  unfold ArtinAllFieldsProofs.P3_11.KosFin
  intro a b lam μ ν A hlam hhull hx hy hnorm
  obtain ⟨σ, hs⟩ : ∃ σ : Equiv.Perm (Fin (a + b)), Antitone (rs μ ∘ σ) := by
    refine ⟨Tuple.sort (fun k => -rs μ k), fun i j h => ?_⟩
    exact neg_le_neg_iff.1 (Tuple.monotone_sort (fun k => -rs μ k) h)
  have hN := hhull (rs μ) σ hs
  have hi := inner_nu (rs μ) μ ν A hx hy
  have hsq : ∑ k, rs μ k ^ 2 =
      ∑ k, rs μ k * μ k + ∑ k, rs μ k * ((a + b - 1 - (k : ℕ) : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, sq]
    rfl
  have hR : ∑ k, rs μ (σ k) * rs lam k =
      ∑ k, rs μ (σ k) * lam k + ∑ k, rs μ (σ k) * ((a + b - 1 - (k : ℕ) : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add]
    rfl
  rw [← pairMax_sorted (rs μ) σ hs] at hR
  have hc := cross_le (rs μ)
  have hterm : ∀ (x : Fin a) (y : Fin b),
      (if (x, y) ∈ A then rs μ (Fin.natAdd a y) - rs μ (Fin.castAdd b x) else 0) ≤
        max 0 (rs μ (Fin.natAdd a y) - rs μ (Fin.castAdd b x)) := by
    intro x y
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hAP := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b))) fun y _ => hterm x y
  have hperm : ∑ k, rs μ (σ k) ^ 2 = ∑ k, rs μ k ^ 2 := Equiv.sum_comp σ (fun k => rs μ k ^ 2)
  have hexp : ∑ k, (rs μ (σ k) - rs lam k) ^ 2 =
      ∑ k, rs μ (σ k) ^ 2 - 2 * ∑ k, rs μ (σ k) * rs lam k + ∑ k, rs lam k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h0 : ∑ k, (rs μ (σ k) - rs lam k) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have heq : ∀ k, rs μ (σ k) = rs lam k := fun k =>
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 k (Finset.mem_univ k)))
  have hanti : StrictAnti (rs lam) := by
    intro i j h
    have h1 := hlam h.le
    have h2 : (i : ℕ) < (j : ℕ) := h
    have h3 := j.isLt
    simp only [rs]
    omega
  have hinj : Function.Injective (rs μ) := by
    intro i j h
    have h' : rs lam (σ.symm i) = rs lam (σ.symm j) := by
      rw [← heq, ← heq]; simpa using h
    exact σ.symm.injective (hanti.injective h')
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ => heq k
  · have hRsq : ∑ k, rs μ (σ k) * rs lam k = ∑ k, rs lam k ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [heq, sq]
    have hge := le_antisymm hAP (by linarith)
    have hall : ∀ (x : Fin a) (y : Fin b),
        (if (x, y) ∈ A then rs μ (Fin.natAdd a y) - rs μ (Fin.castAdd b x) else 0) =
          max 0 (rs μ (Fin.natAdd a y) - rs μ (Fin.castAdd b x)) := fun x y =>
      (Finset.sum_eq_sum_iff_of_le fun y _ => hterm x y).1
        ((Finset.sum_eq_sum_iff_of_le fun x _ => Finset.sum_le_sum fun y _ => hterm x y).1 hge x
          (Finset.mem_univ x)) y (Finset.mem_univ y)
    ext ⟨x, y⟩
    have hne : rs μ (Fin.natAdd a y) ≠ rs μ (Fin.castAdd b x) := by
      intro h
      have h' := congrArg Fin.val (hinj h)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
      omega
    have h := hall x y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : (x, y) ∈ A
    · simp only [hm, if_true] at h
      simp only [hm, true_iff]
      omega
    · simp only [hm, if_false] at h
      simp only [hm, false_iff]
      omega
