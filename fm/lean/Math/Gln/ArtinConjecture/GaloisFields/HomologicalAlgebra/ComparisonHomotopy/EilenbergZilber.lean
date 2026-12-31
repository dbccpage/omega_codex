import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComparisonHomotopy
set_option autoImplicit false
open Finset
noncomputable section
namespace ArtinGaloisProofs.ComparisonHomotopy
open ArtinGalois.GaussianPrismHomotopy

theorem card_filter_lt_le_of_mem_powersetCard {p p' : ℕ} {A : Finset ℕ} (hA : A ∈ Finset.powersetCard p (Finset.range (p + p'))) {n : ℕ}
    (hn : n < p + p' + 1) : (A.filter (· < n)).card ≤ p ∧ n - (A.filter (· < n)).card ≤ p' := by
  rw [Finset.mem_powersetCard] at hA
  obtain ⟨hAs, hAc⟩ := hA
  refine ⟨hAc ▸ Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  have hsub : Finset.range n ⊆ A.filter (· < n) ∪ (Finset.range (p + p') \ A) := by
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h : m ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A.filter (· < n)) (Finset.range (p + p') \ A)
  have h3 : (Finset.range (p + p') \ A).card = p' := by
    rw [Finset.card_sdiff_of_subset hAs, Finset.card_range, hAc]; omega
  rw [Finset.card_range] at h1
  omega

theorem shuffleSum_congr {V : Type} (p p' : ℕ) (C C' : (ℕ → V × V) → ℂ) (x' x : ℕ → V) (Q1 Q2 : V → Prop)
    (hx' : ∀ n ≤ p, Q1 (x' n)) (hx : ∀ n ≤ p', Q2 (x n))
    (h : ∀ w : ℕ → V × V, (∀ n < p + p' + 1, Q1 (w n).1 ∧ Q2 (w n).2) → C w = C' w) :
    shN p p' C x' x = shN p p' C' x' x := by
  unfold shN
  refine Finset.sum_congr rfl fun A hA => ?_
  congr 1
  apply h
  intro n hn
  obtain ⟨h1, h2⟩ := card_filter_lt_le_of_mem_powersetCard hA hn
  exact ⟨hx' _ h1, hx _ h2⟩

theorem shuffleSum_congr_vertices {V : Type} (p p' : ℕ) (C : (ℕ → V × V) → ℂ)
    (hC : ∀ w w' : ℕ → V × V, (∀ n < p + p' + 1, w n = w' n) → C w = C w') (x' x y' y : ℕ → V)
    (hx' : ∀ n ≤ p, x' n = y' n) (hx : ∀ n ≤ p', x n = y n) :
    shN p p' C x' x = shN p p' C y' y := by
  unfold shN
  refine Finset.sum_congr rfl fun A hA => ?_
  congr 1
  apply hC
  intro n hn
  obtain ⟨h1, h2⟩ := card_filter_lt_le_of_mem_powersetCard hA hn
  simp only [hx' _ h1, hx _ h2]

theorem shuffleSum_sum_mul {V : Type} {σ : Type} (F : Finset σ) (p p' : ℕ) (c : σ → ℂ) (D : σ → (ℕ → V × V) → ℂ)
    (x' x : ℕ → V) : shN p p' (fun w => ∑ s ∈ F, c s * D s w) x' x = ∑ s ∈ F, c s * shN p p' (D s) x' x := by
  unfold shN
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun s _ => ?_
  ring

def extendByZero₂ {V : Type} [Zero V] {n : ℕ} (y : Fin n → V) (i : ℕ) : V := if h : i < n then y ⟨i, h⟩ else 0

theorem succAbove_val {n : ℕ} (k : Fin (n + 1)) (j : Fin n) : ((k.succAbove j : Fin (n + 1)) : ℕ) = sk k j := by
  unfold sk
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega)]; rfl

theorem extendByZero_comp_skip {V : Type} [Zero V] {n : ℕ} (y : Fin (n + 1) → V) (k : Fin (n + 1)) :
    extendByZero₂ y ∘ sk k = extendByZero₂ (y ∘ k.succAbove) := by
  funext i
  simp only [Function.comp, extendByZero₂]
  have hk := k.isLt
  by_cases hi : i < n
  · have h1 : sk k i < n + 1 := by unfold sk; split_ifs <;> omega
    rw [dif_pos h1, dif_pos hi]
    congr 1
    apply Fin.ext
    rw [succAbove_val]
  · have h1 : ¬ sk k i < n + 1 := by unfold sk; split_ifs <;> omega
    rw [dif_neg h1, dif_neg hi]

theorem extendByZero_map {V : Type} [Zero V] {n : ℕ} (f : V → V) (hf : f 0 = 0) (y : Fin n → V) :
    extendByZero₂ (fun i => f (y i)) = fun m => f (extendByZero₂ y m) := by
  funext m
  unfold extendByZero₂
  split_ifs
  · rfl
  · exact hf.symm

theorem prismVertices_map {V : Type} (f : V → V) (i : ℕ) (x y : ℕ → V) :
    pr i (fun n => f (x n)) (fun n => f (y n)) = fun n => f (pr i x y n) := by
  funext n
  unfold pr
  split_ifs <;> rfl

theorem shuffle_boundary_left_of_pos (hEZ : EilenbergZilberShuffle) {V : Type} (S : Set V) (m m' : ℕ) (hm' : 0 < m') (C : (ℕ → V × V) → ℂ)
    (hC : Coc S (m + m' + 1) C) (W x : ℕ → V) (hW : ∀ n ≤ m + 1, W n ∈ S) (hx : ∀ n ≤ m', x n ∈ S) :
    ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j * shN m m' C (W ∘ sk j) x =
      (-1) ^ m * ∑ k ∈ Finset.range (m' + 1), (-1) ^ k * shN (m + 1) (m' - 1) C W (x ∘ sk k) := by
  obtain ⟨p', rfl⟩ : ∃ p', m' = p' + 1 := ⟨m' - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hC' : Coc S (m + p' + 2) C := by rw [show m + p' + 2 = m + (p' + 1) + 1 by omega]; exact hC
  exact (hEZ V S m p' C W x).1 hC' hW hx

theorem shuffle_boundary_right_of_pos (hEZ : EilenbergZilberShuffle) {V : Type} (S : Set V) (m m' : ℕ) (hm : 0 < m) (C : (ℕ → V × V) → ℂ)
    (hC : Coc S (m + m' + 1) C) (Y W : ℕ → V) (hY : ∀ n ≤ m, Y n ∈ S) (hW : ∀ n ≤ m' + 1, W n ∈ S) :
    ∑ k ∈ Finset.range (m' + 2), (-1 : ℂ) ^ k * shN m m' C Y (W ∘ sk k) =
      (-1) ^ (m - 1) * ∑ j ∈ Finset.range (m + 1), (-1) ^ j * shN (m - 1) (m' + 1) C (Y ∘ sk j) W := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hC' : Coc S (p + m' + 2) C := by rw [show p + m' + 2 = p + 1 + m' + 1 by omega]; exact hC
  have h := (hEZ V S p m' C Y W).1 hC' hY hW
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem shuffle_boundary_left_eq_zero (hEZ : EilenbergZilberShuffle) {V : Type} (S : Set V) (m m' : ℕ) (hm' : m' = 0) (C : (ℕ → V × V) → ℂ)
    (hC : Coc S (m + m' + 1) C) (W x : ℕ → V) (hW : ∀ n ≤ m + 1, W n ∈ S) (hx : x 0 ∈ S) :
    ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j * shN m m' C (W ∘ sk j) x = 0 := by
  subst hm'
  have e : ∀ j, shN m 0 C (W ∘ sk j) x = shN m 0 C (W ∘ sk j) (fun _ => x 0) := fun j =>
    shuffleSum_congr_vertices m 0 C hC.1 _ _ _ _ (fun _ _ => rfl) (fun n hn => by rw [Nat.le_zero.1 hn])
  simp only [e]
  exact ((hEZ V S m 0 C W (fun _ => x 0)).2 hC hW (fun _ _ => hx)).1

theorem shuffle_boundary_right_eq_zero (hEZ : EilenbergZilberShuffle) {V : Type} (S : Set V) (m m' : ℕ) (hm : m = 0) (C : (ℕ → V × V) → ℂ)
    (hC : Coc S (m + m' + 1) C) (Y W : ℕ → V) (hY : Y 0 ∈ S) (hW : ∀ n ≤ m' + 1, W n ∈ S) :
    ∑ k ∈ Finset.range (m' + 2), (-1 : ℂ) ^ k * shN m m' C Y (W ∘ sk k) = 0 := by
  subst hm
  have e : ∀ k, shN 0 m' C Y (W ∘ sk k) = shN 0 m' C (fun _ => Y 0) (W ∘ sk k) := fun k =>
    shuffleSum_congr_vertices 0 m' C hC.1 _ _ _ _ (fun n hn => by rw [Nat.le_zero.1 hn]) (fun _ _ => rfl)
  simp only [e]
  have hC' : Coc S (m' + 1) C := by rw [show m' + 1 = 0 + m' + 1 by omega]; exact hC
  exact ((hEZ V S m' 0 C W (fun _ => Y 0)).2 hC' hW (fun _ _ => hY)).2

end ArtinGaloisProofs.ComparisonHomotopy
