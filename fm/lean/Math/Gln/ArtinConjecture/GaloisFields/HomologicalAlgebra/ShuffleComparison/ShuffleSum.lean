import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMapDefs
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open Finset

def sh : ℕ ↪ ℕ := ⟨fun i => i + 1, fun i j => by simp⟩

def sgn (R S : Finset ℕ) : ℤ := (-1) ^ ((R \ S) ×ˢ S |>.filter fun q => q.1 < q.2).card

def path {I I' : Type} (s : List I) (t : List I') (d : I) (d' : I') (k : ℕ) (S : Finset ℕ) : List (I × I') :=
  List.ofFn fun p : Fin (k + 1) => (s.getD (S.filter (· < p.val)).card d, t.getD (p.val - (S.filter (· < p.val)).card) d')

theorem card_lt_le (S : Finset ℕ) (p : ℕ) : (S.filter (· < p)).card ≤ p := by
  calc (S.filter (· < p)).card ≤ (range p).card := by
        apply card_le_card; intro a ha; simp at ha ⊢; exact ha.2
    _ = p := card_range p

theorem filter_map_sh (S : Finset ℕ) (p : ℕ) : ((S.map sh).filter (· < p + 1)).card = (S.filter (· < p)).card := by
  rw [filter_map, card_map]
  congr 1
  apply Finset.filter_congr
  intro a _
  show a + 1 < p + 1 ↔ a < p
  omega

theorem card_filter_lt_insert_zero_map_shift (S : Finset ℕ) (p : ℕ) :
    ((insert 0 (S.map sh)).filter (· < p + 1)).card = (S.filter (· < p)).card + 1 := by
  rw [filter_insert, if_pos (Nat.succ_pos p), card_insert_of_notMem, filter_map_sh]
  simp [sh]

theorem path_cons_insert_zero_map_shift {I I' : Type} (x : I) (s : List I) (y : I') (t : List I') (d : I) (d' : I') (k : ℕ) (S : Finset ℕ) :
    path (x :: s) (y :: t) d d' (k + 1) (insert 0 (S.map sh)) = (x, y) :: path s (y :: t) d d' k S := by
  unfold path
  rw [List.ofFn_succ]
  congr 1
  · simp
  · refine congrArg List.ofFn (funext fun p => ?_)
    simp only [Fin.val_succ]
    rw [card_filter_lt_insert_zero_map_shift]
    simp

theorem path_sh {I I' : Type} (x : I) (s : List I) (y : I') (t : List I') (d : I) (d' : I') (k : ℕ) (S : Finset ℕ) :
    path (x :: s) (y :: t) d d' (k + 1) (S.map sh) = (x, y) :: path (x :: s) t d d' k S := by
  unfold path
  rw [List.ofFn_succ]
  congr 1
  · simp [sh]
  · refine congrArg List.ofFn (funext fun p => ?_)
    simp only [Fin.val_succ]
    rw [filter_map_sh]
    have := card_lt_le S p.val
    have h : p.val + 1 - (S.filter (· < p.val)).card = (p.val - (S.filter (· < p.val)).card) + 1 := by omega
    rw [h]
    simp


theorem card_pairs (R S : Finset ℕ) : ((R \ S) ×ˢ S |>.filter fun q => q.1 < q.2).card =
    ∑ b ∈ S, ((R \ S).filter (· < b)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  rw [card_eq_sum_ones, sum_filter]

theorem range_succ_sh (k : ℕ) : range (k + 1) = insert 0 ((range k).map sh) := range_add_one' k

theorem zero_notMem_sh (T : Finset ℕ) : (0 : ℕ) ∉ T.map sh := by simp [sh]

theorem sgn_insert_zero_map_shift (k : ℕ) (S : Finset ℕ) :
    sgn (range (k + 1)) (insert 0 (S.map sh)) = sgn (range k) S := by
  unfold sgn
  rw [card_pairs, card_pairs, sum_insert (zero_notMem_sh S), sum_map]
  have h0 : ((range (k + 1) \ insert 0 (S.map sh)).filter (· < 0)).card = 0 := by simp
  rw [h0, zero_add]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have : range (k + 1) \ insert 0 (S.map sh) = (range k \ S).map sh := by
    rw [range_succ_sh, insert_sdiff_insert, Finset.map_sdiff]
    exact sdiff_insert_of_notMem (by simp [sh]) _
  rw [this]
  exact filter_map_sh _ b

theorem sgn_sh (k : ℕ) (S : Finset ℕ) :
    sgn (range (k + 1)) (S.map sh) = (-1) ^ S.card * sgn (range k) S := by
  unfold sgn
  rw [card_pairs, card_pairs, sum_map, ← pow_add]
  congr 1
  have : range (k + 1) \ S.map sh = insert 0 ((range k \ S).map sh) := by
    rw [range_succ_sh, insert_sdiff_of_notMem _ (zero_notMem_sh S), Finset.map_sdiff]
  simp_rw [this]
  have h : ∀ b ∈ S, ((insert 0 ((range k \ S).map sh)).filter (· < sh b)).card = ((range k \ S).filter (· < b)).card + 1 :=
    fun b _ => card_filter_lt_insert_zero_map_shift _ b
  rw [sum_congr rfl h, sum_add_distrib, sum_const, smul_eq_mul, mul_one, add_comm]

theorem sum_split {A : Type} [AddCommMonoid A] (k m : ℕ) (f : Finset ℕ → A) :
    ∑ S ∈ powersetCard (m + 1) (range (k + 1)), f S =
      ∑ S ∈ powersetCard (m + 1) (range k), f (S.map sh) + ∑ S ∈ powersetCard m (range k), f (insert 0 (S.map sh)) := by
  have no0 : ∀ j (S : Finset ℕ), S ∈ powersetCard j ((range k).map sh) → (0 : ℕ) ∉ S := by
    intro j S hS h0
    have := (mem_powersetCard.mp hS).1 h0
    exact zero_notMem_sh _ this
  have hdisj : Disjoint (powersetCard (m + 1) ((range k).map sh)) ((powersetCard m ((range k).map sh)).image (insert 0)) := by
    rw [disjoint_left]
    intro S hS hS'
    obtain ⟨T, -, rfl⟩ := mem_image.mp hS'
    exact no0 _ _ hS (mem_insert_self 0 T)
  have hinj : Set.InjOn (insert 0) (powersetCard m ((range k).map sh) : Set (Finset ℕ)) := by
    intro S hS T hT h
    have h0S := no0 _ _ hS
    have h0T := no0 _ _ hT
    ext x
    by_cases hx : x = 0
    · subst hx; simp [h0S, h0T]
    · have := congrArg (x ∈ ·) h
      simpa [hx] using this
  rw [range_succ_sh, powersetCard_succ_insert (zero_notMem_sh _), sum_union hdisj, sum_image hinj, powersetCard_map,
    powersetCard_map, sum_map, sum_map]
  rfl

theorem sum_zero' {A : Type} [AddCommMonoid A] (k : ℕ) (f : Finset ℕ → A) :
    ∑ S ∈ powersetCard 0 (range (k + 1)), f S = ∑ S ∈ powersetCard 0 (range k), f (S.map sh) := by
  simp

theorem eilenbergZilber_eq_shuffle_sum {A I I' : Type} [AddCommGroup A] (d : I) (d' : I') : ∀ (k m n : ℕ) (c : List (I × I') → A) (s : List I)
    (t : List I'), m + n = k → s.length = m + 1 → t.length = n + 1 →
    ArtinSoluble.L.Op.ez c s t = ∑ S ∈ powersetCard m (range k), sgn (range k) S • c (path s t d d' k S) := by
  intro k
  induction k with
  | zero =>
    intro m n c s t hk hs ht
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    match s, t, hs, ht with
    | [x], [y], _, _ =>
      simp [ArtinSoluble.L.Op.ez, sgn, path]
  | succ k ih =>
    intro m n c s t hk hs ht
    match s, t, hs, ht with
    | x :: s₀, y :: t₀, hs, ht =>
      simp only [List.length_cons, add_left_inj] at hs ht
      rw [ArtinSoluble.L.Op.ez]
      have hne : ¬ (s₀.isEmpty = true ∧ t₀.isEmpty = true) := by
        rintro ⟨h1, h2⟩
        simp only [List.isEmpty_iff] at h1 h2
        subst h1 h2
        simp at hs ht; omega
      rw [if_neg hne, zero_add]
      set c₁ : List (I × I') → A := fun r => c ((x, y) :: r) with hc₁
      have G1 : ∑ S ∈ powersetCard m (range k), sgn (range (k + 1)) (S.map sh) • c (path (x :: s₀) (y :: t₀) d d' (k + 1) (S.map sh))
          = (-1 : ℤ) ^ m • ∑ S ∈ powersetCard m (range k), sgn (range k) S • c₁ (path (x :: s₀) t₀ d d' k S) := by
        rw [smul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [sgn_sh, path_sh, (mem_powersetCard.mp hS).2, mul_smul]
      have T3 : (-1 : ℤ) ^ s₀.length • ArtinSoluble.L.Op.ez c₁ (x :: s₀) t₀ =
          (-1 : ℤ) ^ m • ∑ S ∈ powersetCard m (range k), sgn (range k) S • c₁ (path (x :: s₀) t₀ d d' k S) := by
        rw [hs]
        cases n with
        | zero =>
          match t₀, ht with
          | [], _ =>
            have : powersetCard m (range k) = ∅ := powersetCard_eq_empty.mpr (by simp; omega)
            rw [this, sum_empty]
            simp [ArtinSoluble.L.Op.ez]
        | succ n' =>
          rw [ih m n' c₁ (x :: s₀) t₀ (by omega) (by simp [hs]) ht]
      cases m with
      | zero =>
        match s₀, hs with
        | [], _ =>
          have e2 : ArtinSoluble.L.Op.ez c₁ [] (y :: t₀) = 0 := by simp [ArtinSoluble.L.Op.ez]
          rw [e2, zero_add, T3, sum_zero', ← G1]
      | succ m' =>
        have G2 : ∑ S ∈ powersetCard m' (range k), sgn (range (k + 1)) (insert 0 (S.map sh)) •
            c (path (x :: s₀) (y :: t₀) d d' (k + 1) (insert 0 (S.map sh)))
            = ∑ S ∈ powersetCard m' (range k), sgn (range k) S • c₁ (path s₀ (y :: t₀) d d' k S) := by
          refine sum_congr rfl fun S _ => ?_
          rw [sgn_insert_zero_map_shift, path_cons_insert_zero_map_shift]
        rw [T3, sum_split, G1, G2, ih m' n c₁ s₀ (y :: t₀) (by omega) hs (by simp [ht]), add_comm]

end ArtinGaloisProofs.LabelCocycleComparison
