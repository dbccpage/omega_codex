import Nc.Tower.Grp

namespace ComputationReview.WindowWords.External

open Nc.Tower Matrix

variable {h : Nat}
private abbrev M (n : Nat) := Matrix (Fin n) (Fin n) (ZMod 2)

private theorem cross_terms (a b : M h) :
    (1 + a) * (1 + b) = (1 + b) * (1 + a) ↔ a * b = b * a := by
  have expand (u v : M h) : (1 + u) * (1 + v) = (1 + (u + v)) + u * v := by
    noncomm_ring
  rw [expand, expand, add_comm b a, add_right_inj]

private theorem meets_separates (i j : Fin (h - 1)) (meets : hi i = lo j) :
    ¬ Commute (x h i) (x h j) := by
  intro comm
  have other : hi j ≠ lo i := (lt_trans (lo_lt_hi i) (meets ▸ lo_lt_hi j)).ne'
  have eq := congrArg (fun a : U h => (a.val.val : M h)) comm.eq
  change (1 + single (lo i) (hi i) 1 : M h) * (1 + single (lo j) (hi j) 1) =
    (1 + single (lo j) (hi j) 1) * (1 + single (lo i) (hi i) 1) at eq
  have products := (cross_terms _ _).1 eq
  rw [single_mul_single_of_ne _ _ _ _ other, meets, single_mul_single_same] at products
  have entry := congrArg (fun a : M h => a (lo i) (hi j)) products
  simp at entry

theorem generators_commute_iff (i j : Fin (h - 1)) :
    Commute (x h i) (x h j) ↔ hi i ≠ lo j ∧ hi j ≠ lo i := by
  constructor
  · intro eq
    exact ⟨fun hit => meets_separates i j hit eq, fun hit => meets_separates j i hit eq.symm⟩
  · rintro ⟨forward, backward⟩
    apply Subtype.ext
    apply Subtype.ext
    apply (cross_terms _ _).2
    rw [single_mul_single_of_ne _ _ _ _ forward, single_mul_single_of_ne _ _ _ _ backward]

theorem matrix_words_commute_iff (left right : Fin (h - 1) → Prop) :
    (∀ xs ys : List (Fin (h - 1)), (∀ i ∈ xs, left i) → (∀ j ∈ ys, right j) →
      Commute (xs.map (x h)).prod (ys.map (x h)).prod) ↔
    ∀ i j, left i → right j → hi i ≠ lo j ∧ hi j ≠ lo i := by
  constructor
  · intro comm i j hi hj
    apply (generators_commute_iff i j).1
    simpa using comm [i] [j] (by simpa using hi) (by simpa using hj)
  · intro clear xs ys hx hy
    apply Commute.list_prod_left
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    apply Commute.list_prod_right
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact (generators_commute_iff i j).2 (clear i j (hx i hi) (hy j hj))

/-- Transport the whole-word test to the shifted copy of U h at any tower level.
    The labels sh cut i enumerate the cyclic generator types other than cut. -/
theorem shifted_words_commute_iff {n : Nat} [NeZero h] (h2 : 2 ≤ h) (cut : Fin h)
    (left right : Fin (h - 1) → Prop) :
    (∀ xs ys : List (Fin (h - 1)), (∀ i ∈ xs, left i) → (∀ j ∈ ys, right j) →
      Commute ((xs.map (fun i => gen (n := n) h2 (sh cut i))).prod)
        ((ys.map (fun i => gen (n := n) h2 (sh cut i))).prod)) ↔
    ∀ i j, left i → right j → hi i ≠ lo j ∧ hi j ≠ lo i := by
  let embed : U h →* G h n := th cut
  have transport (xs : List (Fin (h - 1))) :
      embed (xs.map (x h)).prod = (xs.map (fun i => gen h2 (sh cut i))).prod := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih, map_mul, embed, th_x h2]
  rw [← matrix_words_commute_iff left right]
  constructor
  · intro comm xs ys hx hy
    apply th_injective (n := n) cut
    change embed (_ * _) = embed (_ * _)
    simpa only [map_mul, transport] using (comm xs ys hx hy).eq
  · intro comm xs ys hx hy
    simpa only [Commute, SemiconjBy, map_mul, transport] using congrArg embed (comm xs ys hx hy).eq

#print axioms shifted_words_commute_iff
#print axioms generators_commute_iff
#print axioms matrix_words_commute_iff

end ComputationReview.WindowWords.External
