import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankPatternExistence
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] (y : bT D c →+* L)

theorem at_ext {f g : bT D c} (h : ∀ n, f.at n = g.at n) : f = g := funext h
theorem ind_at (A : Set ℕ) (n : ℕ) : (ind (D := D) (c := c) A).at n = if n ∈ A then 1 else 0 := rfl
theorem at_mul (f g : bT D c) (n : ℕ) : (f * g).at n = f.at n * g.at n := rfl
theorem at_add (f g : bT D c) (n : ℕ) : (f + g).at n = f.at n + g.at n := rfl

theorem ind_univ : ind (D := D) (c := c) Set.univ = 1 := at_ext fun n => if_pos (Set.mem_univ n)

theorem ind_inter (A A' : Set ℕ) : ind (D := D) (c := c) (A ∩ A') = ind A * ind A' := at_ext fun n => by
  rw [at_mul, ind_at, ind_at, ind_at]
  by_cases hn : n ∈ A <;> by_cases hn' : n ∈ A' <;> simp [hn, hn']

theorem ind_zero_or_one (A : Set ℕ) : y (ind A) = 0 ∨ y (ind A) = 1 := by
  have h : IsIdempotentElem (ind (D := D) (c := c) A) := by
    show ind A * ind A = ind A
    rw [← ind_inter, Set.inter_self]
  exact IsIdempotentElem.iff_eq_zero_or_one.1 (h.map y)

theorem exists_val (f : ℕ → ℕ) {R : ℕ} (hR : ∀ n, f n ≤ R) : ∃ r, y (ind {n | f n = r}) = 1 := by
  by_contra h
  push Not at h
  have z : ∀ k, y (ind {n | f n < k}) = 0 := by
    intro k
    induction k with
    | zero =>
      rw [show ind (D := D) (c := c) {n | f n < 0} = 0 from
        at_ext fun n => (if_neg (show n ∉ {n | f n < 0} from Nat.not_lt_zero _)), map_zero]
    | succ k ih =>
      rw [show ind (D := D) (c := c) {n | f n < k + 1} = ind {n | f n < k} + ind {n | f n = k} from
        at_ext fun n => by
          rw [at_add, ind_at, ind_at, ind_at]
          simp only [Set.mem_ofPred_eq]
          rcases lt_trichotomy (f n) k with h1 | h1 | h1
          · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
          · rw [if_pos (by omega), if_neg (by omega), if_pos h1, zero_add]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero],
        map_add, ih, zero_add]
      exact (ind_zero_or_one y _).resolve_right (h k)
  have h1 := z (R + 1)
  rw [show ({n | f n < R + 1} : Set ℕ) = Set.univ from Set.eq_univ_of_forall fun n => Nat.lt_succ_of_le (hR n),
    ind_univ, map_one] at h1
  exact one_ne_zero h1

theorem exists_rank_pattern (rk : ℕ → ℕ → ℕ) (R : ℕ → ℕ) (hR : ∀ n i, rk n i ≤ R i) :
    ∀ k, ∃ r : ℕ → ℕ, (∀ i, k ≤ i → r i = 0) ∧ y (ind {n | ∀ i, i < k → rk n i = r i}) = 1
  | 0 => ⟨fun _ => 0, fun _ _ => rfl, by
      rw [show ({n | ∀ i, i < 0 → rk n i = 0} : Set ℕ) = Set.univ from
        Set.eq_univ_of_forall fun n i hi => absurd hi (Nat.not_lt_zero i), ind_univ, map_one]⟩
  | k + 1 => by
      obtain ⟨r, hr0, hr⟩ := exists_rank_pattern rk R hR k
      obtain ⟨v, hv⟩ := exists_val y (fun n => rk n k) (fun n => hR n k)
      refine ⟨fun i => if i = k then v else r i, fun i hi => ?_, ?_⟩
      · simp only [if_neg (show i ≠ k by omega)]
        exact hr0 i (by omega)
      · rw [show ({n | ∀ i, i < k + 1 → rk n i = if i = k then v else r i} : Set ℕ) =
          {n | ∀ i, i < k → rk n i = r i} ∩ {n | rk n k = v} from ?_, ind_inter, map_mul, hr, hv, one_mul]
        ext n
        refine ⟨fun h => ⟨fun i hi => ?_, ?_⟩, fun h i hi => ?_⟩
        · have := h i (by omega)
          rwa [if_neg (show i ≠ k by omega)] at this
        · simpa using h k (by omega)
        · by_cases hk : i = k
          · rw [if_pos hk, hk]
            exact h.2
          · rw [if_neg hk]
            exact h.1 i (by omega)

end ArtinGaloisProofs.RankPatternExistence

theorem ArtinGalois.Fam.existsRankPatternAtPoint_holds : ArtinGalois.Fam.ExistsRankPatternAtPoint := by
  unfold ArtinGalois.Fam.ExistsRankPatternAtPoint
  intro B D c H C hC L _ y
  obtain ⟨R, hR⟩ := hC.rankBounded
  obtain ⟨m, hm⟩ := C.bnd
  obtain ⟨r, hr0, hr⟩ := ArtinGaloisProofs.RankPatternExistence.exists_rank_pattern y C.rk R hR (m + 1)
  refine ⟨r, ?_⟩
  rw [← hr]
  congr 2
  ext n
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : i < m + 1
  · exact h i hi
  · rw [hm n i (by omega), hr0 i (by omega)]
