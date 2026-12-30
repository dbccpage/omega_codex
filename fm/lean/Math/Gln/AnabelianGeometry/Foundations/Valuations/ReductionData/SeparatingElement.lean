import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Statements

namespace PadicSections
namespace G

theorem exists_nat_avoiding_of_unique_per_index {κ : Type} [Fintype κ] (bad : κ → ℕ → Prop)
    (h : ∀ j k k', bad j k → bad j k' → k = k') :
    ∃ k : ℕ, ∀ j, ¬ bad j k := by
  classical
  by_contra hc
  push Not at hc
  choose f hf using hc
  have hlt : Fintype.card κ < Fintype.card (Fin (Fintype.card κ + 1)) := by simp
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card κ + 1) => f k) hlt
  apply hab
  have := h (f a) a b (hf a) (he ▸ hf b)
  exact Fin.ext this

theorem exists_valuation_lt_one_one_lt_of_not_le {L : Type} [Field L] (V W : ValuationSubring L)
    (h1 : ¬ V ≤ W) (h2 : ¬ W ≤ V) :
    ∃ x : L, V.valuation x < 1 ∧ 1 < W.valuation x := by
  obtain ⟨u, huV, huW⟩ := SetLike.not_le_iff_exists.mp h1
  obtain ⟨w, hwW, hwV⟩ := SetLike.not_le_iff_exists.mp h2
  have a1 : V.valuation u ≤ 1 := (V.valuation_le_one_iff u).mpr huV
  have a2 : 1 < V.valuation w := lt_of_not_ge (fun h => hwV ((V.valuation_le_one_iff w).mp h))
  have b1 : W.valuation w ≤ 1 := (W.valuation_le_one_iff w).mpr hwW
  have b2 : 1 < W.valuation u := lt_of_not_ge (fun h => huW ((W.valuation_le_one_iff u).mp h))
  refine ⟨u * w⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀]
    have hw0 : V.valuation w ≠ 0 := ne_of_gt (lt_trans zero_lt_one a2)
    calc V.valuation u * (V.valuation w)⁻¹ ≤ 1 * (V.valuation w)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ a2
  · rw [map_mul, map_inv₀]
    have hw0 : W.valuation w ≠ 0 := by
      have : w ≠ 0 := fun h0 => hwV (h0 ▸ V.zero_mem)
      exact (map_ne_zero _).mpr this
    calc (1 : W.ValueGroup) < W.valuation u := b2
      _ ≤ W.valuation u * (W.valuation w)⁻¹ := by
          apply le_mul_of_one_le_right'
          exact (one_le_inv₀ (zero_lt_iff.mpr hw0)).mpr b1

theorem pow_right_inj_of_one_lt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (h : 1 < a)
    {m n : ℕ} (e : a ^ m = a ^ n) : m = n := by
  have ha : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have key : ∀ m n : ℕ, m < n → a ^ m = a ^ n → False := by
    intro m n hmn e
    have h1 : a ^ n = a ^ m * a ^ (n - m) := by rw [← pow_add]; congr 1; omega
    rw [h1] at e
    have h2 : a ^ (n - m) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero m ha) (e.symm.trans (mul_one _).symm))
    exact absurd h2 (ne_of_gt (one_lt_pow₀ h (by omega)))
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact (key m n hmn e).elim
  · exact hmn
  · exact (key n m hmn e.symm).elim

theorem exists_valuation_lt_one_forall_one_lt {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (W : ι → ValuationSubring L)
    (hW : ∀ i j, W i ≤ W j → i = j) (i : ι) :
    ∀ s : Finset ι, i ∉ s → ∃ x : L, (W i).valuation x < 1 ∧ ∀ j ∈ s, 1 < (W j).valuation x := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp, by simp⟩
  | insert j' s hj' ih =>
    intro hi
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨x, hx1, hx2⟩ := ih hi.2
    have hne : i ≠ j' := hi.1
    obtain ⟨y, hy1, hy2⟩ := exists_valuation_lt_one_one_lt_of_not_le (W i) (W j') (fun h => hne (hW _ _ h))
      (fun h => hne (hW _ _ h).symm)
    have hph : ∀ j (k k' : ℕ),
        (j ∈ insert j' s ∧ (W j).valuation x ^ (k + 1) = (W j).valuation y) →
        (j ∈ insert j' s ∧ (W j).valuation x ^ (k' + 1) = (W j).valuation y) → k = k' := by
      rintro j k k' ⟨hj, e1⟩ ⟨-, e2⟩
      have ha : 1 < (W j).valuation x := by
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · by_contra hc
          have hc' : (W j).valuation x ≤ 1 := le_of_not_gt hc
          have := Right.pow_le_one_of_le hc' (n := k + 1)
          rw [e1] at this; exact absurd hy2 (not_lt.mpr this)
        · exact hx2 j hjs
      have := pow_right_inj_of_one_lt _ ha (e1.trans e2.symm); omega
    obtain ⟨k, hk⟩ := exists_nat_avoiding_of_unique_per_index
      (fun j (k : ℕ) => j ∈ insert j' s ∧ (W j).valuation x ^ (k + 1) = (W j).valuation y) hph
    refine ⟨x ^ (k + 1) + y, ?_, ?_⟩
    · apply Valuation.map_add_lt
      · rw [map_pow]; exact pow_lt_one₀ zero_le hx1 (by omega)
      · exact hy1
    · intro j hj
      have hd : (W j).valuation (x ^ (k + 1)) ≠ (W j).valuation y := by
        rw [map_pow]; exact fun e => hk j ⟨hj, e⟩
      rw [Valuation.map_add_of_distinct_val _ hd]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact lt_of_lt_of_le hy2 (le_max_right _ _)
      · rw [map_pow]; exact lt_of_lt_of_le (one_lt_pow₀ (hx2 j hjs) (by omega)) (le_max_left _ _)

end G
end PadicSections
