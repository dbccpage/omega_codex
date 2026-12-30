import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.ChainStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.UnramifiedStep

noncomputable section

namespace PadicSections
namespace G

open B IntermediateField

variable {E E' : Type} [Field E] [Field E'] [Algebra E E']

theorem exists_kummer_chain_of_roots {l : ℕ} (hl : l.Prime) {ζ : E'} (hζ : IsPrimitiveRoot ζ l)
    (hζE : ζ ∈ (⊥ : IntermediateField E E')) {m : ℕ} (y : Fin m → E')
    (hy : ∀ j, y j ^ l ∈ (⊥ : IntermediateField E E')) :
    ∀ j ≤ m, ∃ (r : ℕ) (K : ℕ → IntermediateField E E'), K 0 = ⊥ ∧
      K r = adjoin E (y '' {i | (i : ℕ) < j}) ∧ (K 0).relfinrank (K r) = l ^ r ∧
      ∀ i < r, ∃ w : E', w ^ l ∈ (⊥ : IntermediateField E E') ∧ w ∈ K (i + 1) ∧
        K (i + 1) = adjoin E ((K i : Set E') ∪ {w}) ∧ (K i).relfinrank (K (i + 1)) = l := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, fun _ => ⊥, rfl, ?_, by simp [relfinrank_self], fun i hi => absurd hi (by omega)⟩
    simp
  | succ j ih =>
    intro hj
    obtain ⟨r, K, hK0, hKr, hdeg, hst⟩ := ih (by omega)
    set w := y ⟨j, by omega⟩ with hw
    have hset : y '' {i | (i : ℕ) < j + 1} = y '' {i | (i : ℕ) < j} ∪ {w} := by
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨i, h, rfl⟩
        · right; rw [hw]; congr 1; exact Fin.ext h
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨⟨j, by omega⟩, by simp, rfl⟩
    have hadj : adjoin E (y '' {i | (i : ℕ) < j + 1}) = adjoin E ((K r : Set E') ∪ {w}) := by
      rw [hset, hKr]
      apply le_antisymm
      · rw [adjoin_le_iff]
        rintro x (hx | hx)
        · exact subset_adjoin E _ (Or.inl (subset_adjoin E _ hx))
        · exact subset_adjoin E _ (Or.inr hx)
      · rw [adjoin_le_iff]
        rintro x (hx | hx)
        · exact (adjoin.mono E _ _ Set.subset_union_left) hx
        · exact subset_adjoin E _ (Or.inr hx)
    by_cases hwK : w ∈ K r
    · refine ⟨r, K, hK0, ?_, hdeg, hst⟩
      rw [hadj]
      apply le_antisymm
      · intro x hx
        exact subset_adjoin E _ (Or.inl hx)
      · rw [adjoin_le_iff]
        rintro x (hx | hx)
        · exact hx
        · rw [Set.mem_singleton_iff.1 hx]; exact hwK
    · let K' : ℕ → IntermediateField E E' := fun i =>
        if i ≤ r then K i else adjoin E ((K r : Set E') ∪ {w})
      have hK'le : ∀ i ≤ r, K' i = K i := fun i hi => if_pos hi
      have hK'r1 : K' (r + 1) = adjoin E ((K r : Set E') ∪ {w}) := if_neg (by omega)
      have hwl : w ^ l ∈ (⊥ : IntermediateField E E') := hy _
      have hle : K r ≤ adjoin E ((K r : Set E') ∪ {w}) := fun x hx => subset_adjoin E _ (Or.inl hx)
      have h0r : K 0 ≤ K r := by rw [hK0]; exact bot_le
      have hζK : ζ ∈ K r := (bot_le : (⊥ : IntermediateField E E') ≤ K r) hζE
      have hwlK : w ^ l ∈ K r := (bot_le : (⊥ : IntermediateField E E') ≤ K r) hwl
      have hdl : (K r).relfinrank (adjoin E ((K r : Set E') ∪ {w})) = l := by
        rcases relfinrank_adjoin_root_eq_one_or_prime hl (K r) hζ hζK hwlK with h | h
        · exfalso
          apply hwK
          exact (relfinrank_eq_one_iff.1 h) (subset_adjoin E _ (Or.inr rfl))
        · exact h
      refine ⟨r + 1, K', by rw [hK'le 0 (by omega), hK0], by rw [hK'r1, hadj], ?_, ?_⟩
      · rw [hK'le 0 (by omega), hK'r1, ← relfinrank_mul_relfinrank h0r hle, hdeg, hdl, pow_succ]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [hK'le i (by omega), hK'le (i + 1) (by omega)]
          exact hst i h
        · subst h
          rw [hK'le i le_rfl, hK'r1]
          exact ⟨w, hwl, subset_adjoin E _ (Or.inr rfl), rfl, hdl⟩

end G
end PadicSections
