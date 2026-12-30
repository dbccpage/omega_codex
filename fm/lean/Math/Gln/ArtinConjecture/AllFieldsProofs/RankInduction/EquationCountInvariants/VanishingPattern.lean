import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.EquationCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CandidateLiftErased
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness

variable {n : ℕ}

theorem out_split {up : Bool} {i k : Fin (n + 1)} (h : Out up i k) (m : Fin (n + 1)) : Out up i m ∨ Out up m k := by
  cases up <;> simp only [Out, Fin.lt_def, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> omega

theorem across_split {S : Set ℕ} {i k : ℕ} (h : Across S i k) (m : ℕ) : Across S i m ∨ Across S m k := by
  obtain ⟨j, hj, e⟩ := h
  by_cases h' : i ≤ j ↔ j < m
  · exact .inl ⟨j, hj, h'⟩
  · exact .inr ⟨j, hj, by omega⟩

theorem not_across_self (S : Set ℕ) (i : ℕ) : ¬ Across S i i := by
  rintro ⟨j, -, e⟩; omega

theorem across_univ {i k : ℕ} : Across Set.univ i k ↔ i ≠ k := by
  refine ⟨fun h e => not_across_self _ i (by subst e; exact h), fun h => ⟨min i k, trivial, ?_⟩⟩
  omega

theorem out_irrefl {up : Bool} (i : Fin (n + 1)) : ¬ Out up i i := by
  cases up <;> simp [Out]

theorem mem_tri {R : Type} [CommRing R] {up : Bool} {y : Mat n R} (h : ∀ i k, Out up i k → y i k = 0) :
    y ∈ tri n R up := h

def lo (i : Fin (n + 1)) : Fin (n + 1) := ⟨i.1 - (n / 2 + 1), by omega⟩

@[simp] theorem lo_val (i : Fin (n + 1)) : (lo i).1 = i.1 - (n / 2 + 1) := rfl

theorem lo_inj {i k : Fin (n + 1)} (hi : n / 2 < i.1) (hk : n / 2 < k.1) (h : lo i = lo k) : i = k := by
  have := congrArg Fin.val h
  simp only [lo_val] at this
  omega

theorem lo_le (i : Fin (n + 1)) : (lo i).1 ≤ n / 2 := by simp only [lo_val]; omega

theorem out_lo {up : Bool} {i k : Fin (n + 1)} (hi : n / 2 < i.1) (hk : n / 2 < k.1) :
    Out up (lo i) (lo k) ↔ Out up i k := by
  cases up <;> simp only [Out, Fin.lt_def, lo_val, if_true, if_false, Bool.false_eq_true] <;> omega

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (v : WildPrime F)

def Sec (i k : Fin (n + 1)) : Prop := v ∈ 𝔠.tie ∧ n / 2 < i.1 ∧ n / 2 < k.1

def Nil (i k : Fin (n + 1)) : Prop :=
  Across (𝔠.cut v) i k ∨ Out (up v.1) i k ∨ (v ∈ 𝔠.tie ∧ Across {n / 2} i k)

variable {𝔠 Z v}

theorem nil_split {i k : Fin (n + 1)} (h : Nil 𝔠 v i k) (m : Fin (n + 1)) : Nil 𝔠 v i m ∨ Nil 𝔠 v m k := by
  rcases h with h | h | ⟨t, h⟩
  · exact (across_split h m).imp .inl .inl
  · exact (out_split h m).imp (fun x => .inr (.inl x)) fun x => .inr (.inl x)
  · exact (across_split h m).imp (fun x => .inr (.inr ⟨t, x⟩)) fun x => .inr (.inr ⟨t, x⟩)

theorem nil_mid {i m : Fin (n + 1)} (t : v ∈ 𝔠.tie) (h : n / 2 < i.1 ∧ m.1 ≤ n / 2 ∨ i.1 ≤ n / 2 ∧ n / 2 < m.1) :
    Nil 𝔠 v i m := .inr (.inr ⟨t, n / 2, rfl, by omega⟩)

theorem free_or_nil {i k : Fin (n + 1)} (hA : Across (Z v) i k) (hs : ¬ Sec 𝔠 v i k) :
    FreeErased 𝔠 Z v i k ∨ Nil 𝔠 v i k := by
  have ne : i ≠ k := fun e => not_across_self _ i.1 (by subst e; exact hA)
  refine or_iff_not_imp_right.2 fun h => ⟨ne, hA, fun x => h (.inl x), fun x => h (.inr (.inl x)), fun t => ?_⟩
  by_contra g
  refine h (nil_mid t ?_)
  have : ¬ (n / 2 < i.1 ∧ n / 2 < k.1) := fun x => hs ⟨t, x.1, x.2⟩
  omega

theorem not_nil_of_free {i k : Fin (n + 1)} (h : FreeErased 𝔠 Z v i k) : ¬ Nil 𝔠 v i k := by
  obtain ⟨-, -, hc, ho, ht⟩ := h
  rintro (x | x | ⟨t, j, rfl, x⟩)
  · exact hc x
  · exact ho x
  · have := ht t; omega

theorem nil_lo (hS : Sym (n := n) 𝔠) {i k : Fin (n + 1)} (s : Sec 𝔠 v i k) (h : Nil 𝔠 v i k) :
    Nil 𝔠 v (lo i) (lo k) := by
  obtain ⟨t, hi, hk⟩ := s
  rcases h with h | h | ⟨-, j, rfl, e⟩
  · refine .inl (hS v t _ _ (lo_le i) (lo_le k) ?_)
    simp only [lo_val]
    convert h using 2 <;> omega
  · exact .inr (.inl ((out_lo hi hk).2 h))
  · omega

theorem across_lo {S : Set ℕ} (hS : S ⊆ {n / 2} ∨ S = .univ) {i k : Fin (n + 1)} (hi : n / 2 < i.1) (hk : n / 2 < k.1) :
    Across S (lo i).1 (lo k).1 ↔ Across S i.1 k.1 := by
  rcases hS with h | rfl
  · constructor <;> rintro ⟨j, hj, e⟩ <;> exfalso <;> have := h hj <;> simp only [Set.mem_singleton_iff, lo_val] at * <;> omega
  · simp only [across_univ, lo_val]; omega

theorem not_sec_lo (i k : Fin (n + 1)) : ¬ Sec 𝔠 v (lo i) (lo k) := fun h => by
  have := lo_le i; have := h.2.1; omega

end ArtinAllFieldsProofs.CandidateLiftErased
