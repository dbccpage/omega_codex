import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.RankOneTrace
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace FlattenSplitting

open KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {W0 : Subring (PadicAlgCl p)}

theorem flat_split (mw : ℕ → List (SiV X)) (y0 a b : ℕ) :
    (List.range (a + b)).flatMap (fun z => mw (y0 + z)) =
      (List.range a).flatMap (fun z => mw (y0 + z)) ++
        (List.range b).flatMap (fun z => mw (y0 + a + z)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro z _
  congr 1
  omega

theorem exists_word_decomposition_along_positions (Mv : Model W0 (p : W0) (SiV X)) (hT : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (κ : ℕ) (mw : ℕ → List (SiV X)) (n b L : ℕ) (act : Fin X.J → Prop) [DecidablePred act]
    (r : Fin X.J → ℕ) (seg : Fin X.J → List (SiV X)) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hseg : ∀ j, act j → (List.range L).flatMap (fun x => mw (r j + x)) = seg j)
    (hrng : 0 < L → ∀ j, act j → b ≤ r j ∧ r j + L ≤ n)
    (hdis : ∀ j j', act j → act j' → j ≠ j' → ∀ y, r j ≤ y → y < r j + L → r j' ≤ y →
      y < r j' + L → False)
    (hbg : ∀ y, b ≤ y → y < n → (∀ j, act j → ¬ (r j ≤ y ∧ y < r j + L)) → ∀ a ∈ mw y, a ∈ BackgroundLetterSet X)
    (hsc : ∀ j, act j → ∃ f' : List (SiV X), (∀ a ∈ f', a ∈ BackgroundLetterSet X) ∧ ∃ t : W0,
      ρ ≤ ‖(t : PadicAlgCl p)‖ ∧ ∀ x ∈ Mv.L κ, Mv.ModelWordOperator κ (seg j) x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • Mv.ModelWordOperator κ f' x) :
    ∀ k y0, n - y0 = k → b ≤ y0 → y0 ≤ n → (∀ j, act j → ¬ (r j < y0 ∧ y0 < r j + L)) →
    ∃ x' : List (SiV X), (∀ a ∈ x', a ∈ BackgroundLetterSet X) ∧ ∃ (s : W0) (Js : Finset (Fin X.J)),
      (∀ j ∈ Js, act j ∧ y0 ≤ r j) ∧ ρ ^ Js.card ≤ ‖(s : PadicAlgCl p)‖ ∧
      ∀ y ∈ Mv.L κ, Mv.ModelWordOperator κ ((List.range (n - y0)).flatMap (fun z => mw (y0 + z))) y =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) s : PowerQuotientRing W0 (p : W0) κ) • Mv.ModelWordOperator κ x' y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro y0 hk hb hn hIF
  by_cases hy : y0 = n
  · subst hy
    refine ⟨[], by simp, 1, ∅, by simp, by simp, ?_⟩
    intro y _
    simp [TracePowerCommute.tw_nil]
  have hy' : y0 < n := lt_of_le_of_ne hn hy
  by_cases hst : ∃ j, act j ∧ r j = y0 ∧ 0 < L
  · obtain ⟨j, hja, hj, hL⟩ := hst
    obtain ⟨hbj, hjn⟩ := hrng hL j hja
    obtain ⟨f', hf'S, t, ht, htw⟩ := hsc j hja
    obtain ⟨x', hx'S, s, Js, hJs, hs, htx⟩ := ih (n - (y0 + L)) (by omega) (y0 + L) rfl
      (by omega) (by omega) (by
        rintro j' hj'a ⟨h1, h2⟩
        by_cases hjj : j = j'
        · subst hjj; omega
        · by_cases h3 : r j' ≤ y0
          · rcases Nat.lt_or_eq_of_le h3 with h4 | h4
            · exact hIF j' hj'a ⟨h4, by omega⟩
            · exact hdis j j' hja hj'a hjj y0 (by omega) (by omega) (by omega) (by omega)
          · exact hdis j j' hja hj'a hjj (r j') (by omega) (by omega) le_rfl (by omega))
    have hw : (List.range (n - y0)).flatMap (fun z => mw (y0 + z)) =
        seg j ++ (List.range (n - (y0 + L))).flatMap (fun z => mw (y0 + L + z)) := by
      rw [show n - y0 = L + (n - (y0 + L)) by omega, flat_split, ← hseg j hja, hj]
    by_cases hjJ : j ∈ Js
    · exact absurd (hJs j hjJ).2 (by omega)
    refine ⟨f' ++ x', ?_, t * s, insert j Js, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hf'S a h
      · exact hx'S a h
    · intro j' hj'
      rcases Finset.mem_insert.1 hj' with h | h
      · subst h; exact ⟨hja, by omega⟩
      · exact ⟨(hJs j' h).1, by have := (hJs j' h).2; omega⟩
    · rw [Finset.card_insert_of_notMem hjJ, pow_succ, Subring.coe_mul, norm_mul, mul_comm ‖_‖]
      exact mul_le_mul hs ht hρ0 (norm_nonneg _)
    · intro y hy
      rw [hw, TracePowerCommute.tw_append, Module.End.mul_apply, htw y hy, map_smul,
        htx _ (TracePowerCommute.tw_L Mv hT κ f' y hy), smul_smul, ← map_mul, TracePowerCommute.tw_append,
        Module.End.mul_apply]
  · have hnot : ∀ j, act j → ¬ (r j ≤ y0 ∧ y0 < r j + L) := by
      rintro j hja ⟨h1, h2⟩
      rcases Nat.lt_or_eq_of_le h1 with h4 | h4
      · exact hIF j hja ⟨h4, h2⟩
      · exact hst ⟨j, hja, h4, by omega⟩
    have hS := hbg y0 hb hy' hnot
    obtain ⟨x', hx'S, s, Js, hJs, hs, htx⟩ := ih (n - (y0 + 1)) (by omega) (y0 + 1) rfl
      (by omega) (by omega) (by
        rintro j hja ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h1) with h4 | h4
        · exact hIF j hja ⟨h4, by omega⟩
        · exact hnot j hja ⟨by omega, by omega⟩)
    have hw : (List.range (n - y0)).flatMap (fun z => mw (y0 + z)) =
        mw y0 ++ (List.range (n - (y0 + 1))).flatMap (fun z => mw (y0 + 1 + z)) := by
      rw [show n - y0 = 1 + (n - (y0 + 1)) by omega, flat_split]
      simp
    refine ⟨mw y0 ++ x', ?_, s, Js, fun j hj => ⟨(hJs j hj).1, by have := (hJs j hj).2; omega⟩, hs, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hS a h
      · exact hx'S a h
    · intro y hy
      rw [hw, TracePowerCommute.tw_append, Module.End.mul_apply, htx _ (TracePowerCommute.tw_L Mv hT κ _ y hy),
        TracePowerCommute.tw_append, Module.End.mul_apply]

end FlattenSplitting
end G
end PadicSections
