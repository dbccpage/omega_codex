import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.RankOneTrace
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace WordDecomposition

open KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {W0 : Subring (PadicAlgCl p)}

theorem dec (Mv : Model W0 (p : W0) (SiV X)) (hT : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (κ : ℕ) (e : ℕ → SiV X) (n b L : ℕ) (r : Fin X.J → ℕ) (seg : Fin X.J → List (SiV X))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hseg : ∀ j, (List.range L).map (fun x => e (r j + x)) = seg j)
    (hrng : 0 < L → ∀ j, b ≤ r j ∧ r j + L ≤ n)
    (hdis : ∀ j j', j ≠ j' → ∀ y, r j ≤ y → y < r j + L → r j' ≤ y → y < r j' + L → False)
    (hbg : ∀ y, b ≤ y → y < n → (∀ j, ¬ (r j ≤ y ∧ y < r j + L)) → e y ∈ BackgroundLetterSet X)
    (hsc : ∀ j, ∃ f' : List (SiV X), (∀ a ∈ f', a ∈ BackgroundLetterSet X) ∧ ∃ t : W0, ρ ≤ ‖(t : PadicAlgCl p)‖ ∧
      ∀ x ∈ Mv.L κ, Mv.ModelWordOperator κ (seg j) x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • Mv.ModelWordOperator κ f' x) :
    ∀ k y0, n - y0 = k → b ≤ y0 → y0 ≤ n → (∀ j, ¬ (r j < y0 ∧ y0 < r j + L)) →
    ∃ x' : List (SiV X), (∀ a ∈ x', a ∈ BackgroundLetterSet X) ∧ ∃ (s : W0) (Js : Finset (Fin X.J)),
      (∀ j ∈ Js, y0 ≤ r j) ∧ ρ ^ Js.card ≤ ‖(s : PadicAlgCl p)‖ ∧
      ∀ y ∈ Mv.L κ, Mv.ModelWordOperator κ ((List.range (n - y0)).map (fun z => e (y0 + z))) y =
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
  by_cases hst : ∃ j, r j = y0 ∧ 0 < L
  · obtain ⟨j, hj, hL⟩ := hst
    obtain ⟨hbj, hjn⟩ := hrng hL j
    obtain ⟨f', hf'S, t, ht, htw⟩ := hsc j
    obtain ⟨x', hx'S, s, Js, hJs, hs, htx⟩ := ih (n - (y0 + L)) (by omega) (y0 + L) rfl
      (by omega) (by omega) (by
        rintro j' ⟨h1, h2⟩
        by_cases hjj : j = j'
        · subst hjj; omega
        · by_cases h3 : r j' ≤ y0
          · rcases Nat.lt_or_eq_of_le h3 with h4 | h4
            · exact hIF j' ⟨h4, by omega⟩
            · exact hdis j j' hjj y0 (by omega) (by omega) (by omega) (by omega)
          · exact hdis j j' hjj (r j') (by omega) (by omega) le_rfl (by omega))
    have hw : (List.range (n - y0)).map (fun z => e (y0 + z)) =
        seg j ++ (List.range (n - (y0 + L))).map (fun z => e (y0 + L + z)) := by
      rw [show n - y0 = L + (n - (y0 + L)) by omega, List.range_add, List.map_append,
        List.map_map, ← hseg j, hj]
      congr 1
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply]
      congr 1
      omega
    refine ⟨f' ++ x', ?_, t * s, insert j Js, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hf'S a h
      · exact hx'S a h
    · intro j' hj'
      rcases Finset.mem_insert.1 hj' with h | h
      · subst h; omega
      · have := hJs j' h; omega
    · have hjn : j ∉ Js := fun h => by have := hJs j h; omega
      rw [Finset.card_insert_of_notMem hjn, pow_succ, Subring.coe_mul, norm_mul, mul_comm ‖_‖]
      exact mul_le_mul hs ht hρ0 (norm_nonneg _)
    · intro y hy
      rw [hw, TracePowerCommute.tw_append, Module.End.mul_apply, htw y hy, map_smul,
        htx _ (TracePowerCommute.tw_L Mv hT κ f' y hy), smul_smul, ← map_mul, TracePowerCommute.tw_append,
        Module.End.mul_apply]
  · have hnot : ∀ j, ¬ (r j ≤ y0 ∧ y0 < r j + L) := by
      rintro j ⟨h1, h2⟩
      rcases Nat.lt_or_eq_of_le h1 with h4 | h4
      · exact hIF j ⟨h4, h2⟩
      · exact hst ⟨j, h4, by omega⟩
    have hS := hbg y0 hb hy' hnot
    obtain ⟨x', hx'S, s, Js, hJs, hs, htx⟩ := ih (n - (y0 + 1)) (by omega) (y0 + 1) rfl
      (by omega) (by omega) (by
        rintro j ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h1) with h4 | h4
        · exact hIF j ⟨h4, by omega⟩
        · exact hnot j ⟨by omega, by omega⟩)
    have hw : (List.range (n - y0)).map (fun z => e (y0 + z)) =
        e y0 :: (List.range (n - (y0 + 1))).map (fun z => e (y0 + 1 + z)) := by
      rw [show n - y0 = (n - (y0 + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply]
      congr 1
      omega
    refine ⟨e y0 :: x', ?_, s, Js, fun j hj => by have := hJs j hj; omega, hs, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with h | h
      · rw [h]; exact hS
      · exact hx'S a h
    · intro y hy
      rw [hw, TracePowerCommute.tw_cons, Module.End.mul_apply, htx _ (hT _ κ y hy), TracePowerCommute.tw_cons,
        Module.End.mul_apply]

end WordDecomposition
end G
end PadicSections
