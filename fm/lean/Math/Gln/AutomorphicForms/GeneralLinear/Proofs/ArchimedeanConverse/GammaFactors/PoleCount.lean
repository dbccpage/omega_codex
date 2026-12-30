import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters

open Complex
open scoped Classical

namespace GeneralLinearForms.Proofs₂.GammaFactorPoleCount
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

theorem poleCount_eq_card_filter (b : Multiset (ℤ × ℂ)) (s : ℂ) : pc b s = (b.filter fun x => ∃ j : ℕ, s + (((|x.1| : ℤ) : ℂ) / 2 + x.2) = -j).card := by
  unfold pc lR
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

theorem main : ArchimedeanConverse.St_cnt := by
  intro b s hs
  rw [poleCount_eq_card_filter, Multiset.count_eq_card_filter_eq]
  refine ⟨Multiset.card_le_card (Multiset.monotone_filter_right _ ?_), fun hb => ?_⟩
  · intro x hx
    subst hx
    exact ⟨0, by simp⟩
  · congr 1
    refine Multiset.filter_congr fun x hx => ?_
    constructor
    · rintro ⟨j, hj⟩
      have h1 := congrArg Complex.re hj
      have hz := abs_lt.1 (hb x hx)
      simp only [add_re, neg_re, natCast_re, div_ofNat_re, intCast_re] at h1
      have hi0 : (0 : ℝ) ≤ ((|x.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg x.1
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj1 : (j : ℝ) < 1 := by linarith [hz.1]
      have hj' : j = 0 := by exact_mod_cast (by exact_mod_cast hj1 : j < 1) |> Nat.lt_one_iff.1
      have hi1 : ((|x.1| : ℤ) : ℝ) < 1 := by linarith [hz.1]
      have hi' : |x.1| = 0 := by
        have : |x.1| < 1 := by exact_mod_cast hi1
        have := abs_nonneg x.1
        omega
      subst hj'
      rw [hi'] at hj
      have h2 : x.2 = -s := by
        have : s + x.2 = 0 := by simpa using hj
        linear_combination this
      exact Prod.ext (abs_eq_zero.1 hi').symm h2.symm
    · rintro rfl
      exact ⟨0, by simp⟩

end GeneralLinearForms.Proofs₂.GammaFactorPoleCount
