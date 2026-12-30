import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open Polynomial
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaRootMultiplicity

theorem dec (P : ℂ[X]) : P = C P.leadingCoeff * (X ^ (P.rootMultiplicity 0) * ((P.roots.filter (· ≠ 0)).map (X - C ·)).prod) := by
  have h := (IsAlgClosed.splits P).eq_prod_roots
  have h2 : P.roots = P.roots.filter (· = 0) + P.roots.filter (· ≠ 0) := (Multiset.filter_add_not _ _).symm
  rw [Multiset.filter_eq', count_roots] at h2
  conv_lhs => rw [h, h2]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
  simp

theorem main : St_pmul := by
  intro P Q hP hQ h
  have hR : P.roots.filter (· ≠ 0) = Q.roots.filter (· ≠ 0) := by
    ext z
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hz : z ≠ 0
    · rw [if_pos hz, if_pos hz, count_roots, count_roots]
      exact h z hz
    · rw [if_neg hz, if_neg hz]
  have lQ : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have lP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hPd := dec P
  have hQd := dec Q
  rw [hR] at hPd
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = P.leadingCoeff / Q.leadingCoeff := ⟨_, rfl⟩
  have e : C c * C Q.leadingCoeff = C P.leadingCoeff := by
    rw [hc, ← C_mul, div_mul_cancel₀ _ lQ]
  refine ⟨c, Q.rootMultiplicity 0, P.rootMultiplicity 0, by rw [hc]; exact div_ne_zero lP lQ, ?_⟩
  generalize ((Q.roots.filter (· ≠ 0)).map (X - C ·)).prod = R at hPd hQd
  generalize P.leadingCoeff = lp at hPd e
  generalize Q.leadingCoeff = lq at hQd e
  generalize P.rootMultiplicity 0 = a at hPd ⊢
  generalize Q.rootMultiplicity 0 = b at hQd ⊢
  rw [hPd, hQd, ← e]
  ring

end GeneralLinearForms.Proofs₂.GammaRootMultiplicity
