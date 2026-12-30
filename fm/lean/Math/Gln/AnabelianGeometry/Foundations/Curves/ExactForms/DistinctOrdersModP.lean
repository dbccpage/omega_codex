import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LocalParameters
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part01

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem existsLocalParameterFamily_holds : ExistsLocalParameterFamily := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ
  choose τ hτ using fun j => (hQ.2.1 j).1
  exact ⟨τ, fun j => hτ j⟩

theorem value_eq_zero_of_valuation_lt_one₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (V : C.CurvePlace₂)
    (f : C.F) (hf : V.1.valuation f < 1) : C.vl V f = 0 := by
  unfold Cv.vl
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨0, by simpa using hf⟩
  rw [dif_pos hex]
  have ha := Classical.choose_spec hex
  by_contra hne
  have h1 := valuation_const_eq_one₄ V _ hne
  have : V.1.valuation (algebraMap Ω C.F (Classical.choose hex)) < 1 := by
    have he : algebraMap Ω C.F (Classical.choose hex) = f - (f - algebraMap Ω C.F (Classical.choose hex)) := by ring
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hf ha)
  rw [h1] at this
  exact lt_irrefl _ this

theorem key_valuation_term_le_valuation_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {p : ℕ}
    {V : C.CurvePlace₂} {σ : C.F} (hσ : B.IsUnif V σ) (b : Fin p → C.F) (s : ℤ)
    (hb : ∀ l, b l ≠ 0 → ∃ n : ℤ, V.1.valuation (b l) = V.1.valuation σ ^ ((p : ℤ) * n + (l : ℕ) + s)) :
    ∀ l, V.1.valuation (b l) ≤ V.1.valuation (∑ l, b l) := by
  intro i
  by_cases hi : b i = 0
  · rw [hi, map_zero]; exact zero_le
  set S := Finset.univ.filter fun j => b j ≠ 0 with hS
  have hiS : i ∈ S := by simp [hS, hi]
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun j => V.1.valuation (b j)) ⟨i, hiS⟩
  have hj0 : b j ≠ 0 := by simpa [hS] using hjS
  have hvj : V.1.valuation (b j) ≠ 0 := by simpa using hj0
  have hsum : V.1.valuation (∑ l, b l) = V.1.valuation (b j) := by
    refine Valuation.map_sum_eq_of_lt _ (Finset.mem_univ j) fun l hl => ?_
    have hlj : l ≠ j := by simpa using hl
    by_cases hl0 : b l = 0
    · rw [hl0, map_zero]; exact zero_lt_iff.2 hvj
    have hlS : l ∈ S := by simp [hS, hl0]
    refine lt_of_le_of_ne (hjmax l hlS) fun heq => hlj ?_
    obtain ⟨n, hn⟩ := hb l hl0
    obtain ⟨n', hn'⟩ := hb j hj0
    rw [hn, hn'] at heq
    have he := uniformizer_valuation_zpow_injective hσ heq
    have hdvd : (p : ℤ) ∣ ((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) := ⟨n - n', by linarith⟩
    have hab : |((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)| < p := by
      have := l.2; have := j.2
      rw [abs_lt]; constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hab
    exact Fin.ext (by omega)
  rw [hsum]
  exact hjmax i hiS

end PadicSections.G
