import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOneLemmas

namespace PadicSections
namespace G

open B

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem exists_valuation_pow_lt_of_lt_one (hS : IsFiniteFunctionFieldSetting p ka E A) (W : ValuationSubring A) (hW : W ≠ ⊤)
    (x y : A) (hx : W.valuation x < 1) (hy : y ≠ 0) :
    ∃ N : ℕ, W.valuation x ^ N < W.valuation y := by
  have hy0 : 0 < W.valuation y := by rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hy
  by_cases hx0 : x = 0
  · exact ⟨1, by rw [hx0, map_zero, pow_one]; exact hy0⟩
  haveI : Finite ka := hS.2.1
  have hE : IsFunField ka E := hS.2.2.2.1
  haveI : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have hint : ∀ a : A, IsIntegral E a := fun a => (Algebra.IsAlgebraic.isAlgebraic (R := E) a).isIntegral
  set V0 := W.comap (algebraMap E A) with hV0
  have hVtop : V0 ≠ ⊤ := by
    obtain ⟨e, he⟩ := exists_algebraMap_not_mem_of_ne_top₂ hS W hW
    intro ht; apply he
    have : e ∈ V0 := by rw [ht]; exact ValuationSubring.mem_top e
    exact (ValuationSubring.mem_comap).1 this
  let V : HPlace ka E := ⟨V0, fun c => (ValuationSubring.mem_comap).2 (algebraMap_finite_field_mem_valuationSubring W c), hVtop⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hE V
  have ht0 : t ≠ 0 := by
    intro h; apply Voc_unif_ne_zero V ht; rw [h, map_zero]
  set γ := W.valuation (algebraMap E A t) with hγ
  have hγ0 : 0 < γ := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 ht0
  have hγ1 : γ < 1 := by
    have h := ht.1
    rw [← not_le] at h ⊢
    intro h'; apply h
    have := (comap_algebraMap_valuation_le_iff W (a := 1) ht0).2 (by rw [map_one]; exact h')
    rwa [map_one] at this
  have hsmall : ∀ c : E, W.valuation (algebraMap E A c) < 1 → W.valuation (algebraMap E A c) ≤ γ := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact hγ0.le
    have hcV : V.1.valuation c < 1 := by
      rw [← not_le] at hc ⊢
      intro h'; apply hc
      have := (comap_algebraMap_valuation_le_iff W (a := 1) hc0).1 h'
      rwa [map_one] at this
    exact (comap_algebraMap_valuation_le_iff W ht0).1 (ht.2 c hcV)
  have norms_le_uniformBound : ∀ c : E, c ≠ 0 → ∃ j : ℕ, γ ^ j ≤ W.valuation (algebraMap E A c) := by
    intro c hc0
    by_cases hcV : c ∈ V.1
    · obtain ⟨m, u, hu1, hu2, hcu⟩ := exists_unit_mul_unif_pow hE V ht c hcV hc0
      have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at hcu; exact hc0 hcu
      have hu1' : algebraMap E A u ∈ W := (ValuationSubring.mem_comap).1 hu1
      have hu2' : (algebraMap E A u)⁻¹ ∈ W := by
        rw [← map_inv₀]; exact (ValuationSubring.mem_comap).1 hu2
      refine ⟨m, le_of_eq ?_⟩
      rw [hcu, map_mul, map_mul, map_pow, map_pow,
        valuation_eq_one_of_mem_of_inv_mem₁₁ W ((map_ne_zero _).2 hu0) hu1' hu2', one_mul]
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      have : algebraMap E A c ∉ W := fun h => hcV ((ValuationSubring.mem_comap).2 h)
      rw [← ValuationSubring.valuation_le_one_iff, not_le] at this
      exact this.le
  obtain ⟨n, hn, e, -, hxe⟩ := exists_valuation_pow_eq_algebraMap_of_isIntegral W hx0 (hint x)
  obtain ⟨m, hm, f, hf0, hyf⟩ := exists_valuation_pow_eq_algebraMap_of_isIntegral W hy (hint y)
  have hxn : W.valuation x ^ n ≤ γ := by
    rw [hxe]; apply hsmall; rw [← hxe]
    exact pow_lt_one₀ zero_le hx (by omega)
  obtain ⟨j, hj⟩ := norms_le_uniformBound f hf0
  refine ⟨n * (j + 1), ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : W.valuation y ^ m ≤ (W.valuation x ^ (n * (j + 1))) ^ m :=
    pow_le_pow_left₀ zero_le hcon m
  have h2 : (W.valuation x ^ (n * (j + 1))) ^ m ≤ γ ^ ((j + 1) * m) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ zero_le (pow_le_pow_left₀ zero_le hxn _) _
  have h3 : γ ^ ((j + 1) * m) < γ ^ j :=
    pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 (by nlinarith)
  rw [hyf] at h1
  exact absurd (lt_of_le_of_lt (h1.trans h2) h3) (not_lt.2 hj)

end G
end PadicSections
