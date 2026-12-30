import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.OneVariableSeries

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter Topology

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem ultrametric_norm_sub_le_max₆ (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem single_sub_single_sub_fin_one (N s : ℕ) (h : s ≤ N) :
    Finsupp.single (0 : Fin 1) N - Finsupp.single 0 (N - s) = Finsupp.single 0 s := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp
  omega

theorem exists_polynomial_division_norm_le (s : ℕ) (P : MvPowerSeries (Fin 1) F)
    (hP1 : coeff (Finsupp.single 0 s) P = 1) (hPhi : ∀ t : Fin 1 →₀ ℕ, s < t 0 → coeff t P = 0)
    (hPb : ∀ t, ‖coeff t P‖ ≤ 1) :
    ∀ (N : ℕ) (φ : MvPowerSeries (Fin 1) F) (b : ℝ), 0 ≤ b →
      (∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t φ = 0) → (∀ t, ‖coeff t φ‖ ≤ b) →
      ∃ q r : MvPowerSeries (Fin 1) F, (∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t q = 0) ∧
        (∀ t : Fin 1 →₀ ℕ, s ≤ t 0 → coeff t r = 0) ∧
        (∀ t, ‖coeff t q‖ ≤ b) ∧ (∀ t, ‖coeff t r‖ ≤ b) ∧ φ = q * P + r := by
  intro N
  induction N with
  | zero =>
    intro φ b hb hφ _
    refine ⟨0, 0, by simp, by simp, by simp [hb], by simp [hb], ?_⟩
    ext t
    simp [hφ t (Nat.zero_le _)]
  | succ N ih =>
    intro φ b hb hφ hφb
    by_cases hNs : N + 1 ≤ s
    · exact ⟨0, φ, by simp, fun t ht => hφ t (hNs.trans ht), by simp [hb], hφb, by simp⟩
    · have hsN : s ≤ N := by omega
      set c := coeff (Finsupp.single 0 N) φ with hc
      set m : MvPowerSeries (Fin 1) F := MvPowerSeries.monomial (Finsupp.single 0 (N - s)) c
        with hmdef
      have hm : ∀ t : Fin 1 →₀ ℕ, coeff t (m * P) =
          if N - s ≤ t 0 then c * coeff (t - Finsupp.single 0 (N - s)) P else 0 := by
        intro t
        rw [hmdef, MvPowerSeries.coeff_monomial_mul]
        exact if_congr Finsupp.single_le_iff rfl rfl
      have hcb : ‖c‖ ≤ b := hφb _
      have hv : ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t (φ - m * P) = 0 := by
        intro t ht
        rw [map_sub, hm]
        rcases ht.lt_or_eq with ht | ht
        · rw [hφ t (by omega), if_pos (by omega), hPhi _ (by simp; omega)]
          simp
        · have ht' : t = Finsupp.single 0 N := by rw [finsupp_fin_one_eq_single₃ t, ← ht]
          subst ht'
          rw [if_pos (by simp), single_sub_single_sub_fin_one N s hsN, hP1, ← hc]
          simp
      have hvb : ∀ t, ‖coeff t (φ - m * P)‖ ≤ b := by
        intro t
        rw [map_sub, hm]
        split_ifs
        · refine (ultrametric_norm_sub_le_max₆ _ _).trans (max_le (hφb t) ?_)
          rw [norm_mul]
          calc ‖c‖ * ‖coeff (t - Finsupp.single 0 (N - s)) P‖ ≤ b * 1 :=
                mul_le_mul hcb (hPb _) (norm_nonneg _) hb
            _ = b := mul_one b
        · simpa using hφb t
      obtain ⟨q', r', hq'N, hr's, hq'b, hr'b, hq'r'⟩ := ih (φ - m * P) b hb hv hvb
      refine ⟨q' + m, r', ?_, hr's, ?_, hr'b, ?_⟩
      · intro t ht
        rw [map_add, hq'N t (by omega), hmdef, MvPowerSeries.coeff_monomial, if_neg, zero_add]
        intro h
        rw [h] at ht
        simp at ht <;> omega
      · intro t
        rw [map_add, hmdef, MvPowerSeries.coeff_monomial]
        split_ifs with h
        · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq'b t) hcb)
        · simpa using hq'b t
      · rw [add_mul, add_right_comm, ← hq'r', sub_add_cancel]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
