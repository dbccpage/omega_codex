import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.RamifiedBase.RamifiedExtension

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_pow_ge_and_mem_zpowers (F : Set ℂ_[p]) (h0 : (0 : ℂ_[p]) ∈ F) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (N : ℕ) (hN : 0 < N) (hF : ∀ x ∈ F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = s ^ ((N : ℤ) * k)) (w : ℂ_[p])
    (hw : ‖w‖ = s) (a : Fin N → ℂ_[p]) (ha : ∀ i, a i ∈ F) :
    (∀ i, ‖a i‖ * s ^ (i : ℕ) ≤ ‖∑ i, a i * w ^ (i : ℕ)‖) ∧
      (∑ i, a i * w ^ (i : ℕ) ≠ 0 → ∃ j : ℤ, ‖∑ i, a i * w ^ (i : ℕ)‖ = s ^ j) := by
  classical
  set g : Polynomial ℂ_[p] := ∑ i : Fin N, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) with hg
  have hcoeff : ∀ k : ℕ, g.coeff k = if h : k < N then a ⟨k, h⟩ else 0 := by
    intro k
    rw [hg, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨k, h⟩]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro hk
        exact hb (Fin.ext hk.symm)
      · simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro hk
      exact h (hk ▸ b.2)
  have heval : g.eval w = ∑ i, a i * w ^ (i : ℕ) := by
    simp [hg, Polynomial.eval_finsetSum]
  have hdeg : g.natDegree < N := by
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero]; exact hN
    · exact (Polynomial.natDegree_lt_iff_degree_lt hg0).2 (Polynomial.degree_sum_fin_lt a)
  have hgF : ∀ k, g.coeff k ∈ F := by
    intro k
    rw [hcoeff]
    split_ifs
    · exact ha _
    · exact h0
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_norm_eval_eq_norm_coeff_mul_pow F hs0 hs1 N hF w hw g hgF hdeg
  refine ⟨fun i => ?_, fun hne => ?_⟩
  · have := h1 i
    rw [hcoeff, dif_pos i.2, heval] at this
    exact this
  · rw [← heval] at hne ⊢
    obtain ⟨k, -, hk0, hkeq⟩ := h2 hne
    obtain ⟨j, hj⟩ := hF _ (hgF k) hk0
    refine ⟨(N : ℤ) * j + k, ?_⟩
    rw [hkeq, hj, zpow_add₀ hs0.ne', zpow_natCast]

theorem exists_value_group_generator_of_finite (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E] :
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
      (∃ π ∈ completedMaxUnramified p, ‖π‖ = ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E) ∧
      (∀ x ∈ completedMaxUnramified p, x ≠ 0 →
        ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) E : ℤ) * k)) ∧
      (∀ x ∈ E, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖vp‖ ^ j) := by
  obtain ⟨vp, hvp, h0, h1, hπ, hdisc, hspan⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).KPrimeExtensionsTotallyRamified E inferInstance
  refine ⟨vp, hvp, h0, h1, hπ, hdisc, fun x hx hx0 => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hspan x hx
  exact (norm_sum_pow_ge_and_mem_zpowers (completedMaxUnramified p : Set ℂ_[p]) (completedMaxUnramified p).zero_mem h0 h1 _ Module.finrank_pos hdisc vp
    rfl a ha).2 hx0

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB
