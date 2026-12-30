import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.SurfaceRelation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs


namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexRelation_holds₃_atEveryPrime : RelationStatementAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.2.1.1; omega⟩
  have hMS := hM.2.1
  refine ⟨g * 2 + m, bs α β x, ⟨hM.1.1, hM.1.2.1, hM.1.2.2.1, isFreeProPBasis_surface_generators p α β x hMS, hM.1.2.2.2.2.1⟩,
    fun μ hμ => ?_⟩
  have hr : rel α β x = 1 := hMS.2.2.1
  have hlin : ∀ ψ, ∑ c, ev1 p (mu0 p μ 4 (x c)) ψ = 0 := by
    intro ψ
    have h1 := congrArg (fun v => ev1 p (mu0 p μ 4 v) ψ) hr
    simp only [rel] at h1
    rw [linearEval_magnus_mul p hμ, e1_prod p hμ, e1_prod p hμ, magnusTruncation_one p hμ, ev1_one] at h1
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, e1_comm p hμ,
      Finset.sum_const_zero, zero_add] at h1
    exact h1
  have hquad : ∀ φ, (∀ c, ev1 p (mu0 p μ 4 (x c)) φ = 0) → ∀ ψ,
      ∑ c, ev2 p (mu0 p μ 4 (x c)) φ ψ = -∑ i, (ev1 p (mu0 p μ 4 (α i)) φ * ev1 p (mu0 p μ 4 (β i)) ψ -
        ev1 p (mu0 p μ 4 (β i)) φ * ev1 p (mu0 p μ 4 (α i)) ψ) := by
    intro φ hφ ψ
    have hc1 : ∀ v ∈ List.ofFn (fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹), ev1 p (mu0 p μ 4 v) φ = 0 := by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact e1_comm p hμ _ _ φ
    have hx1 : ∀ v ∈ List.ofFn x, ev1 p (mu0 p μ 4 v) φ = 0 := by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact hφ i
    have h2 := congrArg (fun v => ev2 p (mu0 p μ 4 v) φ ψ) hr
    simp only [rel] at h2
    rw [quadraticEval_magnus_mul p hμ, e2_prod p hμ _ φ ψ hc1, e2_prod p hμ _ φ ψ hx1, e1_prod p hμ _ φ,
      magnusTruncation_one p hμ, ev2_one] at h2
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, e1_comm p hμ, e2_comm p hμ,
      Finset.sum_const_zero, zero_mul, add_zero] at h2
    linear_combination h2
  have hy : ∀ c, (mu0 p μ 4 (x c) - truncOne : W0 (g * 2 + m) 4 → ℂ_[p]) emptyWord = 0 := fun c => by
    simp [magnusTruncation_emptyWord p hμ, truncOne]
  have hxi1 : ∀ c φ, ev1 p (lg p (mu0 p μ 4 (x c) - truncOne)) φ = ev1 p (mu0 p μ 4 (x c)) φ := by
    intro c φ
    rw [(ev1_lg_and_ev2_lg p _ (hy c) φ φ).1, ev1_sub, ev1_one, sub_zero]
  have hxi2 : ∀ c φ ψ, ev2 p (lg p (mu0 p μ 4 (x c) - truncOne)) φ ψ = ev2 p (mu0 p μ 4 (x c)) φ ψ -
      1 / 2 * (ev1 p (mu0 p μ 4 (x c)) φ * ev1 p (mu0 p μ 4 (x c)) ψ) := by
    intro c φ ψ
    rw [(ev1_lg_and_ev2_lg p _ (hy c) φ ψ).2]
    simp only [ev2_sub, ev2_one, ev1_sub, ev1_one, sub_zero]
  have hcond : ∀ ψ : Fin (g * 2 + m) → ℂ_[p], (∀ c' : Fin m, ψ (cu g c') = 0) →
      ∀ c, ev1 p (mu0 p μ 4 (x c)) ψ = 0 := by
    intro ψ hψ0 c
    have hcs : ∀ c' : Fin m, ev1 p (mu0 p μ 4 (x c'.castSucc)) ψ = 0 := fun c' => by
      rw [← bs_cu_eq_castSucc₂ α β x c', e1_b p hμ]
      exact hψ0 c'
    refine Fin.lastCases ?_ (fun c' => hcs c') c
    have := hlin ψ
    rw [Fin.sum_univ_castSucc] at this
    simpa only [hcs, Finset.sum_const_zero, zero_add] using this
  refine ⟨fun i => ?_, fun φ hφ hψ => ?_⟩
  · have hd : ∀ y : W0 (g * 2 + m) 4 → ℂ_[p], ev1 p y (fun j => if j = i then 1 else 0) = y (s1 i) := by
      intro y
      simp [ev1]
    calc ∑ c, lg p (mu0 p μ 4 (x c) - truncOne) (s1 i)
        = ∑ c, ev1 p (mu0 p μ 4 (x c)) (fun j => if j = i then 1 else 0) :=
          Finset.sum_congr rfl fun c _ => by rw [← hxi1 c, hd]
      _ = 0 := hlin _
  · have hφ' : ∀ c, ev1 p (mu0 p μ 4 (x c)) φ = 0 := fun c => (hxi1 c φ).symm.trans (hφ c)
    have hkey : ∀ ψ : Fin (g * 2 + m) → ℂ_[p], (∀ c' : Fin m, ψ (cu g c') = 0) →
        ∑ i, (φ (ab m (finProdFinEquiv (i, 0))) * ψ (ab m (finProdFinEquiv (i, 1))) -
          φ (ab m (finProdFinEquiv (i, 1))) * ψ (ab m (finProdFinEquiv (i, 0)))) = 0 := by
      intro ψ h0
      have := hψ ψ (fun c => (hxi1 c ψ).trans (hcond ψ h0 c))
      rw [senCusp_ev2_sum] at this
      simp only [hxi2, hφ', zero_mul, mul_zero, sub_zero] at this
      rw [hquad φ hφ' ψ, neg_eq_zero] at this
      simpa only [← bs_ab_zero_eq_alpha α β x, ← bs_ab_one_eq_beta α β x, e1_b p hμ] using this
    have hA0 : ∀ k, φ (ab m (finProdFinEquiv (k, 0))) = 0 := by
      intro k
      have hne : ∀ i, ab m (finProdFinEquiv (i, 0)) ≠ ab m (finProdFinEquiv ((k, 1) : Fin g × Fin 2)) :=
        fun i => handleGeneratorIndex_ne_of_ne _ _ (by simp)
      have := hkey (fun j => if j = ab m (finProdFinEquiv (k, 1)) then 1 else 0)
        (fun c' => if_neg (cu_ne_ab c' _))
      rw [Finset.sum_eq_single k] at this
      · simpa [hne] using this
      · intro i _ hi
        simp [hne, handleGeneratorIndex_ne_of_ne (m := m) (i, 1) (k, 1) (by simpa using hi)]
      · simp
    have hB0 : ∀ k, φ (ab m (finProdFinEquiv (k, 1))) = 0 := by
      intro k
      have hne : ∀ i, ab m (finProdFinEquiv (i, 1)) ≠ ab m (finProdFinEquiv ((k, 0) : Fin g × Fin 2)) :=
        fun i => handleGeneratorIndex_ne_of_ne _ _ (by simp)
      have := hkey (fun j => if j = ab m (finProdFinEquiv (k, 0)) then 1 else 0)
        (fun c' => if_neg (cu_ne_ab c' _))
      rw [Finset.sum_eq_single k] at this
      · simpa [hne] using this
      · intro i _ hi
        simp [hne, handleGeneratorIndex_ne_of_ne (m := m) (i, 0) (k, 0) (by simpa using hi)]
      · simp
    funext k
    show φ k = 0
    refine Fin.addCases (motive := fun k => φ k = 0) (fun j => ?_) (fun c => ?_) k
    · obtain ⟨⟨i0, e0⟩, rfl⟩ := finProdFinEquiv.surjective j
      fin_cases e0
      · exact hA0 i0
      · exact hB0 i0
    · have := hφ' c.castSucc
      rwa [← bs_cu_eq_castSucc₂ α β x c, e1_b p hμ] at this

end

end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
