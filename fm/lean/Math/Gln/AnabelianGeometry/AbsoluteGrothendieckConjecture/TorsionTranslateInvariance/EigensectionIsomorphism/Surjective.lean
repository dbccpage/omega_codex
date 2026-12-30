import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Injective

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h h' k R R' m n : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} {β0 : (Fin h' → ℤ_[p]) → CC}
  {Ψ : Matrix (Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)}
  {Θ : Matrix (Fin R' ⊕ Fin m) (Fin n × Fin R) (PowerSeries CC)}
  {Θ' : Matrix (Fin n × Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)} {ξ : Fin n → Fin h → ℤ_[p]}
  {q : Fin m → Fin h → ℤ_[p]}

theorem opt_dist (hq1 : ∀ j, ¬ Cong k (q j) 0) (hq2 : ∀ j j', Cong k (q j) (q j') → j = j') :
    ∀ o o' : Option (Fin m), Cong k (Option.elim o 0 q) (Option.elim o' 0 q) → o = o' := by
  rintro (_ | j) (_ | j') hc
  · rfl
  · exact absurd (fun i => by simpa using (hc i).neg_right) (hq1 j')
  · exact absurd hc (hq1 j)
  · exact congrArg some (hq2 _ _ hc)

theorem eigensection_comparison_surjective (hC0 : HolClosedUnderOps β0) (hL : Lin io β) (hL0 : Lin io β0)
    (hdec : ∀ f, Hol β f → ∃ g : Fin n → PowerSeries CC, (∀ i, Hol β0 (g i)) ∧ f = ∑ i, es (β (ξ i)) * g i)
    (hindn : ∀ g : Fin n → PowerSeries CC, (∀ i, Hol β0 (g i)) → ∑ i, es (β (ξ i)) * g i = 0 → g = 0)
    (hindq : ∀ g : Option (Fin m) → PowerSeries CC, (∀ i, Hol β0 (g i)) →
      ∑ o, es (β (Option.elim o 0 q)) * g o = 0 → g = 0)
    (hΘ : ∀ t u, Hol β0 (Θ t u) ∧ Hol β0 (Θ' u t))
    (hΨΘ : ∀ (r : Fin R) (u : Fin n × Fin R), (Ψ * Θ) r u = if r = u.2 then es (β (ξ u.1)) else 0)
    (hΘΘ' : Θ * Θ' = 1)
    {δ : Fin R → Fin h → ℤ_[p]} {δ0 : Fin R' → Fin h' → ℤ_[p]}
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {T0 : Matrix (Fin R') (Fin R') (PowerSeries CC)}
    (hdl : ∀ l, dd β δ (fun r => Ψ r (Sum.inl l)) = es (β0 (δ0 l)) - 1)
    (hdj : ∀ j, dd β δ (fun r => Ψ r (Sum.inr j)) = es (β (q j)) - 1)
    (hTh : ∀ w : Fin R' → PowerSeries CC, ThetaConnection T (fun r => ∑ l, Ψ r (Sum.inl l) * w l) =
      fun r => ∑ l, Ψ r (Sum.inl l) * ThetaConnection T0 w l)
    (hT0 : ∀ i j, Hol β0 (T0 i j)) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEig β T x w ∧ dd β δ w = 0) :
    ∃ u' : Fin R' → PowerSeries CC, (IsEig β0 T0 x u' ∧ dd β0 δ0 u' = 0) ∧ w = izΦ Ψ u' := by
  obtain ⟨⟨hwH, hwE⟩, hwd⟩ := hw
  choose g hg hwg using fun r => hdec (w r) (hwH r)
  obtain ⟨u, hu_def⟩ : ∃ u, u = Θ.mulVec (fun y : Fin n × Fin R => g y.2 y.1) := ⟨_, rfl⟩
  have hu : ∀ t, Hol β0 (u t) := by
    rw [hu_def]; exact hol_mulVec_apply hC0 Θ _ (fun t y => (hΘ t y).1) (fun y => hg _ _)
  have hwu : w = Ψ.mulVec u := by
    rw [hu_def, mv_theta Ψ β ξ Θ hΨΘ]; funext r; exact hwg r
  have hdd := hwd
  rw [hwu, dd_mulVec_eq_sum, Fintype.sum_sum_type] at hdd
  simp only [hdl, hdj] at hdd
  have hcoef := hindq (fun o => Option.elim o (dd β0 δ0 (fun l => u (Sum.inl l)) - ∑ j, u (Sum.inr j))
    fun j => u (Sum.inr j)) ?_ ?_
  rotate_left
  · rintro (_ | j)
    · exact hol_sub_of_closed hC0 hL0 (hol_sum_of_closed hC0 _ _ fun l _ => hol_mul_of_closed hC0 (hu _)
        (hol_sub_of_closed hC0 hL0 (hol_exp_series _) (hol_one_of_lin hL0))) (hol_sum_of_closed hC0 _ _ fun j _ => hu _)
    · exact hu _
  · rw [Fintype.sum_option]
    simp only [Option.elim, lin_map_zero hL, expSeries_zero₅, one_mul]
    have key : ∑ j, u (Sum.inr j) * (es (β (q j)) - 1) =
        ∑ j, es (β (q j)) * u (Sum.inr j) - ∑ j, u (Sum.inr j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [dd]
    linear_combination hdd - key
  have hf0 : ∀ j, u (Sum.inr j) = 0 := fun j => by simpa using congrFun hcoef (some j)
  have hd0 : dd β0 δ0 (fun l => u (Sum.inl l)) = 0 := by
    have := congrFun hcoef none
    simpa [hf0] using this
  obtain ⟨u', hu'⟩ : ∃ u' : Fin R' → PowerSeries CC, u' = fun l => u (Sum.inl l) := ⟨_, rfl⟩
  have hwΦ : w = izΦ Ψ u' := by
    rw [hwu, mulVec_eq_comparisonMap_add_sum, hu']; funext r; simp [hf0]
  rw [← hu'] at hd0
  have hu'H : ∀ l, Hol β0 (u' l) := fun l => by rw [hu']; exact hu _
  refine ⟨u', ⟨⟨hu'H, fun l => ?_⟩, hd0⟩, hwΦ⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Fin R' → PowerSeries CC,
      D = ThetaConnection T0 u' - fun l => (1 + PowerSeries.C x * PowerSeries.X) * u' l := ⟨_, rfl⟩
  have hD : ∀ t, Hol β0 (Sum.elim D (0 : Fin m → PowerSeries CC) t) := by
    rintro (l | j)
    · rw [hDdef]
      simp only [Sum.elim_inl, Pi.sub_apply]
      exact hol_sub_of_closed hC0 hL0 (hol_add_of_closed hC0 (hol_mul_of_closed hC0 (holomorphicClosure_hol_X hL0) (hol_derivative_of_closed hC0 (hu'H _)))
        (hol_mulVec_apply hC0 T0 u' hT0 hu'H l))
        (hol_mul_of_closed hC0 (hol_add_of_closed hC0 (hol_one_of_lin hL0) (hol_mul_of_closed hC0 (hol_C_of_lin hL0 x) (holomorphicClosure_hol_X hL0))) (hu'H _))
    · exact hol_zero_series
  have h0 : Ψ.mulVec (Sum.elim D (0 : Fin m → PowerSeries CC)) = 0 := by
    rw [mulVec_sum_elim_zero_eq_comparisonMap]
    have e1 : izΦ Ψ (ThetaConnection T0 u') = ThetaConnection T (izΦ Ψ u') := (hTh u').symm
    rw [hDdef, comparisonMap_sub, e1, comparisonMap_mul, ← hwΦ]
    funext r
    simp [hwE r]
  have := congrFun (eq_zero_of_hol_of_mulVec_eq_zero hC0 hindn hΘ hΨΘ hΘΘ' _ hD h0) (Sum.inl l)
  rw [hDdef] at this
  simpa [sub_eq_zero] using this

end
end AbsoluteGrothendieck.W72.Iso
