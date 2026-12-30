import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Surjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.EigensectionComparison

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.W72.Iso AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h h' k R R' m n : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} {β0 : (Fin h' → ℤ_[p]) → CC}
  {Ψ : Matrix (Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)}
  {Θ : Matrix (Fin R' ⊕ Fin m) (Fin n × Fin R) (PowerSeries CC)}
  {Θ' : Matrix (Fin n × Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)} {ξ : Fin n → Fin h → ℤ_[p]}
  {q : Fin m → Fin h → ℤ_[p]}

theorem cycle_map_surjective_mod_saturation (hC0 : HolClosedUnderOps β0) (hL : Lin io β) (hL0 : Lin io β0)
    (hdec : ∀ f, Hol β f → ∃ g : Fin n → PowerSeries CC, (∀ i, Hol β0 (g i)) ∧ f = ∑ i, es (β (ξ i)) * g i)
    (hindn : ∀ g : Fin n → PowerSeries CC, (∀ i, Hol β0 (g i)) → ∑ i, es (β (ξ i)) * g i = 0 → g = 0)
    (hindq : ∀ g : Option (Fin m) → PowerSeries CC, (∀ i, Hol β0 (g i)) →
      ∑ o, es (β (Option.elim o 0 q)) * g o = 0 → g = 0)
    (hΘ : ∀ t u, Hol β0 (Θ t u) ∧ Hol β0 (Θ' u t))
    (hΨΘ : ∀ (r : Fin R) (u : Fin n × Fin R), (Ψ * Θ) r u = if r = u.2 then es (β (ξ u.1)) else 0)
    (hΘΘ' : Θ * Θ' = 1)
    {δ : Fin R → Fin h → ℤ_[p]} {δ0 : Fin R' → Fin h' → ℤ_[p]}
    (hdl : ∀ l, dd β δ (fun r => Ψ r (Sum.inl l)) = es (β0 (δ0 l)) - 1)
    (hdj : ∀ j, dd β δ (fun r => Ψ r (Sum.inr j)) = es (β (q j)) - 1)
    {w : Fin R → PowerSeries CC} (hwH : ∀ r, Hol β (w r)) (hwd : dd β δ w = 0) :
    ∃ u' : Fin R' → PowerSeries CC, (∀ l, Hol β0 (u' l)) ∧ dd β0 δ0 u' = 0 ∧ w = izΦ Ψ u' := by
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
  exact ⟨u', fun l => by rw [hu']; exact hu _, hd0, hwΦ⟩

theorem smul_eq_sum_of_mem_saturatedSpan {n : ℕ} {w Ψ : Fin n → Fin R → PowerSeries CC} {ρ : PowerSeries CC}
    (hΨ : ∀ f f', ∑ r, Ψ f r * w f' r = if f = f' then ρ else 0) {v : Fin R → PowerSeries CC} (hv : v ∈ saturatedSpan w) :
    ρ • v = ∑ f, (∑ r, Ψ f r * v r) • w f := by
  obtain ⟨c, c0, hc⟩ := hv
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
  have h1 : ∀ f, c * ∑ r, Ψ f r * v r = ρ * g f := fun f => by
    have h2 : ∀ r, c * (Ψ f r * v r) = ∑ f', g f' * (Ψ f r * w f' r) := fun r => by
      have := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [mul_left_comm, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.mul_sum, h2]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hΨ]
    simp [mul_comm]
  refine smul_right_injective _ c0 ?_
  simp only [Finset.smul_sum, smul_smul, h1]
  rw [mul_comm, mul_smul, ← hg, Finset.smul_sum]
  simp only [smul_smul]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
