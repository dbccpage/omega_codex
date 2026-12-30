import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.ComparisonMap

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h h' k R R' m n : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} {β0 : (Fin h' → ℤ_[p]) → CC}
  {Ψ : Matrix (Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)}
  {Θ : Matrix (Fin R' ⊕ Fin m) (Fin n × Fin R) (PowerSeries CC)}
  {Θ' : Matrix (Fin n × Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)} {ξ : Fin n → Fin h → ℤ_[p]}

theorem hol_one_of_lin (hL : Lin io β) : Hol β (1 : PowerSeries CC) := by simpa using hol_C_of_lin hL (1 : CC)

theorem hol_mulVec_apply (hC : HolClosedUnderOps β) {ι κ : Type*} [Fintype κ] (A : Matrix ι κ (PowerSeries CC)) (u : κ → PowerSeries CC)
    (hA : ∀ i j, Hol β (A i j)) (hu : ∀ j, Hol β (u j)) (i : ι) : Hol β (A.mulVec u i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact hol_sum_of_closed hC _ _ fun j _ => hol_mul_of_closed hC (hA i j) (hu j)

theorem eq_zero_of_hol_of_mulVec_eq_zero (hC0 : HolClosedUnderOps β0)
    (hind : ∀ g : Fin n → PowerSeries CC, (∀ i, Hol β0 (g i)) → ∑ i, es (β (ξ i)) * g i = 0 → g = 0)
    (hΘ : ∀ t u, Hol β0 (Θ t u) ∧ Hol β0 (Θ' u t))
    (hΨΘ : ∀ (r : Fin R) (u : Fin n × Fin R), (Ψ * Θ) r u = if r = u.2 then es (β (ξ u.1)) else 0)
    (hΘΘ' : Θ * Θ' = 1) (u : Fin R' ⊕ Fin m → PowerSeries CC) (hu : ∀ t, Hol β0 (u t))
    (h0 : Ψ.mulVec u = 0) : u = 0 := by
  have hv : ∀ x, Hol β0 (Θ'.mulVec u x) := hol_mulVec_apply hC0 Θ' u (fun x t => (hΘ t x).2) hu
  have e : Ψ.mulVec (Θ.mulVec (Θ'.mulVec u)) = 0 := by rw [mulVec_mulVec_of_mul_eq_one Θ Θ' hΘΘ']; exact h0
  rw [mv_theta Ψ β ξ Θ hΨΘ] at e
  have hv0 : Θ'.mulVec u = 0 := by
    funext x
    obtain ⟨i, r⟩ := x
    have := hind (fun i => Θ'.mulVec u (i, r)) (fun i => hv _) (congrFun e r)
    exact congrFun this i
  rw [← mulVec_mulVec_of_mul_eq_one Θ Θ' hΘΘ' u, hv0, Matrix.mulVec_zero]

theorem comparisonMap_isEig_and_dd_eq_zero (hC : HolClosedUnderOps β) (hDA : ∀ f, Hol β0 f → Hol β f) (hΨ : ∀ r t, Hol β (Ψ r t))
    {δ : Fin R → Fin h → ℤ_[p]} {δ0 : Fin R' → Fin h' → ℤ_[p]}
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {T0 : Matrix (Fin R') (Fin R') (PowerSeries CC)}
    (hdl : ∀ l, dd β δ (fun r => Ψ r (Sum.inl l)) = es (β0 (δ0 l)) - 1)
    (hTh : ∀ w : Fin R' → PowerSeries CC, ThetaConnection T (fun r => ∑ l, Ψ r (Sum.inl l) * w l) =
      fun r => ∑ l, Ψ r (Sum.inl l) * ThetaConnection T0 w l)
    {x : CC} {u : Fin R' → PowerSeries CC} (hu : IsEig β0 T0 x u ∧ dd β0 δ0 u = 0) :
    IsEig β T x (izΦ Ψ u) ∧ dd β δ (izΦ Ψ u) = 0 := by
  obtain ⟨⟨hH, hE⟩, hd⟩ := hu
  refine ⟨⟨fun r => hol_sum_of_closed hC _ _ fun l _ => hol_mul_of_closed hC (hΨ r _) (hDA _ (hH l)), fun r => ?_⟩, ?_⟩
  · have e1 : ThetaConnection T (izΦ Ψ u) = izΦ Ψ (ThetaConnection T0 u) := hTh u
    have e2 : ThetaConnection T0 u = fun l => (1 + PowerSeries.C x * PowerSeries.X) * u l := funext hE
    rw [e1, e2, comparisonMap_mul]
  · rw [← mulVec_sum_elim_zero_eq_comparisonMap, dd_mulVec_eq_sum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hdl]
    exact hd

end
end AbsoluteGrothendieck.W72.Iso
