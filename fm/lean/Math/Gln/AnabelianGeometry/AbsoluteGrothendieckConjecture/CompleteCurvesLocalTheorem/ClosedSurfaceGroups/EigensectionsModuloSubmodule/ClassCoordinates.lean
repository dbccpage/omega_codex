import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TwistedVectorStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.MinorOfValues

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem eqv_zero_iff_hol_exp (H : holomorphicClosureProperties₂ β) {y : CC} : Eqv β 0 y ↔ Hol β (es y) :=
  ⟨fun ⟨a, ha⟩ => by rw [ha, zero_add]; exact H.es a,
    fun hy => H.eqv y 1 one_ne_zero (hol_one_of_closure H) (by rwa [mul_one])⟩

theorem exp_series_ne_zero (y : CC) : es y ≠ 0 := right_ne_zero_of_mul_eq_one (expSeries_neg_mul_expSeries y)

theorem hol_exp_sub (H : holomorphicClosureProperties₂ β) {y z : CC} (hy : Hol β (es y)) (hz : Hol β (es z)) : Hol β (es (y - z)) :=
  (eqv_zero_iff_hol_exp H).1 (H.eqv _ _ (exp_series_ne_zero z) hz (by rwa [← expSeries_add₅, sub_add_cancel]))

theorem hol_exp_add (H : holomorphicClosureProperties₂ β) {y z : CC} (hy : Hol β (es y)) (hz : Hol β (es z)) : Hol β (es (y + z)) := by
  rw [expSeries_add₅]; exact H.mul hy hz

theorem hol_C_mul_exp (H : holomorphicClosureProperties₂ β) {c y : CC} (hc : c ≠ 0 → Hol β (es y)) : Hol β (PowerSeries.C c * es y) := by
  by_cases h0 : c = 0
  · simpa [h0] using hol_zero_of_closure H
  · exact H.mul (H.C _) (hc h0)

theorem sc_coord (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEig β T x w) : ∃ c : Fin R → CC, (∀ i, c i ≠ 0 → Hol β (es (x - xs i))) ∧
      w = ∑ i, (PowerSeries.C (c i) * es (x - xs i)) • ws i := by
  obtain ⟨c, h4, -, h9⟩ := eigensection_key H hB x w 1 hw.1 (hol_one_of_closure H) one_ne_zero (by
    funext r; simp [hw.2 r])
  rw [one_smul] at h9
  exact ⟨c, fun i hi => (eqv_zero_iff_hol_exp H).1 (h4 i hi), h9⟩

theorem sc_mv (W : Matrix (Fin R) (Fin q) (PowerSeries CC)) (k : Fin q → PowerSeries CC) :
    W.mulVec k = ∑ j, k j • fun r => W r j := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem sc_Th_add (u v : Fin R → PowerSeries CC) : ThetaConnection T (u + v) = ThetaConnection T u + ThetaConnection T v := by
  funext r
  simp only [ThetaConnection, Pi.add_apply, map_add, Matrix.mulVec_add]
  ring

theorem sc_Th_sub (u v : Fin R → PowerSeries CC) : ThetaConnection T (u - v) = ThetaConnection T u - ThetaConnection T v := by
  funext r
  simp only [ThetaConnection, Pi.sub_apply, map_sub, Matrix.mulVec_sub]
  ring

theorem sc_comb {n : ℕ} {y : Fin n → CC} {u : Fin n → Fin R → PowerSeries CC} (hu : ∀ i, IsEig β T (y i) (u i))
    (f : Fin n → PowerSeries CC) :
    ThetaConnection T (∑ i, f i • u i) = ∑ i, (s * ∂ (f i) + (1 + PowerSeries.C (y i) * s) * f i) • u i := by
  rw [Th_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Th_smul_leibniz]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hu i).2 r]
  ring

theorem exists_left_inverse_along_classes₂ (H : holomorphicClosureProperties₂ β) {a : Fin q → CC} (c : Fin q → Fin R → CC)
    (hc : ∀ j i, c j i ≠ 0 → Hol β (es (a j - xs i)))
    (hi : ∀ b : Fin q → CC, (∀ i, ∑ j, c j i * b j = 0) → b = 0) :
    ∃ N : Fin q → Fin R → CC, (∀ j i, N j i ≠ 0 → Hol β (es (xs i - a j))) ∧
      ∀ j l, ∑ i, N j i * c l i = if j = l then 1 else 0 := by
  classical
  let M : Matrix (Fin R) (Fin q) CC := Matrix.of fun i j => c j i
  obtain ⟨n, hn⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' M)
    (LinearMap.ker_eq_bot'.2 fun b hb => hi b fun i => congrFun hb i)
  have h1 : LinearMap.toMatrix' n * M = 1 := by
    have := congrArg LinearMap.toMatrix' hn
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  refine ⟨fun j i => if Hol β (es (xs i - a j)) then LinearMap.toMatrix' n j i else 0, fun j i hj => ?_,
    fun j l => ?_⟩
  · by_contra h2
    exact hj (if_neg h2)
  · by_cases h2 : Hol β (es (a l - a j))
    · rw [← Matrix.one_apply, ← h1, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h3 : c l i = 0
      · simp [M, h3]
      · have := hol_exp_sub H h2 (hc l i h3)
        rw [show a l - a j - (a l - xs i) = xs i - a j by ring] at this
        simp [M, this]
    · rw [if_neg (by rintro rfl; exact h2 (by rw [sub_self, expSeries_zero₅]; exact hol_one_of_closure H))]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h3 : c l i = 0
      · simp [h3]
      · refine mul_eq_zero_of_left (if_neg fun h4 => ?_) _
        have := hol_exp_add H h4 (hc l i h3)
        rw [show xs i - a j + (a l - xs i) = a l - a j by ring] at this
        exact h2 this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
