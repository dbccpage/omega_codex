import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.EigensectionsModuloSubmodule.MinimalFamily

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
variable {K : Subfield CC} {D : CC → CC}

theorem sc_e0 (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEigensectionInSpan p β T E W La La' g x w) :
    (g * s) • (fun j => ∂ (La.mulVec w j)) + s • Γ.mulVec (La.mulVec w) =
      (s * ∂ g + g * (1 + PowerSeries.C x * s)) • La.mulVec w := by
  obtain ⟨k, h1⟩ := sc_Th_E hS (La.mulVec w) (La'.mulVec w)
  have h2 : ThetaConnection T w = (1 + PowerSeries.C x * s) • w := funext fun i => hw.1.2 i
  rw [← hw.2, Th_smul_leibniz, h2, smul_smul g, ← add_smul] at h1
  have h3 := congrArg La.mulVec h1
  rw [(left_inverses_mulVec_add hS.1 _ _).1, Matrix.mulVec_smul, Matrix.mulVec_smul] at h3
  exact (smul_right_injective _ hS.1.1 h3).symm

theorem sc_e1 (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEigensectionInSpan p β T E W La La' g x w) (f : Fin m → PowerSeries CC) (hf : La.mulVec w = es x • f) :
    (g * s) • (fun j => ∂ (f j)) + s • Γ.mulVec f = (s * ∂ g) • f + g • f := by
  have h3 := sc_e0 hS hw
  rw [hf] at h3
  funext i
  have h4 := congrFun h3 i
  apply mul_left_cancel₀ (exp_series_ne_zero x)
  simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, derivative_expSeries_eq] at h4 ⊢
  linear_combination h4

theorem sc_gam (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) (hD : isSubfieldDerivation₃ K D)
    (hΓ : ∀ i j, Γ i j ∈ subfieldCoeffSeries₂ K) (hg : g ∈ subfieldCoeffSeries₂ K) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEigensectionInSpan p β T E W La La' g x w) (f : Fin m → PowerSeries CC) (hf : La.mulVec w = es x • f) (hfS : ∀ i, f i ∈ subfieldCoeffSeries₂ K)
    (C : Matrix (Fin m) (Fin m) (PowerSeries CC))
    (hc : g • Γ.map (CoefficientwiseDerivation₂ D) - CoefficientwiseDerivation₂ D g • Γ + s • (C * Γ - Γ * C) - (g • (s • C).map ∂ - (∂ g * s) • C) = 0)
    (Ξ : Fin m → PowerSeries CC) (hΞ : Ξ = g • (fun j => CoefficientwiseDerivation₂ D (f j)) - CoefficientwiseDerivation₂ D g • f + s • C.mulVec f)
    (hH : ∀ i, Hol β (es x * Ξ i)) : ∃ w', IsEigensectionInSpan p β T E W La La' g x w' ∧ es x • Ξ = g • La.mulVec w' := by
  have e1 := sc_e1 hS hw f hf
  have e2 : (CoefficientwiseDerivation₂ D g * s) • (fun j => ∂ (f j)) + (g * s) • (fun j => ∂ (CoefficientwiseDerivation₂ D (f j))) + s • (Γ.map (CoefficientwiseDerivation₂ D)).mulVec f +
      s • Γ.mulVec (fun j => CoefficientwiseDerivation₂ D (f j)) = (s * ∂ (CoefficientwiseDerivation₂ D g)) • f + (s * ∂ g) • (fun j => CoefficientwiseDerivation₂ D (f j)) +
      CoefficientwiseDerivation₂ D g • f + g • fun j => CoefficientwiseDerivation₂ D (f j) := by
    funext i
    have h1 := congrArg (CoefficientwiseDerivation₂ D) (congrFun e1 i)
    have hs := X_mem_subfieldCoeffSeries₂ K
    have hm : ∑ j, Γ i j * f j ∈ subfieldCoeffSeries₂ K := sum_mem fun j _ => mul_mem (hΓ i j) (hfS j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at h1 ⊢
    rw [coeffDerivation_add_of_mem hD _ (mul_mem (mul_mem hg hs) (derivative_mem_subfieldCoeffSeries K (hfS i))) _ (mul_mem hs hm),
      coeffDerivation_add_of_mem hD _ (mul_mem (mul_mem hs (derivative_mem_subfieldCoeffSeries K hg)) (hfS i)) _ (mul_mem hg (hfS i)),
      coeffDerivation_mul_of_mem hD _ (mul_mem hg hs) _ (derivative_mem_subfieldCoeffSeries K (hfS i)), coeffDerivation_mul_of_mem hD _ hg _ hs, coeffDerivation_mul_of_mem hD _ hs _ hm,
      coeffDerivation_mul_of_mem hD _ (mul_mem hs (derivative_mem_subfieldCoeffSeries K hg)) _ (hfS i), coeffDerivation_mul_of_mem hD _ hs _ (derivative_mem_subfieldCoeffSeries K hg),
      coeffDerivation_mul_of_mem hD _ hg _ (hfS i), coeffDerivation_variable hD, coeffDerivation_derivative_comm hD hg, coeffDerivation_derivative_comm hD (hfS i),
      derivation_finset_sum₂ (subfieldCoeffSeries₂ K) (CoefficientwiseDerivation₂ D) (coeffDerivation_zero hD) (coeffDerivation_add_of_mem hD) _ fun j => mul_mem (hΓ i j) (hfS j)] at h1
    simp only [fun j => coeffDerivation_mul_of_mem hD _ (hΓ i j) _ (hfS j), Finset.sum_add_distrib, mul_comm (f _)] at h1
    linear_combination h1
  have e4 := derivedSection_connection_equation s g (∂ g) (CoefficientwiseDerivation₂ D g) (∂ (CoefficientwiseDerivation₂ D g)) f _ _ _ Γ _ C _ e1 e2 hc
  rw [← hΞ] at e4
  have e5 : (fun j => ∂ (Ξ j)) = ∂ g • (fun j => CoefficientwiseDerivation₂ D (f j)) + g • (fun j => ∂ (CoefficientwiseDerivation₂ D (f j))) - ∂ (CoefficientwiseDerivation₂ D g) • f -
      CoefficientwiseDerivation₂ D g • (fun j => ∂ (f j)) + ((s • C).map ∂).mulVec f + s • C.mulVec fun j => ∂ (f j) := by
    funext i
    simp only [hΞ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.smul_apply, map_add, map_sub, map_sum, Derivation.leibniz, PowerSeries.derivative_X,
      Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_add, mul_one, mul_comm (f _), mul_assoc]
    ring
  rw [← e5] at e4
  obtain ⟨k, h6⟩ := sc_Th_E hS (es x • Ξ) 0
  have h7 : (g * s) • (fun j => ∂ ((es x • Ξ) j)) + s • Γ.mulVec (es x • Ξ) =
      (2 * s * ∂ g + g + g * s * PowerSeries.C x) • es x • Ξ := by
    funext i
    have := congrFun e4 i
    simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, derivative_expSeries_eq] at this ⊢
    linear_combination es x * this
  rw [h7, Matrix.mulVec_smul E (2 * s * ∂ g + g + g * s * PowerSeries.C x), Matrix.mulVec_zero, add_zero] at h6
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hS.2.2.2.2.2.2.1
  have hg0 := hS.1.1
  have hs : s ≠ 0 := PowerSeries.X_ne_zero
  obtain ⟨w', k', h8, h9⟩ := sc_key H hB ha (eq_zero_of_column_mulVec_eq_zero hS.1) x (E.mulVec (es x • Ξ)) (g * g) (hol_mulVec_of_closure H hS.2.2.1 hH)
    (H.mul hS.2.1 hS.2.1) (mul_ne_zero hg0 hg0) one_ne_zero (g • k) (by
      rw [Matrix.mulVec_smul W g]
      funext r
      have := congrFun h6 r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz] at this ⊢
      linear_combination g * this)
  have h10 : (s * (g * g)) • w' = E.mulVec (s • es x • Ξ) + W.mulVec (-k') := by
    rw [Matrix.mulVec_smul E s, h9, Matrix.mulVec_neg, add_neg_cancel_right]
  refine ⟨w', ⟨h8, sc_sat hS.1 (mul_ne_zero hs (mul_ne_zero hg0 hg0)) h10⟩, ?_⟩
  have h11 := congrArg La.mulVec h10
  rw [(left_inverses_mulVec_add hS.1 _ _).1, Matrix.mulVec_smul] at h11
  apply smul_right_injective _ (mul_ne_zero hg0 hs)
  show (g * s) • _ = (g * s) • _
  rw [mul_smul g s, ← h11, smul_smul]
  congr 1
  ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
