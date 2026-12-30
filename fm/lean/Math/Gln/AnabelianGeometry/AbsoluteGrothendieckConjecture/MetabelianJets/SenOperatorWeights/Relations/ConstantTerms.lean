import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FoxFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toZModPow_constantCoeff_eq_zero_of_mem_pow {h k : ℕ} {F : padicIntMvPowerSeries p h} (hF : F ∈ padicSeriesMaximalIdeal p h ^ k) :
    PadicInt.toZModPow k (MvPowerSeries.constantCoeff F) = 0 := by
  have h1 : (padicSeriesMaximalIdeal p h).map (MvPowerSeries.constantCoeff (σ := Fin h) (R := ℤ_[p])) ≤
      Ideal.span {(p : ℤ_[p])} := by
    rw [padicSeriesMaximalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rcases hf with rfl | ⟨i, rfl⟩
    · rw [MvPowerSeries.constantCoeff_C]
      exact Ideal.mem_span_singleton_self _
    · simp
  have h2 : (padicSeriesMaximalIdeal p h ^ k).map (MvPowerSeries.constantCoeff (σ := Fin h) (R := ℤ_[p])) ≤
      Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono h1 k
  have := h2 (Ideal.mem_map_of_mem _ hF)
  rw [← PadicInt.ker_toZModPow] at this
  exact this

theorem constantCoeff_foxDerivation_eq_coord {G : Type} [Group G] [TopologicalSpace G] {W : Subgroup G} {h R : ℕ} {b : Fin R → W}
    (hb : IsFreeProPBasis p W R b) {a : G → Fin h → ℤ_[p]} {D : G → Fin R → padicIntMvPowerSeries p h}
    (h1 : ∀ v ∈ W, ∀ y ∈ W, D (v * y) = D v + th p (a v) • D y) (h2 : ∀ r, D (b r : G) = Pi.single r 1)
    (h3 : ∀ (k : ℕ) (i : Fin R), IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : G) i))
    {π : Fin R → G → ℤ_[p]} (hπ : ∀ i, IsHom p W (π i)) (he : ∀ i j, π i (b j) = if j = i then 1 else 0)
    {y : G} (hy : y ∈ W) (r : Fin R) : MvPowerSeries.constantCoeff (D y r) = π r y := by
  have e1 := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.hom_eq_sum_mul_padicAbelianization hb (fun v : W => MvPowerSeries.constantCoeff (D v r))
    (fun v w => by
      have hc : MvPowerSeries.constantCoeff (th p (a v)) = 1 := AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_cc _
      simp only [Subgroup.coe_mul, h1 v v.2 w w.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
        map_mul, hc, one_mul])
    (fun k => (h3 k r).comp (Ideal.Quotient.lift (padicSeriesMaximalIdeal p h ^ k)
      ((PadicInt.toZModPow k).comp MvPowerSeries.constantCoeff) fun _ ha => toZModPow_constantCoeff_eq_zero_of_mem_pow ha)) ⟨y, hy⟩
  have e2 := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.hom_eq_sum_mul_padicAbelianization hb (fun v : W => π r v) (fun v w => (hπ r).2 _ v.2 _ w.2)
    (fun k => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hπ r).1.domRestrict) ⟨y, hy⟩
  refine e1.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e2.symm)
  rw [h2, he, Pi.single_apply]
  by_cases hj : j = r
  · simp [hj]
  · simp [hj, Ne.symm hj]

theorem form_eq_sum_of_eq_sum_mul {h : ℕ} {ι : Type} [Fintype ι] (c : Fin h → ℂ_[p]) (δ : ι → Fin h → ℤ_[p]) (t : ι → ℤ_[p])
    (a : Fin h → ℤ_[p]) (ha : ∀ i, a i = ∑ r, δ r i * t r) :
    form c a = ∑ r, form c (δ r) * GaussFieldAbelConverse.zc p (t r) := by
  simp only [form, ha, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
