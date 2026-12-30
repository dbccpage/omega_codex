import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SenMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.LatticeMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.PowerSeriesOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetsAtIdentity

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime AbsoluteGrothendieck.OpenSubgroupModule.Sec AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi toV dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField WtF acZ zA)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
  {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} {N : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]}

theorem b0_sen_atEveryPrime (hB : IsFreeSenModule p d e R act c up U T) (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N)
    (hE : ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ F, LogarithmicVectorField p N F = senDerivation₂ p d e c t F) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
      (hle : G ≤ act.G), G ≤ H ∧ SenAtEveryPrime p (restrictToOpenSubgroup act G hG hle) N U T := by
  obtain ⟨-, H0, H1, n1, c', ⟨⟨-, h0⟩, h1, hc, hk, -⟩, hH1, h10, hT, hb, ⟨t, u, hl⟩, hS⟩ := hB
  obtain ⟨he, hP⟩ := hS t u hl
  have hE' : LogarithmicVectorField p N = senDerivation₂ p d e c t := funext (hE t u hl)
  have hG : IsOpen ((H1 ⊓ H : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hH1.inter hH
  have hle : H1 ⊓ H ≤ act.G := (inf_le_left.trans h10).trans h0
  refine ⟨H1 ⊓ H, hG, hle, inf_le_right, AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.lat_restrictToOpenSubgroup hL, ⟨h1, fun σ hσ τ hτ => ?_,
    fun k => (hk k).mono fun σ h2 hσ => h2 (h10 hσ.1)⟩, hT, ⟨n1, c', hb⟩, fun σ hσ => ?_,
    fun k => ⟨fun v w hd => ?_, fun v hv ε hε => ?_⟩⟩
  · rw [restrictToOpenSubgroup_sub (show σ ∈ H1 ⊓ H from hσ)]
    exact hc σ (h10 hσ.1) τ (h10 hτ.1)
  · rw [res_actA (show σ ∈ H1 ⊓ H from hσ), hE']
    exact he σ hσ.1
  · rw [hE']
    exact (hP k).1 v w (diff_germ hG inf_le_left (fun σ hσ => (res_actV hσ).symm) hd)
  · obtain ⟨n, a, x, hx, hlt⟩ := (hP k).2 v hv ε hε
    exact ⟨n, a, x, fun l => (hx l).imp fun w hw => diff_germ hG le_rfl (fun σ hσ => res_actV hσ) hw, hlt⟩
variable (p)

theorem senMatrixOnSmallerGroup_holds_atEveryPrime : SenMatrixOnSmallerGroupAtEveryPrime p := by
  intro hp d e R act c up U T hB H hH
  obtain ⟨N, hL, hN, h1, h0, hE⟩ := exists_idempotent_latticeMatrix_of_hodgeTate_atEveryPrime hp hB.1
  obtain ⟨G, hG, hle, hGH, hS⟩ := b0_sen_atEveryPrime hB hL hE hH
  exact ⟨restrictToOpenSubgroup act G hG hle, N, hle, hGH, fun σ hσ => restrictToOpenSubgroup_mem hσ, hE, hN, hS,
    fun j => (weightForm_restrictToOpenSubgroup_iff _ _).2 ⟨act.G, act.G_open, le_rfl, form_latticeAction_weight_one hB.1 j⟩,
    fun l => (weightForm_restrictToOpenSubgroup_iff _ _).2 ⟨act.G, act.G_open, le_rfl, form_latticeAction_weight_zero hB.1 l⟩, h1, h0⟩

theorem senEigenvalueOnJetsAtOne_holds_atEveryPrime : SenEigenvalueOnJetsAtOneAtEveryPrime p := by
  intro hp d e R act c up U T hB H v w k hH hσ t u hl r I hI
  obtain ⟨N, hL, -, -, -, hE⟩ := exists_idempotent_latticeMatrix_of_hodgeTate_atEveryPrime hp hB.1
  obtain ⟨G, hG, hle, hGH, hS⟩ := b0_sen_atEveryPrime hB hL hE hH
  have h := AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.coeff_senOperator_jet_at_one hS hG v w k (fun σ hs => by rw [res_actV hs]; exact hσ σ (hGH hs)) r I hI
  rw [← hE t u hl]
  exact h

theorem equivariantMapCommutesSenOperator_holds_atEveryPrime : EquivariantMapCommutesSenOperatorAtEveryPrime p := by
  intro hp d e R act c up U T hB H φ hH hφ t u hl r
  have hG : GalQ p act act.G (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p (d + 1 + e)))) True :=
    have hO := AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.oMod_trivial_rank_one p act
    ⟨⟨act.G_open, le_rfl⟩, hO.1, hO.2.1, hO.2.2, trivial⟩
  obtain ⟨T1, hB1⟩ := senMatrixExists_holds_atEveryPrime p hp d e 1 act c up hB.1 _ _ hG
  have hT1 : T1 = 0 := by
    obtain ⟨N, hL, -, -, -, hE⟩ := exists_idempotent_latticeMatrix_of_hodgeTate_atEveryPrime hp hB.1
    obtain ⟨G, hG, hle, -, hS⟩ := b0_sen_atEveryPrime hB1 hL hE hH
    exact AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.sen_operator_matrix_unique hS (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.sen_trivial_module hS.1)
  subst hT1
  obtain ⟨hHT, H0, H1, n1, c1, -, hS⟩ := hB
  obtain ⟨-, H0', H1', n1', c1', -, hS'⟩ := hB1
  have h := SenEquivariance.eq_main_atEveryPrime p hp d e act c up hHT R 1 H0 H1 H0' H1' H U _ T 0 n1 n1' c1 c1' hS hS' 0
    (Matrix.of fun _ l => zA p (φ l)) (fun _ l => ?_) hH (fun σ hσ => ?_) t u hl
  · have h2 := congrFun (congrFun h 0) r
    simp only [Matrix.zero_mul, add_zero, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · rw [Matrix.of_apply, zA, ← sc_iota]
    exact map_padicInt_mem_tateAlgebra (radius_pos_and_lt_one 0).1 (radius_pos_and_lt_one 0).2 _
  · ext1 i l
    simp only [cocycleOverPadicComplex]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, zA, ← sc_iota, semilinearSeriesAction_map_iota, ← hφ σ hσ l,
      map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
