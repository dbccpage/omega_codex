import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrixExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.TrivialModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem radius_pos_and_lt_one (k : ℕ) : 0 < torsionPointRadius p k ∧ torsionPointRadius p k < 1 :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) k)

theorem senOperator_eigenvector_of_group (hS : Sen p act N U T) (k : ℕ) {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (w : ℤ)
    (hσ : ∀ σ ∈ K, semilinearVectorAction₂ p act U σ v = fun i => C (chi p (σ : padicAbsGaloisGroup p) ^ w) * v i) :
    SenOperatorOnVectors p N T v = fun i => C (w : ℂ_[p]) * v i :=
  ((hS.2.2.2.2.2 k).1 v _ (eig_diff (semilinearSeriesAction₂ p act) (radius_pos_and_lt_one k).1 (cocycleOverPadicComplex p U) (K := K ⊓ act.G)
    (hK.inter act.G_open) inf_le_right hv w fun σ hs => hσ σ hs.1)).symm

theorem sen_operator_matrix_unique {T' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hS : Sen p act N U T) (hS' : Sen p act N U T') :
    T = T' := by
  have hrad := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) 0
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = torsionPointRadius p 0 := hrad.2.2
  have hY : isSubstAction (semilinearSeriesAction₂ p act) (fun σ => Matrix.of (openActionMatrixEntry p act σ)) := fun _ _ => rfl
  refine isSenOperatorAtRadius_unique (semilinearSeriesAction₂ p act) (Ed := LogarithmicVectorField p N) (radius_pos_and_lt_one 0).1 le_rfl act.G (cocyclePadicComplexCoeff U) ?_ (hS.2.2.1 _ hrad)
    (hS'.2.2.1 _ hrad) (hS.2.2.2.2.2 0) (hS'.2.2.2.2.2 0)
  intro σ v hv i
  have h01 := radius_pos_and_lt_one (p := p) 0
  rw [← hcc] at hv h01 ⊢
  exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY h01.1 h01.2 U σ v hv i

theorem sen_trivial_module (hL : Lat p act N) :
    Sen p act N (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) 0 := by
  obtain ⟨T, hT⟩ := exists_sen_matrix p h 1 act N _ hL (AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.oMod_trivial_rank_one p act)
  have h1 := congrFun (senOperator_eigenvector_of_group hT 0 act.G_open (v := fun _ => 1) (fun _ => one_mem _) 0 fun σ _ => by
    simp only [semilinearVectorAction₂, cocycleOverPadicComplex, AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.inertia_action_map_one, zpow_zero, map_one, mul_one]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]) 0
  have h0 : T = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simpa [SenOperatorOnVectors, eulerDerivation_one, Matrix.mulVec, dotProduct] using h1
  rwa [h0] at hT

theorem senDerivation_eigenfunction_of_group (hL : Lat p act N) (k : ℕ) {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (w : ℤ)
    (hσ : ∀ σ ∈ K, semilinearSeriesAction₂ p act σ f = C (chi p (σ : padicAbsGaloisGroup p) ^ w) * f) : LogarithmicVectorField p N f = C (w : ℂ_[p]) * f := by
  have h1 := congrFun (senOperator_eigenvector_of_group (sen_trivial_module hL) k hK (v := fun _ => f) (fun _ => hf) w fun σ hs => by
    simp only [semilinearVectorAction₂, cocycleOverPadicComplex, hσ σ hs]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]) 0
  simpa [SenOperatorOnVectors] using h1

theorem diff_germ {act' : OpenInertiaAction p h} {U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    {H H' K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p))) (hKH : K ≤ H')
    (he : ∀ σ ∈ K, semilinearVectorAction₂ p act' U' σ = semilinearVectorAction₂ p act U σ) {r : ℝ} {v w : Fin R → padicComplexPowerSeries p h}
    (hd : hasSenDerivativeAtRadius p act r H U v w) : hasSenDerivativeAtRadius p act' r H' U' v w := by
  obtain ⟨hv, hw, Hv, hHv, -, hfix, hlim⟩ := hd
  refine ⟨hv, hw, Hv ⊓ K, hHv.inter hK, inf_le_right.trans hKH, fun σ hσ h1 => ?_, ?_⟩
  · rw [he σ hσ.2]
    exact hfix σ hσ.1 h1
  · refine (hlim.mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [he σ hσ.1.2]

variable {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))} {hle : G ≤ act.G}

theorem res_acZ {σ : padicInertiaSubgroup p} (hσ : σ ∈ G) : acZ p (restrictToOpenSubgroup act G hG hle) σ = acZ p act σ := by
  funext a j
  simp only [acZ, restrictToOpenSubgroup_mat hσ]

theorem res_actA {σ : padicInertiaSubgroup p} (hσ : σ ∈ G) : semilinearSeriesAction₂ p (restrictToOpenSubgroup act G hG hle) σ = semilinearSeriesAction₂ p act σ := by
  funext f
  simp only [semilinearSeriesAction₂, restrictToOpenSubgroup_mat hσ]

theorem res_actV {σ : padicInertiaSubgroup p} (hσ : σ ∈ G) :
    semilinearVectorAction₂ p (restrictToOpenSubgroup act G hG hle) U σ = semilinearVectorAction₂ p act U σ := by
  funext v
  simp only [semilinearVectorAction₂, res_actA hσ]

theorem weightForm_restrictToOpenSubgroup_iff (w : ℤ) (c : Fin h → ℂ_[p]) : WtF p (restrictToOpenSubgroup act G hG hle) w c ↔ WtF p act w c := by
  constructor
  · rintro ⟨K, hK, hKG, hc⟩
    exact ⟨K, hK, hKG.trans hle, fun σ hσ a => by rw [← hc σ hσ a, res_acZ (show σ ∈ G from hKG hσ)]⟩
  · rintro ⟨K, hK, -, hc⟩
    exact ⟨K ⊓ G, hK.inter hG, inf_le_right, fun σ hσ a => by rw [← hc σ hσ.1 a, res_acZ hσ.2]⟩

theorem lat_restrictToOpenSubgroup (hL : Lat p act N) : Lat p (restrictToOpenSubgroup act G hG hle) N := by
  obtain ⟨c, w, hc, hw⟩ := hL.2.2.2.1
  refine ⟨hL.1, fun σ a ha => ?_, fun a => ?_, ⟨c, w, hc, fun k => (weightForm_restrictToOpenSubgroup_iff _ _).2 (hw k)⟩,
    fun w c hc => hL.2.2.2.2 w c ((weightForm_restrictToOpenSubgroup_iff _ _).1 hc)⟩
  · by_cases hσ : σ ∈ G
    · rw [restrictToOpenSubgroup_mem hσ]
      exact hL.2.1 σ a ha
    · rw [restrictToOpenSubgroup_not hσ]
      exact ha
  · refine ((continuous_lattice_action hL a).comp continuous_subtype_val).congr fun σ => ?_
    rw [restrictToOpenSubgroup_mem (show (σ : padicInertiaSubgroup p) ∈ G from σ.2)]
    rfl

theorem omod_restrictToOpenSubgroup (hU : IsContinuousMatrixCocycle p act U) : IsContinuousMatrixCocycle p (restrictToOpenSubgroup act G hG hle) U :=
  ⟨hU.1, fun σ hσ τ hτ => by
    rw [restrictToOpenSubgroup_sub (show σ ∈ G from hσ)]
    exact hU.2.1 σ (hle hσ) τ (hle hτ), fun k => (hU.2.2 k).mono fun σ h1 hσ => h1 (hle hσ)⟩

theorem sen_res (hS : Sen p act N U T) : Sen p (restrictToOpenSubgroup act G hG hle) N U T := by
  refine ⟨lat_restrictToOpenSubgroup hS.1, omod_restrictToOpenSubgroup hS.2.1, hS.2.2.1, hS.2.2.2.1, fun σ hσ => ?_,
    fun k => ⟨fun v w hd => (hS.2.2.2.2.2 k).1 v w ?_, fun v hv ε hε => ?_⟩⟩
  · rw [res_actA (show σ ∈ G from hσ)]
    exact hS.2.2.2.2.1 σ (hle hσ)
  · exact diff_germ hG hle (fun σ hσ => (res_actV hσ).symm) hd
  · obtain ⟨n, a, u, hu, hlt⟩ := (hS.2.2.2.2.2 k).2 v hv ε hε
    exact ⟨n, a, u, fun l => (hu l).imp fun w hd => diff_germ hG le_rfl (fun σ hσ => res_actV hσ) hd, hlt⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
