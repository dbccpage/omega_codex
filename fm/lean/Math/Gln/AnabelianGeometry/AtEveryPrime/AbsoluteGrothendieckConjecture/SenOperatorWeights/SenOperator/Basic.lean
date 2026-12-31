import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrixExistence

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem senOperator_eigenvector_of_group (hS : SenAtEveryPrime p act N U T) (k : ℕ) {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (w : ℤ)
    (hσ : ∀ σ ∈ K, semilinearVectorAction₂ p act U σ v = fun i => C (chi p (σ : padicAbsGaloisGroup p) ^ w) * v i) :
    SenOperatorOnVectors p N T v = fun i => C (w : ℂ_[p]) * v i :=
  ((hS.2.2.2.2.2 k).1 v _ (eig_diff (semilinearSeriesAction₂ p act) (radius_pos_and_lt_one k).1 (cocycleOverPadicComplex p U) (K := K ⊓ act.G)
    (hK.inter act.G_open) inf_le_right hv w fun σ hs => hσ σ hs.1)).symm

theorem sen_operator_matrix_unique {T' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hS : SenAtEveryPrime p act N U T) (hS' : SenAtEveryPrime p act N U T') :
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

theorem sen_trivial_module (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) :
    SenAtEveryPrime p act N (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) 0 := by
  obtain ⟨T, hT⟩ := exists_sen_matrix p h 1 act N _ hL (AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.oMod_trivial_rank_one p act)
  have h1 := congrFun (senOperator_eigenvector_of_group hT 0 act.G_open (v := fun _ => 1) (fun _ => one_mem _) 0 fun σ _ => by
    simp only [semilinearVectorAction₂, cocycleOverPadicComplex, AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.inertia_action_map_one, zpow_zero, map_one, mul_one]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]) 0
  have h0 : T = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simpa [SenOperatorOnVectors, eulerDerivation_one, Matrix.mulVec, dotProduct] using h1
  rwa [h0] at hT
variable {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))} {hle : G ≤ act.G}

theorem lat_restrictToOpenSubgroup (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p (restrictToOpenSubgroup act G hG hle) N := by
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

theorem sen_res (hS : SenAtEveryPrime p act N U T) : SenAtEveryPrime p (restrictToOpenSubgroup act G hG hle) N U T := by
  refine ⟨lat_restrictToOpenSubgroup hS.1, omod_restrictToOpenSubgroup hS.2.1, hS.2.2.1, hS.2.2.2.1, fun σ hσ => ?_,
    fun k => ⟨fun v w hd => (hS.2.2.2.2.2 k).1 v w ?_, fun v hv ε hε => ?_⟩⟩
  · rw [res_actA (show σ ∈ G from hσ)]
    exact hS.2.2.2.2.1 σ (hle hσ)
  · exact diff_germ hG hle (fun σ hσ => (res_actV hσ).symm) hd
  · obtain ⟨n, a, u, hu, hlt⟩ := (hS.2.2.2.2.2 k).2 v hv ε hε
    exact ⟨n, a, u, fun l => (hu l).imp fun w hd => diff_germ hG le_rfl (fun σ hσ => res_actV hσ) hd, hlt⟩

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
