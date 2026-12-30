import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.OperatorProducts

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (j : ℕ)

theorem mem_relationSpanModOrder_iff {x : Fin M.R → padicComplexPowerSeries p M.h} : x ∈ relationSpanModOrder p M ζ j ↔ ∃ c : Fin M.f → padicComplexPowerSeries p M.h, ∀ r,
    x r - ∑ k, c k * shift p ζ (zA p (M.ρ k r)) ∈ seriesOrderGeIdeal p M.h j := by
  refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => Submodule.subset_span ⟨c, fun r I hI => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx => exact hx.imp fun c hc r I hI => by rw [map_sub, hc r I hI, sub_self]
    | zero => exact ⟨0, fun r => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      refine ⟨c + d, fun r => ?_⟩
      convert add_mem (hc r) (hd r) using 1
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    | smul a x _ hx =>
      obtain ⟨c, hc⟩ := hx
      refine ⟨fun k => C a * c k, fun r => ?_⟩
      convert Ideal.mul_mem_left _ (C a) (hc r) using 1
      simp only [Pi.smul_apply, smul_eq_C_mul, mul_sub, Finset.mul_sum, mul_assoc]
  · have := hc r I hI
    rwa [map_sub, sub_eq_zero] at this

variable {ζ} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)
include hζ

theorem shift_senOperator {v : Fin M.R → padicComplexPowerSeries p M.h} (hv : ∀ r, v r ∈ openDiscConvergentSubring p M.h) (r : Fin M.R) :
    shift p ζ (SenOperatorOnVectors p M.N M.T v r) = SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) (fun r => shift p ζ (v r)) r := by
  have hT : ∀ l, M.T r l ∈ openDiscConvergentSubring p M.h := fun l s hs => M.T_hol s hs r l
  simp only [SenOperatorOnVectors, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [shift_add_of_mem_openDisc hζ (discEuler_mem_H _ (hv r)) (sum_mem fun l _ => mul_mem (hT l) (hv l)), shift_discEuler_comm _ hζ (hv r),
    shift_sum_of_mem_openDisc hζ _ fun l => mul_mem (hT l) (hv l)]
  simp only [fun l => shift_mul_of_mem_openDisc hζ (hT l) (hv l)]

theorem senOperatorLinearMap_mem_relationSpanModOrder {x : Fin M.R → padicComplexPowerSeries p M.h} (hx : x ∈ relationSpanModOrder p M ζ j) :
    senOperatorLinearMap₂ M.N (M.T.map (shift p ζ)) x ∈ relationSpanModOrder p M ζ j := by
  obtain ⟨c, hc⟩ := (mem_relationSpanModOrder_iff M ζ j).1 hx
  choose a ha using M.ρ_th
  have h1 : ∀ k r, SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) (fun r => shift p ζ (zA p (M.ρ k r))) r =
      (1 + ∑ j, C (a k j) * logOneAddX₂ p j) * shift p ζ (zA p (M.ρ k r)) := fun k r => by
    rw [← shift_senOperator M hζ fun r => zA_mem_H _, SenOperatorOnVectors, ha, shift_mul_of_mem_openDisc hζ (add_mem (one_mem _) (sum_log_mem_H _))
      (zA_mem_H _), shift_add_of_mem_openDisc hζ (one_mem _) (sum_log_mem_H _), shift_sum_log hζ, ← map_one C, torsionShift_C₃]
  refine (mem_relationSpanModOrder_iff M ζ j).2 ⟨fun k => LogarithmicVectorField p M.N (c k) + c k * (1 + ∑ j, C (a k j) * logOneAddX₂ p j), fun r => ?_⟩
  have h2 := add_mem (matrixDerivation_mem_seriesOrderGeIdeal M.N (hc r)) (sum_mem fun l (_ : l ∈ Finset.univ) =>
    Ideal.mul_mem_left _ (shift p ζ (M.T r l)) (hc l))
  convert h2 using 1
  simp only [add_mul, mul_assoc, ← h1]
  show SenOperatorOnVectors p _ _ _ _ - _ = _
  simp only [SenOperatorOnVectors, Matrix.mulVec, dotProduct, Matrix.map_apply, discEuler_sub, discEuler_sum, discEuler_mul, mul_sub, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k l => c k * (shift p ζ (M.T r l) * shift p ζ (zA p (M.ρ k l))))]
  simp only [mul_left_comm (c _)]
  ring

omit hζ in
theorem semisimpleJetsOfEigenspan_holds : semisimpleJetsOfEigenspan p := by
  rintro M ζ hζ j ⟨n, u, w, hu, hs⟩
  refine ⟨(List.ofFn w).dedup, List.nodup_dedup _, fun v => ?_⟩
  obtain ⟨a, ha⟩ := hs v
  have := foldr_sub_smul_mem_of_eigenvectors_mod (senOperatorLinearMap₂ M.N (M.T.map (shift p ζ))) _ (fun x => senOperatorLinearMap_mem_relationSpanModOrder M j hζ) (List.ofFn w).dedup u w
    (fun i => List.mem_dedup.2 (List.mem_ofFn.2 ⟨i, rfl⟩))
    (fun i => by rw [← Int.cast_smul_eq_zsmul (padicComplexPowerSeries p M.h)]; exact hu i) v a ha
  obtain ⟨c, hc⟩ := (mem_relationSpanModOrder_iff M ζ j).1 this
  refine ⟨c, fun r I hI => ?_⟩
  have h1 := hc r I hI
  rw [map_sub, sub_eq_zero] at h1
  simp only [bind_pure_comp, List.map_eq_map, List.foldr_map, Int.cast_smul_eq_zsmul]
  exact h1

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
