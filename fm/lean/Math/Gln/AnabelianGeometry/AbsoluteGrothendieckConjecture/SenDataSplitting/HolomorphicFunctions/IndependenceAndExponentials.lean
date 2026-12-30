import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.DirectSumDecomposition

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]

theorem fn_fun_ind (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) :
    ∀ (r : ℝ) (n : ℕ) (y : Fin n → CC) (g : Fin n → PowerSeries CC), 0 < r → (∃ a : CC, ‖a‖ = r) →
      (∀ i, Conv r (g i)) → (∀ i j, i ≠ j → expConvergenceRadius p < r * ‖y i - y j‖) → ∑ i, es (y i) * g i = 0 → g = 0 := by
  intro r n y g hr _ hg hy h0
  funext i
  exact fn_indep (fn_padic io hio) hr n Finset.univ (by simp) y g (fun i _ => hg i)
    (fun i _ j _ hij => hy i j hij) h0 i (Finset.mem_univ i)

theorem conv_es_of_mul_norm_lt (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) :
    ∀ (r : ℝ) (y : CC), 0 < r → r * ‖y‖ < expConvergenceRadius p → Conv r (es y) :=
  fun _ _ hr hy => conv_es_of_extendsPadicNorm (fn_padic io hio) hr.le hy
end
end AbsoluteGrothendieck.W71.Fn
