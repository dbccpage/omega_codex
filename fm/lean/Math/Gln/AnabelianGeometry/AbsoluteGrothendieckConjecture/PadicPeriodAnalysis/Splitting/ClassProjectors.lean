import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ClassProjectorPolynomials

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem MvPowerSeries Filter Topology

noncomputable section

theorem classProjectorsPolynomialLimit_thm : classProjectorsPolynomialLimit := by
  intro p C' _ _ g G _ _ actC act d hb hS B ι _ X E hdata x r hrad ε hε
  classical
  obtain ⟨hpr, hcomp, halg, -, -, -⟩ := hb
  have hp : 0 < p := hpr.pos
  have hr := pos_of_mem_admissibleNormRadii hp hrad
  have hd : derivationBoundAtRadius d r := derivationBoundAtRadius_of_star hS hrad
  obtain ⟨lam, hlam, hP⟩ := class_poly_choice X x (t := (p : ℝ)) (by exact_mod_cast hp)
    (Finset.univ.filter (fun i => ‖X i - x‖ ≤ (p : ℝ)))
    (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  obtain ⟨C, hC0, hC⟩ := class_reduce B hp hdata hr hrad hd lam hlam
    (Finset.univ.filter (fun i => ‖X i - x‖ ≤ (p : ℝ)))
  obtain ⟨P, hPb⟩ := hP (ε / (C + 1)) (by positivity)
  refine ⟨P, fun w hw => ?_⟩
  refine (hC P (ε / (C + 1)) (by positivity) hPb w hw).trans ?_
  have hv := vectorGaussNorm_nonneg₄ r w
  have h1 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 hv

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
