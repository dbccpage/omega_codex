import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.ContinuousExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.EquivariantFunctionalsStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Filter Topology Polynomial

variable {L : Type*} [NontriviallyNormedField L]

theorem isAlgebraic_smul_of_fixes_subfield {G : Type*} [Group G] [MulSemiringAction G L] {K' : Subfield L} (σ : G)
    (hfix : ∀ x ∈ K', σ • x = x) {κ : L} (hκ : IsAlgebraic K' κ) : IsAlgebraic K' (σ • κ) := by
  obtain ⟨P, hP0, hP⟩ := hκ
  refine ⟨P, hP0, ?_⟩
  rw [aeval_eq_sum_range] at hP ⊢
  simp_rw [Algebra.smul_def] at hP ⊢
  have := congrArg (fun z => σ • z) hP
  simp only [smul_zero, Finset.smul_sum, smul_mul', smul_pow'] at this
  rw [← this]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  exact (hfix _ (P.coeff i).2).symm

theorem isometry_cont {G : Type*} [Group G] [MulSemiringAction G L]
    (hiso : ∀ (σ : G) (x : L), ‖σ • x‖ = ‖x‖) (σ : G) : Continuous (fun x : L => σ • x) := by
  have : Isometry (fun x : L => σ • x) := by
    refine Isometry.of_dist_eq (fun a b => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, hiso]
  exact this.continuous

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
