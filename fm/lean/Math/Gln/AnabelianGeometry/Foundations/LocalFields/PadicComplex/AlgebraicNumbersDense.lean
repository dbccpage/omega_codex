import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.RationalPolynomialRoots
noncomputable section
namespace PadicSections.G.SectionDatumSenTheory
open Polynomial

theorem Dn_B_dense {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) : DenseRange ι := by
  have hd : DenseRange (algebraMap (PadicAlgCl l) ℂ_[l]) := by
    have := UniformSpace.Completion.denseRange_coe (α := PadicAlgCl l)
    convert this using 1
    ext x; exact (PadicComplex.coe_eq l x).symm
  rw [Metric.denseRange_iff] at hd ⊢
  intro z r hr
  obtain ⟨a, ha⟩ := hd z (r / 2) (by positivity)
  have hint : IsIntegral ℚ_[l] a := Algebra.IsIntegral.isIntegral a
  have hroot : aeval (algebraMap (PadicAlgCl l) ℂ_[l] a) (minpoly ℚ_[l] a) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  obtain ⟨g, -, -, c, -, hc⟩ := Dn_A_root ι (minpoly ℚ_[l] a) (minpoly.monic hint) _ hroot (r / 2) (by positivity)
  refine ⟨c, ?_⟩
  calc dist z (ι c) ≤ dist z (algebraMap (PadicAlgCl l) ℂ_[l] a) + dist (algebraMap (PadicAlgCl l) ℂ_[l] a) (ι c) :=
        dist_triangle _ _ _
    _ < r / 2 + r / 2 := by rw [dist_eq_norm (algebraMap _ _ a)]; gcongr
    _ = r := by ring

end PadicSections.G.SectionDatumSenTheory
