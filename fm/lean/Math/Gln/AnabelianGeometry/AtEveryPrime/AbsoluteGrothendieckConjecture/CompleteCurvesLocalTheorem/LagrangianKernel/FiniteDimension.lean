import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.FiniteDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.LineCoordinates

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem finiteDimensional_Kx₂_atEveryPrime : FiniteDimensional D.K D.Kx := by
  obtain ⟨N, xs, ws, hw, hi, hs⟩ := D.eb
  have := FiniteDimensional.span_of_finite D.K (Set.finite_range fun i => es (D.x - xs i) • wg D.cu0 (ws i))
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span D.K (Set.range fun i => es (D.x - xs i) • wg D.cu0 (ws i))) (Submodule.span_le.2 ?_)
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨c, f, hc, hf⟩ := hs v hv.2.1
  obtain ⟨κ, hκ⟩ := exists_wedge_cu0_eq_sum_es_smul_atEveryPrime D hw hi hv.2.2 hc hf
  rw [hκ]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← PowerSeries.smul_eq_C_mul, smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
