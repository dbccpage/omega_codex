import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.GodementJacquet.InvertibleMatrixNeighbourhood
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] {n : ℕ}

lemma near_unit (x : Mx n K) (hx : IsUnit (of x)) (O : Set (GL (Fin n) K)) (hO : IsOpen O) (hxO : hx.unit ∈ O) :
    ∀ᶠ y in 𝓝 x, ∃ hy : IsUnit (of y), hy.unit ∈ O := by
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  have hdet : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hx).ne_zero
  have hc : ContinuousAt (fun y : Mx n K => ((of y : Matrix (Fin n) (Fin n) K), MulOpposite.op (of y)⁻¹)) x := by
    refine ContinuousAt.prodMk continuousAt_id ?_
    exact MulOpposite.continuous_op.continuousAt.comp
      (continuousAt_matrix_inv (of x) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet))
  have hE : (fun y : Mx n K => ((of y : Matrix (Fin n) (Fin n) K), MulOpposite.op (of y)⁻¹)) x ∈ O' := by
    have h0 : Units.embedProduct _ hx.unit ∈ O' := hxO
    simpa [Matrix.coe_units_inv] using h0
  have h1 := hc.preimage_mem_nhds (hO'.mem_nhds hE)
  have h2 : ∀ᶠ y in 𝓝 x, (of y).det ≠ 0 :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) K => y.det).continuousAt.eventually_ne hdet
  filter_upwards [h1, h2] with y hy1 hy2
  have hu : IsUnit (of y) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hy2)
  refine ⟨hu, ?_⟩
  show Units.embedProduct _ hu.unit ∈ O'
  simpa [Matrix.coe_units_inv] using hy1

end

end GeneralLinearForms.GodementJacquet.InvertibleMatrixNeighbourhood
