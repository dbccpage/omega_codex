import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.BigCellSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionContinuityFromLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

theorem main : AdelicAnalysis.St_cmp → ContinuousOfLevelOfArchimedean := by
  intro hc k _ _ n M F hL hy
  have C := hc k n
  rw [continuous_iff_continuousAt]
  intro g₀
  have key : ∀ h : G k n, Near Set.univ 1 M h → F (g₀ * h) = F (g₀ * jE (glInfiniteComponent h)) := by
    intro h hh
    have e : g₀ * h = g₀ * jE (glInfiniteComponent h) * ((jE (glInfiniteComponent h))⁻¹ * h) := by group
    rw [e]
    refine hL _ _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · rw [map_mul, map_inv, (C.jE _).1]; simp
    · rw [map_mul, map_inv, (C.jE _).2 v, inv_one, one_mul]; exact hh.2.2 v
  have c1 : ContinuousAt (fun h : G k n => F (g₀ * jE (glInfiniteComponent h))) 1 := ((hy g₀).comp C.cont.1).continuousAt
  have c2 : ContinuousAt (fun h : G k n => F (g₀ * h)) 1 := by
    refine c1.congr ?_
    filter_upwards [C.opn 1 M one_pos] with h hh
    exact (key h hh).symm
  have c3 : ContinuousAt (fun g : G k n => g₀⁻¹ * g) g₀ := (continuous_const.mul continuous_id).continuousAt
  have c4 : ContinuousAt (fun h : G k n => F (g₀ * h)) (g₀⁻¹ * g₀) := by rw [inv_mul_cancel]; exact c2
  have := ContinuousAt.comp (f := fun g : G k n => g₀⁻¹ * g) (g := fun h : G k n => F (g₀ * h)) c4 c3
  refine this.congr (Eventually.of_forall fun g => ?_)
  simp

end GeneralLinearForms.Proofs₂.SectionContinuityFromLevel
