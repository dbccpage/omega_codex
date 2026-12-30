import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModulusAtPlace
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem main : AdelicAnalysis.St_bas → ModulusWithGivenComponent := by
  intro hbas k _ _ v t ht ht1
  have B := hbas k
  have ev1 : ∀ s : v.adicCompletion k, ∀ᶠ w in cofinite, ‖(Function.update (fun w : Pl k => (1 : w.adicCompletion k)) v s) w‖ ≤ 1 := fun s => by
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton v).subset fun w hw => ?_)
    by_contra hne
    apply hw
    rw [Function.update_of_ne hne, norm_one]
  obtain ⟨x, hx1, hx2⟩ := B.ex 1 _ (ev1 t)
  obtain ⟨y, hy1, hy2⟩ := B.ex 1 _ (ev1 t⁻¹)
  have hxy : x * y = 1 := by
    refine B.ext _ _ (by rw [map_mul, hx1, hy1, map_one, mul_one]) fun w => ?_
    rw [map_mul, hx2, hy2, map_one]
    by_cases h : w = v
    · subst h; rw [Function.update_self, Function.update_self, mul_inv_cancel₀ ht]
    · rw [Function.update_of_ne h, Function.update_of_ne h, mul_one]
  refine ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, ⟨hx1, fun w => ?_, fun w hw => ?_⟩, ?_⟩
  · show ‖pv w x‖ ≤ 1
    rw [hx2]
    by_cases h : w = v
    · subst h; rw [Function.update_self]; exact ht1
    · rw [Function.update_of_ne h, norm_one]
  · show ‖pv w x‖ = 1
    rw [hx2, Function.update_of_ne (by simpa using hw), norm_one]
  · show pv v x = t
    rw [hx2, Function.update_self]

end GeneralLinearForms.Proofs₂.ModulusAtPlace
