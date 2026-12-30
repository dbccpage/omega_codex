import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ElementsAtInfinity

namespace GeneralLinearForms.Proofs₂.ConvolutionCommutationFinitePlaces
open GeneralLinearForms.ArchimedeanModels

open GeneralLinearForms.RankinSelbergDefinitions in
theorem main : GeneralLinearForms.AdelicAnalysis.St_cmp → FiniteAndInfiniteElementsCommute := by
  intro cmp k _ _ n y x hy
  have h := cmp k n
  refine h.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, hy, (h.jE x).1, one_mul, mul_one]
  · rw [map_mul, map_mul, (h.jE x).2 v, one_mul, mul_one]

end GeneralLinearForms.Proofs₂.ConvolutionCommutationFinitePlaces
