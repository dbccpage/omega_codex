import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.ModerateGrowth

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.LevelLogarithmicBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : AdelicAnalysis.St_cmp → BoundedContinuousModerateGrowth := by
  intro hcmp k _ _ 𝕜 _ ι _ A n i v hv ⟨C, hC⟩
  have hs : Continuous (A.s i) := by
    refine A.conti.comp (continuous_pi fun j => ?_)
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne h]; exact continuous_const
  have hI : Continuous (A.infinitePlaceEmbedding₃ i : GL (Fin n) 𝕜 → GL (Fin n) (EE k)) := by
    refine Continuous.units_map _ ?_
    show Continuous fun g : Matrix (Fin n) (Fin n) 𝕜 => (1 + (g - 1).map (A.s i) : Matrix (Fin n) (Fin n) (EE k))
    exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map hs)
  have hj : Continuous (jA A i : GL (Fin n) 𝕜 → G k n) := (hcmp k n).cont.2.1.comp hI
  refine ⟨0, fun g => ⟨hv.comp (continuous_const.mul hj), C, fun x D _ _ => ?_⟩⟩
  rw [pow_zero, mul_one]; exact hC _

end GeneralLinearForms.Proofs₂.LevelLogarithmicBound
