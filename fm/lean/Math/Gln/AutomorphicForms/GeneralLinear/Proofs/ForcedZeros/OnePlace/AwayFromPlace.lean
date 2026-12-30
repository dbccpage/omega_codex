import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.CompactMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.SupportDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem awayFromPlace_mul_localEmbedding (v : Pl k) (g : G k m) : awayFromPlace v g * finitePlaceEmbedding v (gv v g) = g := by unfold awayFromPlace; rw [inv_mul_cancel_right]

theorem localComponent_ofv_eq_one (hC : AdelicGLComponentProperties k m) (v : Pl k) (g : G k m) : gv v (awayFromPlace v g) = 1 := by
  unfold awayFromPlace; rw [map_mul, map_inv, (hC.jF v _).2.1, mul_inv_cancel]

theorem localComponent_awayFromPlace_of_ne (hC : AdelicGLComponentProperties k m) (v u : Pl k) (hu : u ≠ v) (g : G k m) : gv u (awayFromPlace v g) = gv u g := by
  unfold awayFromPlace; rw [map_mul, map_inv, (hC.jF v _).2.2 u hu, inv_one, mul_one]

theorem archComponent_ofv (hC : AdelicGLComponentProperties k m) (v : Pl k) (g : G k m) : glInfiniteComponent (awayFromPlace v g) = glInfiniteComponent g := by
  unfold awayFromPlace; rw [map_mul, map_inv, (hC.jF v _).1, inv_one, mul_one]

theorem awayFromPlace_ext (hC : AdelicGLComponentProperties k m) (v : Pl k) (x x' : G k m) (h1 : glInfiniteComponent x = glInfiniteComponent x') (h2 : ∀ u, u ≠ v → gv u x = gv u x') : awayFromPlace v x = awayFromPlace v x' := by
  apply hC.ext
  · rw [archComponent_ofv hC, archComponent_ofv hC, h1]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [localComponent_ofv_eq_one hC, localComponent_ofv_eq_one hC]
    · rw [localComponent_awayFromPlace_of_ne hC v u hu, localComponent_awayFromPlace_of_ne hC v u hu, h2 u hu]

theorem awayFromPlace_mul (hC : AdelicGLComponentProperties k m) (v : Pl k) (x y : G k m) : awayFromPlace v (x * y) = awayFromPlace v x * awayFromPlace v y := by
  apply hC.ext
  · rw [map_mul, archComponent_ofv hC, archComponent_ofv hC, archComponent_ofv hC, map_mul]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [map_mul, localComponent_ofv_eq_one hC, localComponent_ofv_eq_one hC, localComponent_ofv_eq_one hC, mul_one]
    · rw [map_mul, localComponent_awayFromPlace_of_ne hC v u hu, localComponent_awayFromPlace_of_ne hC v u hu, localComponent_awayFromPlace_of_ne hC v u hu, map_mul]

theorem awayFromPlace_eq_self_of_component_eq_one (hC : AdelicGLComponentProperties k m) (v : Pl k) (x : G k m) (h : gv v x = 1) : awayFromPlace v x = x := by
  unfold awayFromPlace; rw [h, map_one, inv_one, mul_one]

end GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v
