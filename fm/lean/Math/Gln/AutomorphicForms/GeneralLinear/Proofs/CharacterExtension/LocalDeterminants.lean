import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterExtensionDeterminants
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rx

variable {k : Type} [Field k] [NumberField k]

theorem pinf_det_eq_det_ginf (g : G k 1) : pinf (GeneralLinearGroup.det g).val = (glInfiniteComponent g).val.det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem localComponent_det₂ (v : Pl k) (g : G k 1) : pv v (GeneralLinearGroup.det g).val = (gv v g).val.det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem components_det_finitePlace_scalar (C : AdelicGLComponentProperties k 1) (v : Pl k) (t : (v.adicCompletion k)ˣ) :
    pinf (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)).val = 1 ∧
    pv v (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)).val = t.val ∧
    ∀ w ≠ v, pv w (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)).val = 1 := by
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · rw [pinf_det_eq_det_ginf, (C.jF v _).1]; simp
  · rw [localComponent_det₂, (C.jF v _).2.1]; simp [blockScalarDiagonal]
  · rw [localComponent_det₂, (C.jF v _).2.2 w hw]; simp

end GeneralLinearForms.Proofs₂.CharacterExtensionDeterminants
