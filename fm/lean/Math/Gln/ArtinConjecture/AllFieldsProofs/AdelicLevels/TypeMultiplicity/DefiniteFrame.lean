import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TypeMultiplicity.IsotypicVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace ArtinAllFieldsProofs.ConstituentLevelDimension
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem continuous_conjTransposeFrame_gl (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (w : Pl k) (h : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) :
    Continuous ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h) ∧ Continuous (UnitaryBaseChange.AdelicMatching.psU (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) h) := by
  have e : ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h : _ → _) =
      fun y => UnitaryBaseChange.DefiniteFrameBoxes.gw n unr w * UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n w y * (UnitaryBaseChange.DefiniteFrameBoxes.gw n unr w)⁻¹ :=
    funext fun y => UnitaryBaseChange.DefiniteFrameBoxes.gl_eq unr w y
  refine ⟨by rw [e]; exact (continuous_const.mul (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n w).continuous).mul continuous_const, ?_⟩
  have e' : UnitaryBaseChange.AdelicMatching.psU (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) h =
      fun g => (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n w).symm ((UnitaryBaseChange.DefiniteFrameBoxes.gw n unr w)⁻¹ * g * UnitaryBaseChange.DefiniteFrameBoxes.gw n unr w) := funext fun g => by
    refine (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n w).injective ?_
    rw [ContinuousMulEquiv.apply_symm_apply]
    have h' := UnitaryBaseChange.AdelicMatching.gl_psU_eq_self (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) h g
    rw [show (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h (UnitaryBaseChange.AdelicMatching.psU (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) h g) = _ from congrFun e _] at h'
    conv_rhs => rw [← h']
    group
  rw [e']
  exact (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n w).symm.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem good_of_irred_conjTransposeFrame_pull (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (w : Pl k) (h : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB)
    (σ : Rp (GLv (Fin (2 * n + 1)) w)) (sm : SymplecticTransfer.Smooth ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).pull h σ).π)
    (ir : SymplecticTransfer.Irred ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).pull h σ).π) : σ.Good := by
  refine ⟨fun y => ?_, ?_⟩
  · have e : {g | σ.π g y = y} =
        UnitaryBaseChange.AdelicMatching.psU (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) h ⁻¹' {x | ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).pull h σ).π x y = y} := by
      ext g
      show σ.π g y = y ↔ σ.π ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h (UnitaryBaseChange.AdelicMatching.psU (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) h g)) y = y
      rw [UnitaryBaseChange.AdelicMatching.gl_psU_eq_self]
    rw [e]; exact (sm y).preimage (continuous_conjTransposeFrame_gl unr so w h).2
  · exact ⟨ir.1, fun W hW => ir.2 W fun x y hy => hW _ y hy⟩

end ArtinAllFieldsProofs.ConstituentLevelDimension
