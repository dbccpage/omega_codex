import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HeckeEigenvalues.SphericalComponent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
open NumberField
noncomputable section
namespace ArtinAllFieldsProofs.SphericalHeckeFrame
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem unitaryElementAtSplitPlace_eq {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (Z : UnitaryBaseChange.Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {w : AdelicSymplecticBasics.Pl k}
    (hw : w ∉ Z.SB) (x : AutomorphicComparison.GLv (Fin (2 * n + 1)) w) : unitaryElementAtSplitPlace Z w hw x = el Z hw x := rfl

theorem hecke_Z {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (Z : UnitaryBaseChange.Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))
    {M : AutomorphicComparison.Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))} {N : Submodule ℂ M.Y}
    {σ : ∀ w : AdelicSymplecticBasics.Pl k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * n + 1)) w)} {w : AdelicSymplecticBasics.Pl k} (hw : w ∉ Z.SB)
    (hU : IsConstituentWithLocalComponents Z M N σ) (hc : UnitaryLift.cP w ≠ w)
    (h0 : ∃ y ∈ N, y ≠ 0 ∧ ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace Z w hw x) y = y) :
    (σ w).Sph ∧ (AutomorphicTensorProduct.sat (σ w)).card = 2 * n + 1 ∧
      ∀ y ∈ N, (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace Z w hw x) y = y) →
        ∀ j ≤ 2 * n + 1, ∀ J : Finset (AutomorphicComparison.GLv (Fin (2 * n + 1)) w),
          (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j) J →
            HcD Z M w hw J y = UnitaryTraceFormula.ev w (2 * n + 1) j (AutomorphicTensorProduct.sat (σ w)) • y) ∧
          (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j)⁻¹ J →
            HcD Z M w hw J y = UnitaryTraceFormula.ev w (2 * n + 1) j ((AutomorphicTensorProduct.sat (σ w)).map (·⁻¹)) • y) := by
  simp only [unitaryElementAtSplitPlace_eq] at h0
  simp only [HcD, unitaryElementAtSplitPlace_eq]
  exact hecke_gen Z hw hc hU.1 (hU.2 w hw hc) h0

theorem heckeD : HeckeD := by
  intro k _ _ n unr so l M i N σ w hw hn hAF hM hU hc
  exact hecke_Z (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) hw hU hc

end ArtinAllFieldsProofs.SphericalHeckeFrame
