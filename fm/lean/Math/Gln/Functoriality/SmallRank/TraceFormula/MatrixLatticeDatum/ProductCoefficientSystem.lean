import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SymmetricSpace
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
open Matrix
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] {d : I → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (complexGLSymmetricSpace N).CoefficientSystem (δ i))
theorem generalLinearSymmetricSpace_sign (N : ℕ) (I : Type) : ∀ _ : I, (complexGLSymmetricSpace N).s = -1 := fun _ => rfl
abbrev symP (N : ℕ) (I : Type) [Fintype I] [LinearOrder I] : Sym (I → GL (Fin N) ℂ) (I → Matrix (Fin N) (Fin N) ℂ)
    (Σₗ _ : I, Sy.ιP N) (Σ _ : I, Sy.ιK N) :=
  Sym.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I)
def matrixCoordsCLM (N : ℕ) (I : Type) [Fintype I] : (I → Fin N → Fin N → ℂ) →L[ℝ] (I → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F i => Matrix.of (F i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem generalLinearSymmetricSpaceData_pi (hII : ∀ i, (w i).I * (w i).I = 1)
    (htr : ∀ i g, ((w i).I * (w i).W g).trace = (ξ i ((complexGLSymmetricSpace N).θ g * g)).trace) :
    GeneralLinearSymmetricSpaceData ξ (symP N I) (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) w) where
  K k := (Sym.pi_mem_K (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I)).trans (forall_congr' fun i => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact)
  θ x i := rfl
  s := rfl
  ell k hk hs := Sym.pi_ell _ _ _ _ k fun i => complexGLSymmetricSpace_elliptic_of_separable (k i) (((Sym.pi_mem_K _ _ _ _).1 hk) i) (hs i)
  tr x := (Sym.CoefficientSystem.pi_trace (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) w x).trans
    (Finset.prod_congr rfl fun i _ => htr i (x i))
  II := Sym.CoefficientSystem.pi_intertwiner_mul_self _ _ _ _ w hII
  r := ⟨matrixCoordsCLM N I, (matrixCoordsCLM N I).contDiff, fun x => rfl⟩
end UnitaryBaseChange
