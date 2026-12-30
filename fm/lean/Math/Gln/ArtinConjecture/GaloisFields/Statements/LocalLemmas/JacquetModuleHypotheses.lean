import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs
open LocalCorrespondence (WD)
def JacComm : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → i ≤ n → ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ),
  IsChi c ϖ χ → ∃ T : GL (Fin n) x.K → Module.End ℂ (JacquetModuleEigenspace σ i χ),
    (∀ l, (∃ j, l = lp j ϖ ∨ l = lm i j ϖ) → ∀ y : JacquetModuleEigenspace σ i χ, ((T l y : JacquetModuleEigenspace σ i χ) : Jac σ i) = hkQ σ i χ l y) ∧
    ∀ l l', (∃ j, l = lp j ϖ ∨ l = lm i j ϖ) → (∃ j, l' = lp j ϖ ∨ l' = lm i j ϖ) → T l * T l' = T l' * T l
def DecEx : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : WD x n), Nonempty (Dec V)
def WeilRepCompletelyReducible : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : WD x n) (S : Submodule ℂ (Fin n → ℂ)), (∀ w y, y ∈ S → V.ρ w *ᵥ y ∈ S) →
  ∃ S' : Submodule ℂ (Fin n → ℂ), (∀ w y, y ∈ S' → V.ρ w *ᵥ y ∈ S') ∧ IsCompl S S'
def JacquetLemmaOfDecomposition : Prop := JacCut → JacComm → DecEx → WeilRepCompletelyReducible → L4
end ArtinGalois.ParahoricJacquetModule
