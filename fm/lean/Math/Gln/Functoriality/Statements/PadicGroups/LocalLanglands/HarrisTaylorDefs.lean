import Gln.Functoriality.Statements.Statements.LocalLanglands.HarrisTaylor
import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
open LocalCorrespondence LocalCorrespondence.LF SymmetricPowerDeduction.Loc
noncomputable section
namespace LocalCorrespondence
def GaloisLFactorsDetermineParameter : Prop := ∀ (pt : WeilDeligneTheory.Pt) (φ φ' : WeilDeligneTheory.Par pt), parameterDim φ = parameterDim φ' →
  (∀ ψ : WeilDeligneTheory.Par pt, parameterDim ψ < parameterDim φ → ∀ s, ParameterLFactorInv (tenP φ ψ) s = ParameterLFactorInv (tenP φ' ψ) s) →
  φ = φ' ∨ (∃ a t, φ = {((a, 0), t)}) ∧ ∃ a t, φ' = {((a, 0), t)}
def EssSquareIntegrableIffRec : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → ∀ x n (σ : Irr x n) t, σ.EssSq t ↔ (r x n σ).IsEssentiallyDiscreteParameter t
def HTa : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → IsHarrisTaylorCorrespondence a ε r
def HTb : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → Unique a ε r
def HTf : Prop := ∀ (x : LF) (D : Ms x) n m (π : Irr x n) (π' : Irr x m),
  ∃! f : (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ), FacAll D π π' f.1 f.2.1 f.2.2
end LocalCorrespondence
end
