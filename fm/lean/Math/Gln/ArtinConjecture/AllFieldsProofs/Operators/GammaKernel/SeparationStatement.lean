import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx)
open ArtinSoluble.C.Rec (Pole)

def NodeSep : Prop := ∀ {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}
  {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] [Algebra k L]
  (𝔰 : OneStage Q L F) (a b : ℕ) [NeZero a] [NeZero b], OneVariableSeparation 𝔰 →
  ∀ t : (Pole p (Idx (fun _ : Unit => F) a) × Pole p (Idx (fun _ : Unit => F) b)) →₀ Witt p, (∃ β, IsUnit (t β)) →
    ∃ (ψ₁ : Fin (dimX L a) → k → ℤ) (ψ₂ : Fin (dimX L b) → k → ℤ), (∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ₁ i)) ∧
      (∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ₂ i)) ∧
      ‖t.sum fun β c => (c : ℂ_[p]) * ((form 𝔰 a ψ₁ β.1 : ℂ_[p]) * form 𝔰 b ψ₂ β.2)‖ = 1

end ArtinAllFieldsProofs.GammaKernelAssembly
