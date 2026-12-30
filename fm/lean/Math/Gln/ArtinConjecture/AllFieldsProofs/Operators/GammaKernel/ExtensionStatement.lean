import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open Filter
open ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx)

def NodeExt : Prop := ∀ {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}
  {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] [Algebra k L]
  (𝔰 : OneStage Q L F) (a b : ℕ) [NeZero a] [NeZero b] (ψ₁ : Fin (dimX L a) → k → ℤ) (ψ₂ : Fin (dimX L b) → k → ℤ),
  (∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ₁ i)) → (∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ₂ i)) →
  ∃ φ : SquareMatrix₁₃ (a + b) L → Witt p, (∀ U ∈ inner k ((eb 𝔰 a).prod (eb 𝔰 b)), Good 𝔰.cut {U} φ) ∧
    ∀ᶠ n in big p, ∃ N : ℕ, ¬ p ∣ N ∧
      ∀ l, ratTerm p n φ l = (N : Witt p) * (prodFun p (eb 𝔰 a) ψ₁ l.1 * prodFun p (eb 𝔰 b) ψ₂ l.2)

end ArtinAllFieldsProofs.GammaKernelAssembly
