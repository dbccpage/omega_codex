import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.OnePlaceStage
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.ProductFunctions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ClassicalVectors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx)
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {k : Type} [Field k] [NumberField k]
  {Q : Quad p k 𝔈} {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] [Algebra k L] {F : Model 𝔈 K}

def numIdx (𝔰 : OneStage Q L F) (N : ℕ) [NeZero N] : Idx (fun _ : Unit => F) N ≃ Fin (dimX L N) :=
  Fintype.equivFinOfCardEq (𝔰.card_idx N)

def eb (𝔰 : OneStage Q L F) (N : ℕ) [NeZero N] : Module.Basis (Fin (dimX L N)) k (SquareMatrix₁₃ N L) :=
  (𝔰.basis N).reindex (numIdx 𝔰 N)

def form (𝔰 : OneStage Q L F) (N : ℕ) [NeZero N] (ψ : Fin (dimX L N) → k → ℤ) : Pole p (Idx (fun _ : Unit => F) N) → Witt p :=
  apt (𝔰.flag (prodFun p (eb 𝔰 N) ψ)) (eb 𝔰 N)

end ArtinAllFieldsProofs.GammaKernelAssembly
