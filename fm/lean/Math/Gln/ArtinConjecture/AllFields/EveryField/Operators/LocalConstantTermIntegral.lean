import Gln.ArtinConjecture.AllFields.EveryField.Operators.ClassicalVectors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EisensteinDifferentials
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelAssembly.Main
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ} (a b : ℕ)
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem exists_gamma {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) :
    ∃ γ : Pole p (F.Idx a) × Pole p (F.Idx b) → Pole p (F.Idx (a + b)) → Witt p, (∀ β, IsRow F s β (γ β)) ∧ ∀ α, Tendsto (γ · α) cofinite (𝓝 0) :=
  ArtinAllFieldsProofs.GammaKernelAssembly.gamma_of_nodes ArtinAllFieldsProofs.PoleSeparation.nodeSep ArtinAllFieldsProofs.BlockIntegralLattice.nodeExt ArtinAllFieldsProofs.WittBasisExpansion.nodeRetract F s a b Q

end ArtinAllFields.EF.Op
