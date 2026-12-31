import Gln.ArtinConjecture.AllFields.EveryField.Operators.KappaSymmetry.Main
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
  [Algebra (Witt p) Λ] [Agree p Λ] {k : Type} [Field k] [NumberField k]

theorem kappa_swap (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p) : ∃ u : ℤˣ, ∀ U, kappa F s b a S Λ (Prod.swap ⁻¹' U) = u • kappa F s a b S Λ U :=
  ⟨1, fun U => (KappaSymmetry.kappa_symm F s S Q root U).trans (one_smul ..).symm⟩

end ArtinAllFields.EF.Op
