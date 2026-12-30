import Gln.GaussianModel.Cohomology.Rank.DimensionComplete

noncomputable section
namespace GaussianCohomology
open RamanujanBound CategoryTheory

section
variable (R : Type) [Ring R] [Norm R] [Neumann R]

@[irreducible] def Neumann.chosenLength : {_l : BigLength R // ∀ M : ModuleCat.{0} R, elen M = Dimension.tot R M} := Classical.indefiniteDescription _ (exists_bigLength R)

instance (priority := 90) Neumann.bigLength : BigLength R := (Neumann.chosenLength R).1

def rdim (M : Type) [AddCommGroup M] [Module R M] : ℝ := (moduleLength R M).toReal

class FinDim (M : Type) [AddCommGroup M] [Module R M] : Prop where
  ne_top : moduleLength R M ≠ ⊤

variable {R}

def linearMapRealRank {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : ℝ := rdim R f.range

def mrank {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ R) : ℝ := linearMapRealRank A.vecMulLinear

end

structure NeumannAlg (k : Type) [CommRing k] where of ::
  carrier : Type
  [ring : Ring carrier]
  [norm : Norm carrier]
  [neumann : Neumann carrier]
  [algebra : Algebra k carrier]

attribute [instance] NeumannAlg.ring NeumannAlg.norm NeumannAlg.neumann NeumannAlg.algebra
attribute [coe] NeumannAlg.carrier

instance {k : Type} [CommRing k] : CoeSort (NeumannAlg k) Type := ⟨NeumannAlg.carrier⟩

@[ext] structure Pairing (k R Λ N : Type) [CommRing k] [Ring R] [Ring Λ] [Ring N] [Algebra k R] [Algebra k Λ] [Algebra k N] where
  left : R →ₐ[k] N
  right : Λ →ₐ[k] N
  commute (x : R) (y : Λ) : Commute (left x) (right y)

structure Wild (k R : Type) [CommRing k] [Ring R] [Algebra k R] where
  Λ : NeumannAlg k
  Joint : NeumannAlg k
  pair : Pairing k R Λ Joint

instance {k R : Type} [CommRing k] [Ring R] [Algebra k R] : CoeSort (Wild k R) Type := ⟨fun W => W.Λ⟩

namespace Pairing
variable {k R Λ N R' Λ' N' : Type} [CommRing k] [Ring R] [Ring Λ] [Ring N] [Algebra k R] [Algebra k Λ] [Algebra k N]
  [Ring R'] [Ring Λ'] [Ring N'] [Algebra k R'] [Algebra k Λ'] [Algebra k N'] (P : Pairing k R Λ N)

@[simps] def symm : Pairing k Λ R N := ⟨P.right, P.left, fun _ _ => (P.commute ..).symm⟩
@[simps] def map (φ : N →ₐ[k] N') : Pairing k R Λ N' := ⟨φ.comp P.left, φ.comp P.right, fun _ _ => (P.commute ..).map φ⟩
@[simps] def comap (φ : R' →ₐ[k] R) (ψ : Λ' →ₐ[k] Λ) : Pairing k R' Λ' N := ⟨P.left.comp φ, P.right.comp ψ, fun _ _ => P.commute ..⟩

variable (k R) in
@[simps] def unit : Pairing k R k R := ⟨.id k R, Algebra.ofId k R, fun x c => (Algebra.commutes c x).symm⟩

abbrev wild [Norm Λ] [Neumann Λ] [Norm N] [Neumann N] : Wild k R := ⟨.of Λ, .of N, P⟩

end Pairing
end GaussianCohomology
