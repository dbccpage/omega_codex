import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ModularitySatoTateStatement
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.Ordinary
open NumberField IsDedekindDomain Filter Valued
noncomputable section
namespace SerreParallelWeightTwo
open GT TotallyRealEllipticStatement

abbrev PrimeFieldAlgebraicClosure₂ (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section modp
variable {F L : Type} [Field F] [Field L] [Algebra F L] {p : ℕ} [Fact p.Prime]

def matrixRep (r : Gal(L/F) →* GL (Fin 2) (PrimeFieldAlgebraicClosure₂ p)) :
    Representation (PrimeFieldAlgebraicClosure₂ p) Gal(L/F) (Fin 2 → PrimeFieldAlgebraicClosure₂ p) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) (PrimeFieldAlgebraicClosure₂ p) ≃ₐ[PrimeFieldAlgebraicClosure₂ p] _).toMonoidHom.comp
    ((Units.coeHom _).comp r)

def ContinuousModP (r : Gal(L/F) →* GL (Fin 2) (PrimeFieldAlgebraicClosure₂ p)) : Prop :=
  IsOpen (r.ker : Set Gal(L/F))

def TotallyOdd (r : Gal(L/F) →* GL (Fin 2) (PrimeFieldAlgebraicClosure₂ p)) : Prop :=
  ∀ (φ : L →+* ℂ) (c : Gal(L/F)), ComplexEmbedding.IsConj φ c → (r c).val.det = -1

def IrreducibleOver (r : Gal(L/F) →* GL (Fin 2) (PrimeFieldAlgebraicClosure₂ p)) (ζ : L) : Prop :=
  Representation.IsIrreducible
    ((matrixRep r).comp (IntermediateField.adjoin F {ζ}).fixingSubgroup.subtype)

def ReducesTo (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) (a : PadicAlgCl p) (x : PrimeFieldAlgebraicClosure₂ p) : Prop :=
  ∃ y : 𝒪[PadicAlgCl p], (y : PadicAlgCl p) = a ∧ θ y = x
end modp

structure IsHilbertWeightTwoAnyChar {F : Type} [Field F] [NumberField F] (φ : G F → ℂ) : Prop where
  cusp : IsCusp φ
  level : IsOpen {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) | ∀ g, φ (g * jAf k) = φ g}
  weight : ∀ (w : InfinitePlace F) (hw : w.IsReal), HolWeightTwoAt φ w hw

def SerreIrr : Prop := ∃ C : ℕ,
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p →
  ∀ ζ : L, IsPrimitiveRoot ζ p → 4 < Module.finrank F (IntermediateField.adjoin F {ζ}) →
  ∀ r : Gal(L/F) →* GL (Fin 2) (PrimeFieldAlgebraicClosure₂ p), ContinuousModP r → TotallyOdd r → IrreducibleOver r ζ →
  ∀ (ι : PadicAlgCl p ≃+* ℂ) (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p),
  ∃ φ : G F → ℂ, IsHilbertWeightTwoAnyChar φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧ IsIntegral ℤ c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, ReducesTo θ (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreParallelWeightTwo
