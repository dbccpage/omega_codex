import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {D : Setting p} {A : D.Cls}
  {X : Set (WildPrime D.K)} {𝔭 : Ideal (PlainUniversalRing O D Empty n)}

variable (𝔭) in
def HasWitness : Prop := ∀ v : WildPrime D.K, ∃ γ : Gal.Dec v.1 →ₜ* Multiplicative ℤ_[p], (∃ g, γ g = 1 ∧ D.K.σ g.1 ≠ 0) ∧
  ∀ g i, γ g = 1 → (uP O D Empty n).δ v g i - 1 ∈ 𝔭

variable (A 𝔭) in
def HasSum : Prop := ∃ (S : A.Level) (γ : 𝔾 p → ℤ_[p]) (s : PlainUniversalRing O D Empty n →ₐ[O] PowerSeries (ResidueField O)),
  FreeAt 0 D.F S.1 𝔭 ∧ parallelDiagonalIdeal O 0 ∅ S.1 ≤ 𝔭 ∧ IsAnti D D.F ∅ γ ∧ (∀ w ∈ pPlaces p, ∃ g ∈ w.I ⊓ D.K.G, γ g ≠ 0) ∧ (∀ v ∈ S.1.primes, ¬ Wild v → γ (frob v) ≠ 0) ∧
  IsLocalHom s ∧ sat (conditionSolutionIdeal O 0 D.F (.diag { modp := True }) S.1) 𝔭 ≤ RingHom.ker s ∧
  let P := (uP O D Empty n).map s
  (∀ j, P.t j = .X) ∧ (∀ v, (P.j (base D v)).y = 1) ∧ ∀ g ∈ D.k,
    P.r g = .diagonal fun i => (PowerSeries.binomialSeries ℤ_[p] (p ^ i.1 * γ g)).map ((residue O).comp (padicIntHom p O))

structure IsZForm (S : D.K.Lev) (𝔓 : Ideal (PlainUniversalRing O D Empty n)) (P : Pl D Empty n R) (Z : Rep p n R) : Prop where
  small : ∀ c, P.co c ∈ maximalIdeal R
  onto : Function.Surjective (P.hom ℤ_[p])
  emb : ∃ φ : R →+* PlainUniversalRing O D Empty n ⧸ 𝔓, Function.Injective φ ∧ P.map φ = (uP O D Empty n).map (Ideal.Quotient.mk 𝔓)
  min : RingHom.ker (P.hom ℤ_[p]) ∈ (conditionSolutionIdeal ℤ_[p] (0 : Exp Empty n) D.F {} S).minimalPrimes
  dim : ringKrullDim R = ringKrullDim (PlainUniversalRing O D Empty n ⧸ 𝔓)
  isRep : IsRep D.E D.K.G S.set Z
  t : Z.t = P.t
  x : Z.x = P.r
  j : ∀ v : WildPrime D.K, Z.j v.1.place = (P.j v).y ∧ ∀ g : Gal.Dec v.1, Z.δ v.1.place g.1 = P.δ v g

end ArtinAllFields.EF.MC
