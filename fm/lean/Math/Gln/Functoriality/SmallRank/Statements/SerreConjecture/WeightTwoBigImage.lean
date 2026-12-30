import Mathlib
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.Ordinary
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement GT

structure IsHilbertForm {F : Type} [Field F] [NumberField F] (φ : G F → ℂ) : Prop where
  cusp : IsCusp φ
  centre : ∀ z : (Ad F)ˣ, z.val.2 = 1 → ∀ g, φ (diag z z * g) = φ g
  level : IsOpen {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) | ∀ g, φ (g * jAf k) = φ g}
  weight : ∀ (w : InfinitePlace F) (hw : w.IsReal), HolWeightTwoAt φ w hw

section modp
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ}

def OddDet (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) : Prop :=
  ∀ (φ : L →+* ℂ) (c : Gal(L/F)), ComplexEmbedding.IsConj φ c → (r c).val.det = -1

def TameOrUnit (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal →
    (∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Nat.Coprime (Nat.card ((P.inertia Gal(L/F)).map r)) p) ∨
    (Ideal.absNorm v.asIdeal : ZMod p) = 1 ∨ (Ideal.absNorm v.asIdeal : ZMod p) = -1
end modp

def SerreAny : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], 7 ≤ p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (ZMod p)), BigImage r → OddDet r → TameOrUnit r →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : G F → ℂ, IsHilbertForm φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, Cong (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreModularityOrdinary
