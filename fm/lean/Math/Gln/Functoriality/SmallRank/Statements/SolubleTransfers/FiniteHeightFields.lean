import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain
namespace SolubleArtinTransfer

def CycPrime (A B : Type) [Field A] [Field B] [Algebra A B] : Prop :=
  IsGalois A B ∧ IsCyclic Gal(B/A) ∧ (Module.finrank A B).Prime

def Step (F K : Type) [Field F] [Field K] [Algebra F K] (E E' : IntermediateField F K) : Prop :=
  ∃ h : E ≤ E', letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; CycPrime E E'

def FinHt (F K : Type) [Field F] [Field K] [Algebra F K] : Prop :=
  Relation.ReflTransGen (Step F K) ⊥ ⊤

section galois
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Unram {v : RamanujanSelberg.Pl K} (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) : Prop :=
  ∀ s : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), s • x - x ∈ Φ.P) → ρ s = 1

def Modular (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) : Prop :=
  ∃ f : RamanujanSelberg.Form K, f.n = N ∧ ∀ (v : RamanujanSelberg.Pl K) (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v), Unram Φ ρ →
    RamanujanSelberg.Sat v f.φ (ρ Φ.σ.1).val.charpoly.roots

def EntireL (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) : Prop :=
  ρ ≠ 1 → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ

def ConjSoluble (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) : Prop :=
  Group.IsSolvable (Subgroup.normalClosure {g : ρ.range | ∃ (c : Gal(AlgebraicClosure K/K))
    (ι : AlgebraicClosure K →+* ℂ), (∀ z, ι (c z) = star (ι z)) ∧ g.1 = ρ c})
end galois

def SolubleArtinFiniteHeight : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K]
  [NumberField K] [Algebra F K], FinHt F K →
  ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous ρ →
    (ArtinSatoTate.rep ρ).IsIrreducible → Group.IsSolvable ρ.range → Modular ρ ∧ EntireL ρ

def ArtinSolubleConjugationClosure : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
  (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous ρ →
    (ArtinSatoTate.rep ρ).IsIrreducible → ConjSoluble ρ → Modular ρ ∧ EntireL ρ

def TensorProductFiniteHeight : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K]
  [NumberField K] [Algebra F K], FinHt F K → ∀ f f' : RamanujanSelberg.Form K,
  ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = f.n * f'.n ∧ ∀ (w : RamanujanSelberg.Pl K) (a a' : Multiset ℂ),
    (∀ u : RamanujanSelberg.Pl K, u.under (𝓞 F) = w.under (𝓞 F) → u.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
      (∃ b, RamanujanSelberg.Sat u f.φ b) ∧ ∃ b', RamanujanSelberg.Sat u f'.φ b') →
    RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))

def CyclicBaseChangeAndInduction : Prop := ∀ (F K L K' : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K]
  [NumberField K] [Algebra F K] [Field L] [NumberField L] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [IsGalois F L] [Field K'] [NumberField K'] [Algebra K K'],
  Group.IsSolvable Gal(L/F) → CycPrime K K' → RamanujanSelberg.BaseChangeExists K K' ∧ RamanujanSelberg.C1 K K'
end SolubleArtinTransfer
