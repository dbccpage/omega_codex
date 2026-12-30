import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.PrincipalCongruenceTypes
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section ty2
variable {x : LocalCorrespondence.LF} {N : ℕ}

def conductorExponent (x : LocalCorrespondence.LF) (ϖ : x.Kˣ) (χ : x.Kˣ →* ℂˣ) : ℕ :=
  sInf {c : ℕ | ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → Valued.v ((u : x.K) - 1) ≤ Valued.v ((ϖ : x.K) ^ c) → χ u = 1}

def fC (ϖ : x.Kˣ) (C : Fin N → (x.Kˣ →* ℂˣ)) (i j : Fin N) : ℕ :=
  if i < j then max (conductorExponent x ϖ (C i * (C j)⁻¹)) 1 / 2 else if j < i then (max (conductorExponent x ϖ (C i * (C j)⁻¹)) 1 + 1) / 2 else 0

def RocheGroup (x : LocalCorrespondence.LF) (N : ℕ) (ϖ : x.Kˣ) (C : Fin N → (x.Kˣ →* ℂˣ)) : Set (GL (Fin N) x.K) :=
  {g | (∀ i j, Valued.v (g.1 i j) ≤ Valued.v ((ϖ : x.K) ^ fC ϖ C i j)) ∧ Valued.v g.1.det = 1}

def Grouped (C : Fin N → (x.Kˣ →* ℂˣ)) : Prop :=
  ∀ i j k : Fin N, i < j → j < k → (∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → C i u = C k u) →
    ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → C j u = C i u
end ty2

def RocheTypeIdempotent : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ C : Fin N → (x.Kˣ →* ℂˣ), CondLe C n ϖ →
  ∃ (e : GL (Fin N) x.K → ℂ) (R : Finset (GL (Fin N) x.K)) (M : ℕ), 0 < M ∧
    (∀ g u u', u ∈ PrincipalCongruenceSubgroup₃ x N n ϖ → u' ∈ PrincipalCongruenceSubgroup₃ x N n ϖ → e (u * g * u') = e g) ∧
    (∀ r ∈ R, e r ≠ 0) ∧ (∀ y, e y ≠ 0 → ∃! r, r ∈ R ∧ r⁻¹ * y ∈ PrincipalCongruenceSubgroup₃ x N n ϖ) ∧
    (∀ y, ∑ r ∈ R, e r * e (r⁻¹ * y) = e y) ∧ (∀ y, e y ≠ 0 → y ∈ RocheGroup x N ϖ C ∧ ∃ q : ℕ, 0 < q ∧ ((M : ℂ) * e y) ^ q = 1) ∧
    ∀ (σ : LocalCorrespondence.Irr x N) (v : σ.V), v ∈ FixedVectorsOfSet σ (PrincipalCongruenceSubgroup₃ x N n ϖ) →
      (∀ j ∈ RocheGroup x N ϖ C, σ.π j (∑ r ∈ R, e r • σ.π r v) = diagonalCharacterProduct C j • ∑ r ∈ R, e r • σ.π r v) ∧
      ((∀ j ∈ RocheGroup x N ϖ C, σ.π j v = diagonalCharacterProduct C j • v) → ∑ r ∈ R, e r • σ.π r v = v)

def RocheBushnellKutzkoTypeDetection : Prop := ∀ (x : LocalCorrespondence.LF) (N n : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → 1 ≤ n → ∀ C : Fin N → (x.Kˣ →* ℂˣ), CondLe C n ϖ →
  Grouped C → ∀ σ : LocalCorrespondence.Irr x N, σ.Generic →
    ((∃ v : σ.V, v ≠ 0 ∧ ∀ j ∈ RocheGroup x N ϖ C, σ.π j v = diagonalCharacterProduct C j • v) ↔ ∃ C', ArtinGalois.PrincipalSeriesJacquet.Con C' σ ∧ UnitsEq C C')

def BernTypeJ2 : Prop := RocheTypeIdempotent → RocheBushnellKutzkoTypeDetection → CondBd → SameInertialClassToral → BernTypeW
end ArtinGalois.Fam
