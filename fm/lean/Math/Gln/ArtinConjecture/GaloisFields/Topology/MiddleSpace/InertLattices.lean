import Mathlib
import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.FixedPointAlgebra

set_option autoImplicit false

noncomputable section
open Matrix Pointwise NumberField
open scoped ComplexOrder
namespace ArtinGalois.MiddleSpace

variable {K : Type} [Field K] [NumberField K]

structure CMConjugation (K : Type) [Field K] where
  c : K ≃+* K
  invol : ∀ x, c (c x) = x
  ne : c ≠ RingEquiv.refl K

def h (X : CMConjugation K) (a : K) {m : ℕ} (x y : Fin m → K) : K := a * ∑ i, x i * X.c (y i)

structure Inert (X : CMConjugation K) where
  v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)
  stable : ∀ x : K, v.valuation K (X.c x) = v.valuation K x
  ϖ : K
  real : X.c ϖ = ϖ
  unif : v.valuation K ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

variable {X : CMConjugation K}

abbrev O (q : Inert X) : ValuationSubring K := (q.v.valuation K).valuationSubring

def IsLat (q : Inert X) {m : ℕ} (L : Submodule (O q) (Fin m → K)) : Prop :=
  L.FG ∧ Submodule.span K (L : Set (Fin m → K)) = ⊤

def dual (q : Inert X) (a : K) {m : ℕ} (L : Submodule (O q) (Fin m → K)) : Set (Fin m → K) :=
  {x | ∀ y ∈ L, h X a x y ∈ O q}

def IsVertex (q : Inert X) (a : K) {m : ℕ} (L : Submodule (O q) (Fin m → K)) (i : ℕ) : Prop :=
  IsLat q L ∧ i < 2 ∧ dual q a L = (q.ϖ ^ i)⁻¹ • (L : Set (Fin m → K))

structure ColouredLatticeVertex (q : Inert X) (a : K) (m : ℕ) where
  L : Submodule (O q) (Fin m → K)
  col : ℕ
  isV : IsVertex q a L col

structure Edge (q : Inert X) (a : K) (m : ℕ) where
  v₀ : ColouredLatticeVertex q a m
  v₁ : ColouredLatticeVertex q a m
  c₀ : v₀.col = 0
  c₁ : v₁.col = 1
  le : v₁.L ≤ v₀.L

abbrev GraphPt (q : Inert X) (a : K) (m : ℕ) := ColouredLatticeVertex q a m ⊕ (Edge q a m × Set.Ioo (0 : ℝ) 1)

def Edge.src {q : Inert X} {a : K} {m : ℕ} (e : Edge q a m) (good₁ : ℕ) : ColouredLatticeVertex q a m := if good₁ = 0 then e.v₀ else e.v₁

def IsUnitary (a : K) {m : ℕ} (γ : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ x y, h X a (γ *ᵥ x) (γ *ᵥ y) = h X a x y

def act (q : Inert X) {m : ℕ} (γ : Matrix (Fin m) (Fin m) K) (L : Submodule (O q) (Fin m → K)) :
    Submodule (O q) (Fin m → K) :=
  L.map ((Matrix.mulVecLin γ).restrictScalars (O q))

def G (a : K) (m : ℕ) (C : Set K) : Set (Matrix (Fin m) (Fin m) K) := {γ | IsUnitary (X := X) a γ ∧ γ.det ∈ C}

structure InertPart {ι : Type} (pr : ι → Inert X) (a : K) (m : ℕ) (Q₀ : Set ι) (good₂ : ι → ℕ) where
  graph : ∀ q ∈ Q₀, GraphPt (pr q) a m
  vert : ∀ q, q ∉ Q₀ → {w : ColouredLatticeVertex (pr q) a m // w.col = good₂ q}

structure MiddleSpacePoint {ι σ : Type} (pr : ι → Inert X) (sp : σ → Inert X) (Cx : Type) (a : K) (m : ℕ) (Q₀ : Set ι) (good₂ : ι → ℕ) where
  maj : Cx → {A : Matrix (Fin m) (Fin m) ℂ // A.PosDef ∧ A.det = 1}
  lat : ∀ w, {L : Submodule (O (sp w)) (Fin m → K) // IsLat (sp w) L}
  inert : InertPart pr a m Q₀ good₂
  stdSplit : Set.Finite {w | ((lat w).1 : Set (Fin m → K)) ≠ {x | ∀ i, x i ∈ O (sp w)}}
  stdInert : Set.Finite {q | ∃ h : q ∉ Q₀, (((inert.vert q h).1.L : Set (Fin m → K))) ≠ {x | ∀ i, x i ∈ O (pr q)}}


def ScaledBasisCongruence : Prop :=
  ∀ (R : Type) [CommRing R] (p : R) (N : ℕ) (γ : Matrix (Fin (N + 1)) (Fin (N + 1)) R),
    (∀ i j : Fin N, γ i.castSucc j.castSucc - (1 : Matrix (Fin N) (Fin N) R) i j ∈ Ideal.span {p}) →
    (∀ j : Fin N, γ (Fin.last N) j.castSucc ∈ Ideal.span {p ^ 2}) →
    ∃ γ' : Matrix (Fin (N + 1)) (Fin (N + 1)) R,
      γ * diagonal (Function.update 1 (Fin.last N) p) = diagonal (Function.update 1 (Fin.last N) p) * γ' ∧
      ∀ i j, γ' i j - diagonal (Function.update 1 (Fin.last N) (γ (Fin.last N) (Fin.last N))) i j ∈ Ideal.span {p}

def FinOrderCong : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), ((p : 𝓞 K) ∈ 𝔭.asIdeal) →
  ∀ (m k : ℕ), 0 < k → ∀ γ : Matrix (Fin m) (Fin m) K, γ ^ k = 1 →
    (∀ i j, ∃ o ∈ (𝔭.valuation K).valuationSubring, (γ - 1) i j = (p : K) * o) → γ = 1

def FinOrderCongTwo : Prop :=
  ∀ (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), ((2 : 𝓞 K) ∈ 𝔭.asIdeal) →
  ∀ (m k : ℕ), 0 < k → ∀ γ : Matrix (Fin m) (Fin m) K, γ ^ k = 1 →
    (∀ i j, ∃ o ∈ (𝔭.valuation K).valuationSubring, (γ - 1) i j = (2 : K) * o) → γ = 1

def StabFinite : Prop :=
  ∀ (d : ℕ) (Gm : Matrix (Fin d) (Fin d) ℝ), Gm.PosDef →
    Set.Finite {γ : Matrix (Fin d) (Fin d) ℤ | (γ.map (Int.cast : ℤ → ℝ))ᵀ * Gm * γ.map (Int.cast : ℤ → ℝ) = Gm}

def ReflDecomp : Prop :=
  ∀ (X : CMConjugation K) (p : ℕ) [Fact p.Prime] (m : ℕ) (γ : Matrix (Fin m) (Fin m) K),
    IsUnitary (X := X) 1 γ → γ ^ p = 1 → (γ - 1).rank = 1 →
    ∃ (e : Fin m → K) (ζ : K), e ≠ 0 ∧ γ *ᵥ e = ζ • e ∧ ζ ^ p = 1 ∧ ζ ≠ 1 ∧ h X 1 e e ≠ 0 ∧
      ∀ x, γ *ᵥ x = x ↔ h X 1 x e = 0

def UnitAwayP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ζ : K), IsPrimitiveRoot ζ p → ∀ (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (p : 𝓞 K) ∉ 𝔮.asIdeal → 𝔮.valuation K (ζ - 1) = 1

def LineVertex : Prop :=
  ∀ (X : CMConjugation K) (q : Inert X) (a : K), a ≠ 0 → X.c a = a →
    (∃ L : Submodule (O q) (Fin 1 → K), ∃ i, IsVertex q a L i) ∧
    (∀ L L' : Submodule (O q) (Fin 1 → K), ∀ i i', IsVertex q a L i → IsVertex q a L' i' → L = L' ∧ i = i') ∧
    (∀ (L : Submodule (O q) (Fin 1 → K)) (i : ℕ), IsVertex q a L i →
      ∃ k : ℤ, q.v.valuation K a = ((Multiplicative.ofAdd (-(2 * k + i : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))

def ActVertex : Prop :=
  ∀ (X : CMConjugation K) (q : Inert X) (a : K) (m : ℕ) (γ : Matrix (Fin m) (Fin m) K), a ≠ 0 → IsUnitary (X := X) a γ →
    ∀ (L : Submodule (O q) (Fin m → K)) (i : ℕ), IsVertex q a L i → IsVertex q a (act q γ L) i

def LocFin : Prop :=
  ∀ (X : CMConjugation K) (q : Inert X) (a : K) (m : ℕ) (L : Submodule (O q) (Fin m → K)) (i : ℕ), IsVertex q a L i →
    Set.Finite {L' : Submodule (O q) (Fin m → K) | IsVertex q a L' (1 - i) ∧ (L' ≤ L ∨ L ≤ L')}

def DFormula : Prop :=
  ∀ g r₂ N q : ℕ, g = r₂ * N ^ 2 → 2 * g + r₂ * (N ^ 2 + 2 * N) + q = 3 * g + 2 * N * r₂ + q

def TracelessHermitianDimension : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (Vs : Submodule ℝ (Matrix (Fin m) (Fin m) ℂ)),
    (∀ A, A ∈ Vs ↔ A.IsHermitian ∧ A.trace = 0) ∧ Module.finrank ℝ Vs = m ^ 2 - 1


def Herm (X : CMConjugation K) {m : ℕ} (A : Matrix (Fin m) (Fin m) K) : Prop := ∀ i j, X.c (A j i) = A i j

def ct (X : CMConjugation K) {m : ℕ} (g : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K := fun i j => X.c (g j i)

def TotPos (X : CMConjugation K) {m : ℕ} (A : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ (σ : K →+* ℂ) (x : Fin m → K), x ≠ 0 → 0 < σ (∑ i, ∑ j, X.c (x i) * A i j * x j)

def Unram (X : CMConjugation K) : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (∀ x : K, v.valuation K (X.c x) = v.valuation K x) →
    ∃ ϖ : K, X.c ϖ = ϖ ∧ v.valuation K ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

def Landherr : Prop :=
  ∀ (X : CMConjugation K), (∀ (σ : K →+* ℂ) x, σ (X.c x) = star (σ x)) → Unram X →
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) K), Herm X A → Herm X B → TotPos X A → TotPos X B →
    (∀ q : Inert X, ∃ k : ℤ, q.v.valuation K (A.det / B.det) =
      ((Multiplicative.ofAdd (2 * k) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) →
    ∃ g : Matrix (Fin m) (Fin m) K, IsUnit g.det ∧ ct X g * A * g = B

def addLine {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (a : K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => a))

def WittHerm : Prop :=
  ∀ (X : CMConjugation K) (m : ℕ) (A B : Matrix (Fin m) (Fin m) K) (a : K), a ≠ 0 → X.c a = a → Herm X A → Herm X B →
    A.det ≠ 0 →
    (∃ g : Matrix (Fin (m + 1)) (Fin (m + 1)) K, IsUnit g.det ∧ ct X g * addLine A a * g = addLine B a) →
    ∃ g : Matrix (Fin m) (Fin m) K, IsUnit g.det ∧ ct X g * A * g = B

def SplitLat : Prop :=
  ∀ (X : CMConjugation K) (q : Inert X) (m : ℕ) (P : Matrix (Fin m) (Fin m) K), P * P = P →
    ∀ L : Submodule (O q) (Fin m → K), act q P L ≤ L →
      L = act q P L ⊔ act q (1 - P) L ∧ Disjoint (act q P L) (act q (1 - P) L)

end ArtinGalois.MiddleSpace
