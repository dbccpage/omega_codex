import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
namespace FiniteCoverTheory.Statement
open NumberField IsDedekindDomain
open mixedEmbedding (mixedSpace)
open RankTwoForms.Statement (Eigenform)
open scoped AdeleRing ComplexConjugate Classical

variable {F : Type} [Field F] [NumberField F]

def infiniteAdele (x : mixedSpace F) : 𝔸[F] := ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0)

def atEmbedding (σ : F →+* ℂ) (z : ℂ) : mixedSpace F :=
  (fun w => if w.1.embedding = σ then z.re else 0,
    fun w => if w.1.embedding = σ then z else if w.1.embedding = ComplexEmbedding.conjugate σ then conj z else 0)

def near (φ : GL (Fin 2) 𝔸[F] → ℂ) (g : GL (Fin 2) 𝔸[F]) (A : Fin 2 → Fin 2 → mixedSpace F) : ℂ :=
  if h : IsUnit (1 + (Matrix.of A).map infiniteAdele) then φ (g * h.unit) else 0

def lie (σ : F →+* ℂ) (i j : Fin 2) (φ : GL (Fin 2) 𝔸[F] → ℂ) (g : GL (Fin 2) 𝔸[F]) : ℂ :=
  let along (z : ℂ) := deriv (fun t : ℝ => near φ g (t • Matrix.single i j (atEmbedding σ z))) 0
  (along 1 - Complex.I * along Complex.I) / (InfinitePlace.mk σ).mult

structure HasExponents (φ : GL (Fin 2) 𝔸[F] → ℂ) (σ : F →+* ℂ) (s t : ℂ) : Prop where
  smooth (g) : ContDiffAt ℝ 2 (near φ g) 0
  centre (g) : ∑ i, lie σ i i φ g = (s + t) * φ g
  casimir (g) : ∑ i, ∑ j, lie σ i j (lie σ j i φ) g = (s ^ 2 + t ^ 2 - 1 / 2) * φ g

def IsAlgebraic (f : Eigenform F) (a : ℕ) : Prop := ∀ σ, ∃ h ≤ a, ∃ k ≤ a, HasExponents f.φ σ (h - a / 2) (k - a / 2)

def satake (f : Eigenform F) (v : HeightOneSpectrum (𝓞 F)) : Multiset ℂ := {f.α v, f.β v}

def FiniteGroups : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 → FromFiniteGroup (satake f) 2

def WeilNumbers : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F) (a : ℕ), IsAlgebraic f a → IsWeil (satake f) a

def ArtinRepresentations : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 → IsArtin (satake f) 2

def GaloisRepresentations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F) (a : ℕ), IsAlgebraic f a → IsCompatible (satake f) 2 a

end FiniteCoverTheory.Statement
