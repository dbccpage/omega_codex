import Gln.GaussianModel.Ramanujan.Tube.WittVectors.SquareZero
import Gln.GaussianModel.Ramanujan.Lattice.Defs
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs
import Mathlib.Algebra.DualNumber

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound RamanujanBound.Witt Matrix Finset
open scoped MatrixGroups DualNumber

variable {F : Local} {N m : ℕ} {T : Finset (Fin N)} {R R' : Type} [CommRing R] [Algebra F.𝔽 R] [CommRing R'] [Algebra F.𝔽 R']
  {J : Ideal R} {J' : Ideal R'}

def incl (T : Finset (Fin N)) (A A' : GL (Fin N) (F.W R)) : Matrix (Fin N) (Fin N) (F.W R) := A.1 * wt (algebraMap F.𝔽 R) T * A'.1

def minor (T : Finset (Fin N)) {ι : F.𝔽 →+* R} (A : GL (Fin N) (Witt ι)) : R := det (.of fun i j : T => res (A i j))

variable (F T m J) in
structure Shtuka where
  (A A' : GL (Fin N) (F.W R))
  (B B' : GL (Fin N) (F.W R))
  γ : GL (Fin N) F.K
  G : Matrix (Fin N) (Fin N) (F.W R)
  index : ℕ
  frob : Tiny J ((G * incl T A A').map σ - G * incl T B B')
  det : ∃ u, IsUnit u ∧ G.det - ϖ _ ^ index * u ∈ Witt.ideal _ J
  near : ∃ P P' : Matrix (Fin N) (Fin N) F.O, P * P' = F.ϖ • 1 ∧ P.det ∣ F.ϖ ^ m ∧
    ∃ H, Tiny J (G * incl T A A' * H - P.map (algebraMap F.O (F.W R)))

namespace Shtuka

def volume (x : Shtuka F m T J) : F.K := F.ϖ ^ x.index • x.γ.1.det

structure Maps (f : R →ₐ[F.𝔽] R') (x : Shtuka F m T J) (y : Shtuka F m T J') : Prop where
  le : J ≤ J'.comap f
  A : y.A.1 = x.A.1.map (mapₐ f)
  A' : y.A'.1 = x.A'.1.map (mapₐ f)
  B : y.B.1 = x.B.1.map (mapₐ f)
  B' : y.B'.1 = x.B'.1.map (mapₐ f)
  γ : y.γ = x.γ
  G : y.G = x.G.map (mapₐ f)
  index : y.index = x.index

structure Iso (Γ : Subgroup SL(N, F.K)) (x y : Shtuka F m T J) where
  (lower upper : GL (Fin N) (F.W R))
  left : upper.1 * incl T x.A x.A' = incl T y.A y.A' * lower.1
  right : upper.1 * incl T x.B x.B' = incl T y.B y.B' * lower.1.map σ
  agree : ∃ δ ∈ Γ, ∃ (n : ℕ) (C : Matrix (Fin N) (Fin N) F.O), y.γ.1 * C.map (algebraMap F.O F.K) = F.ϖ ^ n • (δ.1 * x.γ.1) ∧
    Tiny J.radical (C.map (algebraMap F.O (F.W R)) * x.G - F.ϖ ^ n • (y.G * upper.1))

end Shtuka

variable (k : Type) [Field k] [Algebra F.𝔽 k]

variable (m T) in
structure Forms (Γ : Subgroup SL(N, F.K)) where
  (count deg : ℕ)
  deg_pos : 0 < deg
  even : Even deg
  val {R : Type} [CommRing R] [Algebra F.𝔽 R] [Algebra k R] [IsScalarTower F.𝔽 k R] {J : Ideal R} [IsAdicComplete J R] :
    Shtuka F m T J → Fin count → R
  val_map {R R' : Type} [CommRing R] [Algebra F.𝔽 R] [Algebra k R] [IsScalarTower F.𝔽 k R] {J : Ideal R} [IsAdicComplete J R]
    [CommRing R'] [Algebra F.𝔽 R'] [Algebra k R'] [IsScalarTower F.𝔽 k R'] {J' : Ideal R'} [IsAdicComplete J' R'] (f : R →ₐ[k] R')
    {x : Shtuka F m T J} {y : Shtuka F m T J'} : x.Maps (f.restrictScalars _) y → ∀ i, val y i = f (val x i)
  val_iso {R : Type} [CommRing R] [Algebra F.𝔽 R] [Algebra k R] [IsScalarTower F.𝔽 k R] {J : Ideal R} [IsAdicComplete J R]
    {x y : Shtuka F m T J} (h : x.Iso Γ y) (i) :
    minor T (y.B⁻¹ * h.upper * x.B) ^ deg * val x i = minor T (y.A⁻¹ * h.upper * x.A) ^ (F.p ^ 2 * deg) * val y i
  exists_ne (x : Shtuka F m T (⊥ : Ideal k)) : ∃ i, val x i ≠ 0
  separates (x y : Shtuka F m T (⊥ : Ideal k)) (u : F.Oˣ) (c : k) : x.volume = u • y.volume → val x = c • val y → Nonempty (x.Iso Γ y)
  immersion (x : Shtuka F m T (.span {ε} : Ideal k[ε])) [IsAdicComplete (.span {ε} : Ideal k[ε]) k[ε]] (c : k) :
    (∀ i, (val x i).snd = c * (val x i).fst) →
      ∀ w, (incl T x.B x.B').map (fun z => (res z).fst) *ᵥ w = 0 → (incl T x.B x.B').map (fun z => (res z).snd) *ᵥ w = 0

end ArthurParameters.Ambient

namespace ArthurParameters

open RamanujanBound
open scoped MatrixGroups

class HasForms : Prop where
  out (m : ℕ) : ∀ᶠ N in Filter.atTop, ∀ (F : Local) (k : Type) [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] [Formal.IsLocallyFinite k F.p]
    (T : Finset (Fin N)) (Γ : Subgroup SL(N, F.K)) [IsSmallLattice Γ], 4 ≤ F.f → T.Nonempty → T.card ≤ m → Nonempty (Ambient.Forms m T k Γ)

end ArthurParameters
