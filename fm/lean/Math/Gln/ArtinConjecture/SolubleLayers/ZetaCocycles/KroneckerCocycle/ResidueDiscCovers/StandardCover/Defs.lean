import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.AdditiveFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.BanachSpace
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]

variable (k ι) in
structure Fld where
  w : Pl k
  K : IntermediateField ℚ_[p] (PadicAlgCl p)
  [fin : FiniteDimensional ℚ_[p] K]
  j : Af k →+* K
  onto : Surjective j
  σ : Emb p K → k →+* ℂ
  induces : ∀ s, Induces ι s w ↔ ∃ τ, σ τ = s
  eq : ∀ (τ : Emb p K) x, τ (j x) = padicEmb ι (σ τ) x
attribute [instance] Fld.fin

structure Lists (F : J → Fld k ι) (Q : Set (Pl k)) : Prop where
  inj : Injective fun j => (F j).w
  range : Set.range (fun j => (F j).w) = Q

variable (k ι) in
def IsRoots (z : P.Roots p) : Prop := ∀ (F : Fld k ι) x, C.Rec.psi z (F.j x) = ι (psi k (idem {F.w} * x))

namespace Fld
variable (F : Fld k ι)
def ball (x : Af k) (m : ℕ) : F.K → ℂ_[p] := Set.indicator {y | ‖y - F.j x‖ ≤ ‖(m : F.K)‖} 1
def test (x : Af k) (m : ℕ) (e : (k →+* ℂ) → ℕ) (y : F.K) : ℂ_[p] := F.ball x m y * ∏ τ : Emb p F.K, τ y ^ e (F.σ τ)
open Classical in
def localSchwartzFactor (z : P.Roots p) (dual : Prop) (x : Af k) (m : ℕ) : F.K → ℂ_[p] := if dual then C.Rec.fourier z (F.ball x m) else F.ball x m
end Fld

variable (ι) in open Classical in
def etale (Q P : Set (Pl k)) (x : n → Af k) (m : ℕ) (e : n → (k →+* ℂ) → ℕ) (y : n → Af k) : ℂ_[p] :=
  ι (schwartz (P \ Q) (idem Qᶜ • x) m y) * ∏ i, ∏ σ with ∀ w ∈ Q, ¬ Induces ι σ w, padicEmb ι σ (y i) ^ e i σ

variable (k ι) in
structure Leg extends Fld k ι where
  d : ℕ
  pos : 0 < d
  G : C.Rec.Cover p K (Fin d)
  rank : G.RankOne
  small : ∀ᶠ a in 𝓝 (0 : K), ∀ x, G.D.rad (a • x) ≤ G.D.rad x

namespace Leg
variable (l : Leg k ι) (z : P.Roots p)

structure LocalFactorType where
  I : Fin l.d → Emb p l.K
  v : l.G.X
  base : l.G.IsBase I v
  per_ne : ∀ τ, l.G.per z v τ ≠ 0
  E : AddChar l.G.X ℂ_[p]
  E_mem : ⇑E ∈ l.G.D.int
  E_v : ∀ a : l.K, E (a • v) = C.Rec.psi z a
  E_log : ∀ x, P.padicLogarithm (E x) = ∑ i, l.G.q (I i) x / l.G.per z v (I i)
  dense : Dense {α | ∃ Ψ, C.Rec.IsSchwartz Ψ ∧ α = l.G.D.frac (fun i => l.G.q (I i)) (fun a : l.K => a • v) Ψ 1 1}

structure IsMeas (μ : (l.K → ℂ_[p]) →ₗ[ℂ_[p]] M p (Fin l.d)) : Prop where
  bound : ∀ g, Continuous g → HasCompactSupport g → ∀ r : ℝ, (∀ y, ‖g y‖ ≤ r) → ‖μ g‖ ≤ r
  witt : ∀ g, Continuous g → HasCompactSupport g → (∀ y, g y ∈ Witt p) → ∀ b, μ g b ∈ Witt p

variable {l z} (t : l.LocalFactorType z)
def LocalFactorType.Fits (Φ : Finset (k →+* ℂ)) : Prop := ∀ τ, l.σ τ ∈ Φ ↔ ∃ i, t.I i = τ
def LocalFactorType.vec (Ψ : l.K → ℂ_[p]) (e : (k →+* ℂ) → ℕ) : M p (Fin l.d) :=
  l.G.bracket z t.I t.v Ψ fun τ => if ∃ i, t.I i = τ then e (l.σ τ) + 1 else -e (l.σ τ)
end Leg

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
