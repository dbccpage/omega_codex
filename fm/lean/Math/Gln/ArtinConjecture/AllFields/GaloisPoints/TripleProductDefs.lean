import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (A : Type) [CommRing A] (S : F.Lev)
  {R k ι : Type} [CommRing R] [Algebra A R] [Field k] [Algebra A k] [Fintype ι] [DecidableEq ι]
open Matrix

section
variable (ρ : MatRep F.G ι R) (b c : F.G → ι → R) (s s' : F.Prime → ι → R) (e ξ : F.G → R)

structure IsArrow (side : Bool) : Prop where
  mem : b ∈ ρ.cocycles A S.set
  split : ∀ v ∈ S.primes, up v = side → ∀ g ∈ Dec v, b g = ρ g *ᵥ s v - s v

structure IsCorner : Prop where
  mul : ∀ g h, e (g * h) = e g + e h + c g⁻¹ ⬝ᵥ b h
  cont : IsCont A e
  unr : ∀ g ∈ inertiaOff F.G S.set, e g = 0

def thetaAt (v : F.Prime) (g : F.G) : R := e g - if up v then s' v ⬝ᵥ b g else c g⁻¹ ⬝ᵥ s v
def theta (g : F.G) : R := e g - c g⁻¹ ⬝ᵥ (ρ g - 1)⁻¹ *ᵥ b g
def locRep (a : S.H) (v : S.primes) : F.G :=
  Subgroup.inclusion inf_le_right (Function.surjInv (toCl_surjective v.1.D Set.univ) (S.proj v a))
def triple (a : S.H) : R := ∑ v : S.primes, thetaAt b c s s' e v (locRep S a v)

structure IsLift (Q : Set F.Prime) (b' : F.G → ι → R) : Prop where
  mul : ∀ g h, b' (g * h) = b' g + ρ g *ᵥ (b' h + ξ g • b h)
  cont : IsCont A b'
  unr : ∀ g ∈ inertiaOff F.G (F.prime ⁻¹' Q), b' g = 0 ∧ ξ g = 0

def pairAt (v : F.Prime) : R := Tate.pair A (Tate.loc v.place b) (Tate.loc v.place c)

open Classical in
def thick : MatRep F.G (ι ⊕ ι) R :=
  if h : ∀ g g', ξ (g * g') = ξ g + ξ g' then
    { toFun g := fromBlocks (ρ g) (ξ g • ρ g) 0 (ρ g)
      map_one' := by simp [show ξ 1 = 0 by simpa using h 1 1]
      map_mul' g g' := by simp [fromBlocks_multiply, h, add_smul, add_comm] }
  else 1
end

variable (F R) in
def sigma (g : F.G) : R := (F.σ g).val

variable (ρ : MatRep F.G ι k)

def selmerCorank : ℕ := finrank k (ρ.H1 A S.set (S.set \ E.P) k)

open Polynomial in
structure Plain : Prop where
  spans : Submodule.span k (ρ '' {g | F.ε g = 1}) = ⊤
  free : ∃ (g : F.G) (a : ι → k), F.ε g = 1 ∧ (ρ g).charpoly = ∏ i, (X - Polynomial.C (a i)) ∧
    ∀ s : Finset ι, s.Nonempty → ¬ IsOfFinOrder (∏ i ∈ s, a i)

def regPrimes (T : F.Lev) : Set F.Prime := {w | w ∈ S.primes ∨ w ∈ T.primes ∧ Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0}

def IsVersal (Z : Set F.G) : Prop :=
  ∃ (m m' : ℕ) (V : Submodule k (F.G → k)), selmerCorank A S ρ = m ∧ selmerCorank A S (thick ρ (sigma F k)) = m + m' ∧
    V ≤ S.homs k ∧ finrank k V = m ^ 2 + m' ^ 2 ∧ (∀ ξ ∈ V, ∀ g ∈ Z, ξ g = 0) ∧
    ∀ ξ ∈ V, selmerCorank A S (thick ρ ξ) = 2 * m → selmerCorank A S (thick (thick ρ (sigma F k)) ξ) = 2 * (m + m') → ξ = 0

end ArtinAllFields.Gal
