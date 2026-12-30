import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] (𝒯 : Torus K) (F : Model 𝔈 K)
  (P : Par N) {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] (ρ : GL (Fin N) K → B) (R : Type) [CommRing R] [IsCNL R] [PComplete p R]

scoped instance cnl : IsCNL (Z2 p) := {}

def maps : Two.Maps 𝒯.E R 𝒯.d := (Two.nonempty R 𝒯.d_eq).some.default

def diagonalRingHom₂ : 𝒯.E.𝔸 R →+* MC.𝔸 R 𝒯.G := (maps 𝒯 R).mc.comp (maps 𝒯 R).here

def inf : 𝒯.E.𝔸 R →+* 𝕆 R := (aug (𝕆 R) 𝒯.G).toRingHom.comp (diagonalRingHom₂ 𝒯 R)

def diagVec (U : OpenSubgroup 𝒯.G) (g : 𝒯.G) (k : ℤ) (c : 𝒯.G) (α : Pole p (F.Idx N)) : B :=
  padicIntegral p (fun V => integersToAlgebraHom K B ((inf 𝒯 (Z2 p) ((𝒯.E.univ (Z2 p) c : 𝒯.E.𝔸 (Z2 p)) * EF.Op.meas F P.s 𝒯.S (Z2 p) α V)).coeff k))
    fun x : GL (Fin N) K => if c / 𝒯.S.π x.det / g ∈ U then P.hk ρ 1 x else 0

variable {R} [Algebra (NormalClosureIntegers K)[X] R]

structure HasDiag {I : Ideal R} (Z : ℤ → (𝒯.G → Pole p (F.Idx N) → B) → R ⧸ I) (Θ : MC.𝔸 R 𝒯.G) : Prop where
  lin : ∀ i (Q : (NormalClosureIntegers K)[X]) t t', IsTest F P ρ 𝒯.S t → IsTest F P ρ 𝒯.S t' → Z i (Q • t + t') = Q • Z i t + Z i t'
  pole : ∀ᶠ i in atBot, ∀ t, IsTest F P ρ 𝒯.S t → Z i t = 0
  eq : ∀ U g k, Ideal.Quotient.mk I (MC.co Θ U g k) = ∑ᶠ i, Z i (diagVec 𝒯 F P ρ U g (k - i))

structure IsCen (φ : GL (Fin N) K → R) : Prop where
  cont : EF.Op.IsCont (maximalIdeal R) φ
  supp : φ.support ⊆ Vec.cpt K N
  eq : ∀ z x, φ (Vec.cen N F z * x) = P.hiIn R (Vec.cen N F z) * φ x

end ArtinAllFields.EF.An.Diag
