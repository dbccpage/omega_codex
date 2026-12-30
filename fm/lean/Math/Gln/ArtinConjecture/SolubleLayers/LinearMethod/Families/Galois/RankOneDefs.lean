import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
noncomputable section
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {B : Base p}

structure Values.IsStd (V : Values B .one) : Prop where
  per : ∀ t, ∃ c : ℤˣ, ∀ g ∈ CharacterCase.half B t, V.per t 1 * V.per t 0 * (CharacterCase.halfSystemType B t).Ω g = (c : ℤ)
  u : ∃ 𝔈 : Loc.Curve p, CharacterCase.IsStd B 𝔈.toRoots ∧ ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K],
    ∃ (F : Loc.Model 𝔈 K) (a : Vec.Vectors F .one), ∀ t n χ, V.u K t 1 n χ = a.u t 1 n χ * (χ Blk.primeUnit₂ : ℂ_[p]) ^ (n / 2)

def Agree₁ {G A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
    (E : Edge p G) (Θ Ξ : Bool → E.𝔸 A) : Prop :=
  ∃ (b : Bool → E.units.𝔸 A) (e : Bool → (Iwasawa A G)ˣ), b true * b false = 1 ∧
    ∀ t, (b t).IsOver ∧ Θ t = E.ofD A (b t) * algebraMap _ _ (e t).1 * Ξ t

variable (B) (K : LimitField p) [B.Over K.toSubgroup] (S : Set (Place p)) [Fact (IsLevel K.toSubgroup S)] (𝒞 : Coef p) (ν : Ch K)

structure Xi₁ : Type 1 where
  Fr : ∀ v : B.PrimesAboveP K, Blk.Frame v.K
  D : ∀ v, Blk.Bd (Fr v)
  j : Blk.Unr p →+* 𝒞.WW
  coe_j : ∀ a, (j a : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (a : PadicAlgCl p)
  H : ∀ v, CharacterCase.Halves (D v) (edge B K S) ((toCl K.toSubgroup S).comp (B.loc K v.emb)) j
  ω : K.toSubgroup →ₜ* ℤ_[p]ˣ
  branch : CharacterCase.IsBranch ω
  unr : Z.UnrOut S ω
  sgn : K.toSubgroup →* ℤˣ
  ω_eq : ∀ g, (ω g : ℤ_[p]) = (sgn g : ℤ)
  ν_eq : ∀ g, (ν g : ℂ_[p]) = (sgn g : ℤ)
  ι : Type
  [fintype : Fintype ι] [dec : DecidableEq ι]
  e : ∀ t, ι ≃ Σ v : B.PrimesAboveP K, cmType v.K t
  Δ : (ι → 𝔾 p) → Iwasawa 𝒞.WW (Cl K.toSubgroup S)
  isGal : ∃ w ∈ S \ pPlaces p, C.Gal.IsGal (Iwasawa 𝒞.WW (Cl K.toSubgroup S))
    (.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp sgn * C.universalChar 𝒞.WW K.toSubgroup S)) S (S \ pPlaces p) w Δ

attribute [instance] Xi₁.fintype Xi₁.dec

variable {B K S 𝒞 ν} (X : Xi₁ B K S 𝒞 ν)

def Xi₁.cond (t : Bool) (i : X.ι) : 𝔾 p →₀ (edge B K S).𝔸 𝒞.WW :=
  ((X.H (X.e (!t) i).1).c (X.e (!t) i).2.1).mapDomain fun s => B.dec (X.e (!t) i).1.emb s.1

def Xi₁.val (t : Bool) : (edge B K S).𝔸 𝒞.WW := C.Gal.app (algebraMap _ _ ∘ X.Δ) (X.cond t)

end ArtinSoluble.L.Fam
