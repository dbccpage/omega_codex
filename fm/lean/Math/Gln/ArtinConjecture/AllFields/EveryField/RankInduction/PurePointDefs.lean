import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal HomologicalComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {n : ℕ} {S : D.K.Lev}

def gen (J : Ideal R) : R →+* FractionRing (R ⧸ J) := (algebraMap _ _).comp (Ideal.Quotient.mk J)

namespace Frame
variable (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (Z : Set (𝔣.Ops 𝔫))

def IsConst (T : 𝔣.Ops 𝔫) : Prop := ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, ∀ φ : Sh.TruncatedStageRing 𝔣.Λ i.1 →ₐ[W] Sh.TruncatedStageRing 𝔣.Λ i.1, (T i).Over φ.toRingHom (T i)

structure IsLetter (T : 𝔣.Ops 𝔫) : Prop where
  const : 𝔣.IsConst T
  comm : ∀ v k, ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, ((T * 𝔫.hecke _ S _ v k - 𝔫.hecke _ S _ v k * T : 𝔣.Ops 𝔫) i).Null

def polys : Subring (𝔣.Ops 𝔫) := .closure (Z ∪ {T | (∃ v k, T = 𝔫.hecke _ S _ v k) ∨ ∃ a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ), T = fun i => a i • 1})

variable (J 𝔮 : Ideal (𝕋 (OO W) D.K n))

def theta : 𝔣.Ops 𝔫 → FractionRing (𝕋 (OO W) D.K n ⧸ J) := Classical.epsilon (𝔣.Has (𝔣.ord 𝔫) (gen J))

variable (𝔫) in
structure IsLine : Prop where
  prime : J.IsPrime
  char : (p : 𝕋 (OO W) D.K n) ∉ J
  line : ∃ e : 𝔣.Ops 𝔫 →₀ _, (∀ T ∈ e.support, T ∈ 𝔣.polys ∅) ∧ 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) (gen J) e (𝔣.theta J)

def Th (T : 𝔣.Ops 𝔫) (a b : 𝕋 (OO W) D.K n) : Prop := gen J b * 𝔣.theta J T = gen J a
def ThU (Y : Ideal (𝒰 (OO W) D.K n)) (T : 𝔣.Ops 𝔫) (a b : 𝒰 (OO W) D.K n) : Prop :=
  ∀ a' b', 𝔣.Th (hecke Y) T a' b' → a * data _ _ n b' - data _ _ n a' * b ∈ Y

def Misses (τ : 𝔣.Tower 𝔫) (Y 𝔭 : Ideal (𝒰 (OO W) D.K n)) : Prop :=
  ∃ T ∈ 𝔣.polys Z, (∃ a ∉ 𝔭, ∃ b ∉ 𝔭, 𝔣.ThU Y T a b) ∧ ∀ j, homologyMap (𝔣.op τ (gen (hecke 𝔭)) T) j = 0

structure OrdPure : Prop where
  line : ∃ (e : 𝔣.Ops 𝔫 →₀ _) (val : _), (∀ T ∈ e.support, T ∈ 𝔣.polys Z) ∧ 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) (gen 𝔮) e val ∧
    ∀ T ∈ 𝔣.polys Z, ∀ a b, 𝔣.Th J T a b → gen 𝔮 b * val T = gen 𝔮 a
  alone : ∃ T ∈ 𝔣.polys Z, (∃ a ∉ 𝔮, ∃ b ∉ 𝔮, 𝔣.Th J T a b) ∧ ∀ T' ∈ 𝔣.polys Z, ∀ j, j ≠ Sh.top (n + 1) 𝔫.K ∨ 𝔣.theta J T' = 0 →
    homologyMap (𝔣.op (𝔣.ord 𝔫) (Ideal.Quotient.mk (.span {(uT _ _ n).w})) (T * T' * T)) j = 0
end Frame

abbrev ComplexChoices.NotBad (𝔱 : ComplexChoices W D) (n b : ℕ) (S) (Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)) (𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)) : Prop :=
  (𝔱.fr n S).Misses Z (𝔱.comp n b S) ((blk D b).locus 𝔶 S) 𝔭

end ArtinAllFields.EF.RankInduction₂
