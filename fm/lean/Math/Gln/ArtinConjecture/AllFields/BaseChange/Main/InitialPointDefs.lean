import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Defs
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {T : F.Lev} (S : F.Lev) {O A : Type} [CommRing O] [PComplete p O] [Zero A] {N : ℕ}

def quots (𝔰 : Ideal (S.𝔸 O N)) : Set (Ideal S.Λ) :=
  {𝔭 | ∃ I J : Finset (Fin N), I ≠ J ∧ I.card = J.card ∧
    𝔭 = 𝔰.comap ((Pt.univ O (S.Tor N)).pull ((∏ i ∈ I, S.glob i) / ∏ i ∈ J, S.glob i)).zp}

variable {S} in
abbrev upSeed (h : S ≤ T) (𝔰 : Ideal (S.𝔸 O N)) : Ideal (T.𝔸 O N) :=
  𝔰.comap (push O (torMap N (S.sec.comp ((Lev.lower h).comp T.art))))
variable {S} in
abbrev baseChangeSeed (h : F' ≤ F) (𝔰 : Ideal (S.𝔸 O N)) : Ideal ((S.above h).𝔸 O N) := 𝔰.comap (push O ((S.above h).toTor S N h))

def comp (ψ : F.G → A) (v : S.primes) (h : S.H) : A := ψ (S.out (S.art (S.part {v} h)))
def nrm (ψ : F.G → A) : Set S.H := {h | ∀ v, comp S ψ v h = 0}
def seen (ψ : F.G → A) (w₀ : Place p) (N : ℕ) : Set (S.Tor (N + 1)) := {t | ∀ i v, comp S ψ v (t i) = 0 ∨ i = 0 ∧ v.1 = F.prime w₀}
def torsionUniformiserSubgroup (ψ : F.G → ℤ_[p]) : Set S.H :=
  {h | ∀ v, IsOfFinOrder (S.proj v h) ∨ v.1.place.IsDeep F.G ∧ ¬ Van ψ v.1.place ∧ comp S ψ v h = 0}

open Classical in
def splitRank (ψ : F.G → ℤ_[p]) : ℕ := F.d + {v ∈ S.primes | v.place.IsDeep F.G ∧ Van ψ v.place}.card

def CutsCl (B : Set S.H) (m R : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharP Ω p] [Infinite Ω], Cuts (tors Ω S.LevelClassGroup ⊔ augIdeal Ω (S.art '' B)) m R
def CutsLink (𝔭 : Ideal S.Λ) (a : S.H) (B : Set S.H) (m R : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharP Ω p] [Infinite Ω] (x : Pt ℤ_[p] S.LevelClassGroup Ω), RingHom.ker x = 𝔭 →
    Cuts (tors Ω S.LevelClassGroup ⊔ augIdeal Ω (S.art '' B) ⊔ Ideal.span {x.taylor S.zeta, x.taylor (S.zetaDifferential (S.kummerClass a))}) m R

structure IsTowerSeed (ψ ξ : F.G → ℤ_[p]) (𝔰 : Ideal (S.𝔸 O N)) : Prop where
  towers : IsTowers S ψ ξ
  seed : S.IsSeedPt 𝔰
  link : ∀ i j, i < j → S.zeta ∈ S.ratios 𝔰 i j → IsTowerLink S ψ ξ (S.ratios 𝔰 i j)

end ArtinAllFields.BaseChange₃
