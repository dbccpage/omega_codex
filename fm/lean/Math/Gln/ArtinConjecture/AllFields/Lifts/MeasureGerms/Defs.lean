import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Euler
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.GaloisLifts.MeasureGerms
open ArtinSoluble Iwasawa Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (A : Type) (S : F.Lev) {R ι : Type} [CommRing A] [CommRing R] [Algebra A R]
  [Fintype ι] [DecidableEq ι] (W : MatRep F.G ι R) (θ : Iwasawa R S.LevelClassGroup)

def universalCharacterTwist : MatRep F.G ι (Iwasawa R S.LevelClassGroup) := (W.map (algebraMap R _)).twist ((univChar R S.LevelClassGroup).comp S.toCl.toMonoidHom)

theorem universalTwist_apply₂ (g i j) : universalCharacterTwist S W g i j = of R (S.toCl g) * algebraMap R _ (W g i j) := rfl

structure IsXi : Prop where
  rep : W.IsRep A S.set
  span : letI := (mapCoeff S.LevelClassGroup (algebraMap A R)).toAlgebra
    (universalCharacterTwist S W).selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P) = Ideal.span {θ}

def ProP : Prop := ∀ g : F.G, ↑g ∈ proPKer p F.G → W g = 1

variable {S} in
def dd [PComplete p R] (η : F.G → ZMod p) (θ : Iwasawa R S.LevelClassGroup) : Iwasawa R S.LevelClassGroup := S.der ((ArtinAllFields.Pt.univ R S.LevelClassGroup).taylor θ) η

def Triv {M : Type} [Zero M] (Z : Set (Place p)) (η : F.G → M) : Prop := ∀ w ∈ Z, ∀ g : F.G, ↑g ∈ w.D → η g = 0

def jac (η η' : F.G → ZMod p) : R := S.der θ η * S.der θ (F.σ * η') - S.der θ η' * S.der θ (F.σ * η)

structure Smooth (Z : Set (Place p)) : Prop where
  zero : aug R _ θ = 0
  zero' : S.der θ F.σ = 0
  jac : ∃ η ∈ S.homs ℤ_[p], ∃ η' ∈ S.homs ℤ_[p], Triv Z η ∧ Triv Z η' ∧ jac S θ (BaseChange₃.bar η) (BaseChange₃.bar η') ≠ 0

variable (R) in
def cut (m : ℕ) (v : F.Prime) : Ideal (Iwasawa R S.LevelClassGroup) :=
  augIdeal R (S.art '' {a | IsOfFinOrder a ∧ ∀ u : S.primes, u.1 = v → S.proj u a = 1}) ⊔ tors R S.LevelClassGroup ^ (m + 1) ⊔ augIdeal R Set.univ ^ (m + 2)

structure JoinsIndicesAt [PComplete p R] (m : ℕ) (v : F.Prime) : Prop where
  zero : aug R _ θ = 0
  simple : ∃ η ∈ S.homs (ZMod p), η (tau v) = 0 ∧ S.der θ η ≠ 0
  coord : dd F.σ θ ∉ Ideal.span {θ} ⊔ cut S R m v

end ArtinAllFields.GaloisLifts.MeasureGerms
