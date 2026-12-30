import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev}

variable (D n) in
abbrev CharacterOrdering : Type := WildPrime D.K → Equiv.Perm (Fin (n + 1))
def CharacterOrdering.step (v : WildPrime D.K) (j : Fin n) : CharacterOrdering D n := Pi.mulSingle v (Equiv.swap j.castSucc j.succ)
variable (O) in
def permuteCharacters (σ : CharacterOrdering D n) : 𝕋 O D.K n →ₐ[O] 𝕋 O D.K n := Dat.hom O { uT O D.K n with δ := fun v g i => (uT O D.K n).δ v g (σ v i) }
def CharacterOrdering.blk (σ : CharacterOrdering D n) (b : ℕ) : Cond D.K where
  wt v i := if h : i < n + 1 then (RankInduction₂.blk D b).wt v (σ v ⟨i, h⟩) else none

def Cond.IsStep (𝔠 : Cond D.K) (v : WildPrime D.K) (j : ℕ) : Prop := v ∈ DistinguishedWildPrimes D ∧ (𝔠.wt v j = none ∨ 𝔠.wt v (j + 1) = none)

def Cond.coll (𝔠 : Cond D.K) (v : WildPrime D.K) (j : Fin n) (𝔶 : Ideal (𝒰 O D.K n)) (S : D.K.Lev) : Ideal (𝒰 O D.K n) :=
  sat (Cond.all O n { 𝔠 with cut := fun u => {i | ¬ (u = v ∧ i = j)} } S ⊔ .span {r | ∃ g : Dec v.1,
    r = (uS O D.K n).δ v g j.castSucc - (uS O D.K n).δ v g j.succ ∨ ↑g ∈ Tors v.1 ∧ ∃ i k, r = (((uS O D.K n).c v g).y - 1) i k}) 𝔶

def Distant (J J' 𝔮 : Ideal (𝕋 O D.K n)) (c : ℕ) : Prop :=
  ∃ (x : Fin c → J) (d : Fin c → Tan (mkₐ O 𝔮) J'), (Matrix.of fun i k => (d i).1 (x k).1).det ≠ 0

end ArtinAllFields.EF.RankInduction₂
