import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Statement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

variable (D n) in
def CharacterOrdering.last : CharacterOrdering D n := fun v => if v ∈ DistinguishedWildPrimes D then Equiv.addLeft (Fin.ofNat _ (n / 2 + 1)) else 1

variable (b) in
inductive CharacterOrdering.Path : CharacterOrdering D n → ℕ → Prop
  | nil : Path 1 0
  | step {σ : CharacterOrdering D n} {c v} {j : Fin n} : Path σ c → (σ.blk b).IsStep v j → Path (σ * .step v j) (c + v.1.place.locDeg D.K.G)

variable (D) in
def Ex.degree (k : ℕ) : ℕ := (k + 1) ^ 2 * ∑ᶠ v ∈ DistinguishedWildPrimes D, v.1.place.locDeg D.K.G

namespace Frame
variable (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (Z : Set (𝔣.Ops 𝔫)) (J : Ideal (𝕋 (OO W) D.K n))

def wInLimitRing : OO 𝔣.Λ := ultraLimitHom _ fun _ => .X 𝔣.w
def δR (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) : OO 𝔣.Λ := ultraLimitHom _ fun _ => (𝔣.y.δ i (S.loc v.1.place g.1)).1
def weightIdeal₂ (𝔠 : Cond D.K) : Ideal (OO 𝔣.Λ) := (rel₀ _ n S ⊔ relWt _ n 𝔠).comap 𝔣.ι
def framePermuteCharacters (σ : CharacterOrdering D n) : OO 𝔣.Λ →+* OO 𝔣.Λ := Classical.epsilon fun f => ∀ a, 𝔣.ι (f a) - permuteCharacters _ σ (𝔣.ι a) ∈ rel₀ _ n S

def cxR (τ : 𝔣.Tower 𝔫) (ρ : OO 𝔣.Λ →+* B) : OrdinaryComplexParts B (𝔣.Ops 𝔫) :=
  ⟨(𝔫.cx S (ρ.comp (Sh.lim _)) ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ), fun T => (𝔫.op _ ⊥ T).app _⟩

def monos : Submonoid (𝔣.Ops 𝔫) := .closure (Z ∪ {T | ∃ v k, T = 𝔫.hecke _ S _ v k})

structure HasTheta : Prop where
  deep : S.IsDeep
  letter : ∀ T ∈ Z, 𝔣.IsLetter T
  line : 𝔣.IsLine 𝔫 J
  ex : ∃ Y : Ideal _, Y.IsPrime ∧ Cond.all (OO W) n {} S ≤ Y ∧ J = hecke Y

def ThVal (g : 𝕋 (OO W) D.K n →+* B) (T : 𝔣.Ops 𝔫) (r : B) : Prop := ∃ a b, 𝔣.Th J T a b ∧ IsUnit (g b) ∧ g b * r = g a

end ArtinAllFields.EF.RankInduction₂.Frame
