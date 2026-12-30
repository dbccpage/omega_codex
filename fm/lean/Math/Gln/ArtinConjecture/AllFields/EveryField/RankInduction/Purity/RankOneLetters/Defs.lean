import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [IsScal p W] [CommRing A] {S T : F.Lev} {𝔣 : Frame W 0 S}

variable (𝔣) in
structure Root where
  δ : S.H →* 𝔣.Λˣ
  small : ∀ a, (δ a).1 - 1 ∈ maximalIdeal 𝔣.Λ
  wild : ∀ a, δ (S.part {v | Gal.Wild v.1} a) = 𝔣.y.δ 0 (S.part {v | Gal.Wild v.1} a)
  φ : ∀ v : Sh.Tame S, (δ v.φ).1 = 𝔣.y.s v 0
  τ : ∀ v : Sh.Tame S, (δ v.τ).1 = 1 + 𝔣.y.η v 0

namespace Root
variable (ρ : Root 𝔣)
def y : Sh.Datum 1 𝔣.Λ S := ⟨fun _ => ρ.δ, 𝔣.y.η, 𝔣.y.s⟩
def val (a : S.H) : 𝕋 (OO W) F 0 := 𝔣.ι (ultraLimitHom _ fun _ => (ρ.δ a).1)

structure IsGlob (g : 𝕋 (OO W) F 0 →+* A) : Prop where
  unit : ∀ a ∈ S.U, g (ρ.val a) = 1
  frob : ∀ v : TamePrime F, v.1 ∉ S.primes → g (ρ.val (S.sec (S.toCl (Gal.frob v.1)))) = 1 - g ((uT (OO W) F 0).a v 0)

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters.Root
