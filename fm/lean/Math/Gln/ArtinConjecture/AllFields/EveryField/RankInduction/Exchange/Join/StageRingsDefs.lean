import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Defs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

structure Ex.Stages (𝔣 : Frame W n S) (ρ : OO 𝔣.Λ →+* A) where
  R : ℕ → Type
  [ring : ∀ j, CommRing (R j)] [alg : ∀ j, Algebra ℤ_[p] (R j)] [st : ∀ j, Sh.IsSt p (R j)]
  φ : CharacterOrdering D n → ∀ j, Sh.TruncatedStageRing 𝔣.Λ j →+* R j
  x : Sh.StageRingProduct R →+* A
  ae : Sh.FactorsThroughGerm x
  eq : ∀ σ, (ρ.comp (𝔣.framePermuteCharacters σ)).comp (Sh.lim _) = x.comp (Sh.sqMap (R := Sh.TruncatedStageRing 𝔣.Λ) fun i => φ σ i.1)
  sub : ∀ σ j, ∃ s : Sh.TruncatedStageRing 𝔣.Λ j →ₐ[W] Sh.TruncatedStageRing 𝔣.Λ j, φ σ j = (φ 1 j).comp s.toRingHom
  zp : ∀ σ j z, φ σ j (algebraMap ℤ_[p] _ z) = algebraMap _ _ z
  ker : ∀ σ τ (a a' : 𝔣.Λ), ρ (𝔣.framePermuteCharacters σ (ultraLimitHom _ fun _ => a)) = ρ (𝔣.framePermuteCharacters τ (ultraLimitHom _ fun _ => a')) → ∀ j, φ σ j (algebraMap _ _ a) = φ τ j (algebraMap _ _ a')

namespace Ex.Stages
attribute [instance] ring alg st
variable {𝔣 : Frame W n S} {ρ : OO 𝔣.Λ →+* A} (𝔰 : Stages 𝔣 ρ) (𝔫 : Sh.Num D.K) (σ τ : CharacterOrdering D n)

abbrev y : Sh.Datum (n + 1) (Sh.StageRingProduct 𝔰.R) S := 𝔣.y.st.map (Sh.sqMap (R := Sh.TruncatedStageRing 𝔣.Λ) fun i => 𝔰.φ σ i.1)
abbrev push (T : 𝔣.Ops 𝔫) : 𝔫.Ops (n + 1) S 𝔰.R := 𝔫.push S (R := Sh.TruncatedStageRing 𝔣.Λ) (fun i => 𝔰.φ σ i.1) T

def cx (V : Sh.Tower (n + 1) 𝔫.K 𝔰.R) : OrdinaryComplexParts A (𝔣.Ops 𝔫) := ⟨(UnipotentRadical₂.patchedChartComplex 𝔫 𝔰.x (𝔰.y 1)).obj V, fun T => UnipotentRadical₂.opW 𝔫 𝔰.x (𝔰.y 1) (𝔰.push 𝔫 σ T) V⟩
def ord : OrdinaryComplexParts A (𝔣.Ops 𝔫) := 𝔰.cx 𝔫 σ (𝔫.ordWild (𝔰.y σ))

def IsOrderingTransform (c : ℕ) (γ : CyclicPatchedModules.Mat (𝔰.ord 𝔫 σ).X (𝔰.ord 𝔫 τ).X) : Prop := UnipotentRadical₂.IsTransform₂ 𝔫 𝔰.x (𝔰.y 1) (V := 𝔫.ordWild (𝔰.y σ)) (W := 𝔫.ordWild (𝔰.y τ)) c γ

end ArtinAllFields.EF.RankInduction₂.Ex.Stages
