import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}

structure NumberedSplittingAlgebra (𝔣 : Frame W n S) where
  Λ : Type
  [ring : CommRing Λ] [cnl : ArtinSoluble.CA.IsCNL Λ] [alg : Algebra 𝔣.Λ Λ] [algW : Algebra W Λ] [algZ : Algebra ℤ_[p] Λ] [tw : IsScalarTower W 𝔣.Λ Λ]
  [fin : Module.Finite 𝔣.Λ Λ] [free : Module.Free 𝔣.Λ Λ]
  y : Sh.Datum (n + 1) Λ S
  small : y.Small
  nb : y.Numbered
  same : y.Same (𝔣.y.map (algebraMap _ _))
  disc : ∃ e : 𝔣.Λ ≃ₐ[W] Λ, ∀ k, (∀ (v : Sh.Tame S) i, 𝔣.var k = .a ⟨v.1.1, v.2⟩ i → e (.X k) = (y.δ i v.φ).1 - 1) ∧
    ((∀ v i, 𝔣.var k ≠ .a v i) → e (.X k) = algebraMap 𝔣.Λ Λ (.X k))
  st : ∀ j, Sh.TruncatedStageRing 𝔣.Λ j →ₐ[𝔣.Λ] Sh.TruncatedStageRing Λ j
  oo : OO 𝔣.Λ →+* OO Λ
  ultrapowerMap_lim : ∀ a, oo (Sh.lim _ a) = Sh.lim _ fun i => st i.1 (a i)
attribute [instance] NumberedSplittingAlgebra.ring NumberedSplittingAlgebra.cnl NumberedSplittingAlgebra.alg NumberedSplittingAlgebra.algW NumberedSplittingAlgebra.algZ NumberedSplittingAlgebra.tw NumberedSplittingAlgebra.fin NumberedSplittingAlgebra.free

end ArtinAllFields.EF.RankInduction₂.Purity₃
