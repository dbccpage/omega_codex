import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.FlatOverTorus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [IsScal p W] [CommRing A] {S T : F.Lev} {𝔣 : Frame W 0 S}

theorem Root.rigid [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] (ρ : Root 𝔣) (𝔫 : Sh.Num F) (dp : S.IsDeep) (full : S.Full) {Z : 𝔫.Ops 1 S (Sh.TruncatedStageRing 𝔣.Λ)}
    (z : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, MC.MainConjecturePropagation.KatzOperator.H₀ ((Z i).on (𝔫.X.principalSeriesAt (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2) (𝔫.stageCharacter₂ ρ.y.st i)) ∅) = 0) {k : Type} [Field k] [CharZero k]
    (f : OO 𝔣.Λ →+* k) (j) : HomologicalComplex.homologyMap (𝔫.patchedOperatorEnd (f.comp (Sh.lim _)) ⊥ Z ρ.y.st) j = 0 := by
  obtain ⟨O, _, _, _, _, _, ⟨κ⟩⟩ := exists_cohen W (algebraMap (ArtinSoluble.L.Op.Witt p) W) F
  obtain ⟨fin, δ, un, tf, fl⟩ := ρ.exists_flat dp O
  have : ArtinSoluble.CA.IsCNL (OO 𝔣.Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) from {}
  exact (rigid_of κ 𝔫 fin (x := Sh.lim 𝔣.Λ) (by exact Sh.isLim_lim _) full (ρ.ok dp) un fl z f j :)

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
