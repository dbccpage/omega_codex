import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.NonZeroDivisors.CharacterSums
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Product
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem val_ne (𝔷 : ZetaOperatorFamily 𝔱) {A : D.Cls} {𝔶 : Ideal (𝒰 (OO W) D.K n)} (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, (𝔷.zetaAlphabet true S).Generic A 𝔶 b → ∀ l : (𝔷.zetaAlphabet true S).L, ∃ l' : (𝔷.zetaAlphabet true S).L, l'.1.1 = l.1.1 ∧
      (𝔷.zetaAlphabet true S).val 𝔶 (gen ((blk D b).locus 𝔶 S)) l' ≠ 0 := by
  filter_upwards [ArcLemmas.MeasureNonZeroDivisors.ind_split 𝔷 y] with S H r l
  obtain ⟨N, hN, -, reg⟩ := l.2.reg rfl
  have ok := ArcLemmas.MeasureNonZeroDivisors.admissible_of_isDeep (TowerConstituents.deep r.toReady) l.2.le
  obtain ⟨U, g, k, le, ne⟩ := ArcLemmas.MeasureNonZeroDivisors.Ind.ne (ArcLemmas.MeasureNonZeroDivisors.IndAt.on_blk r.toReady (H _ _ ok N hN reg) b)
  exact ⟨⟨(l.1.1, ⟨l.1.2.S, U, g, k⟩), l.2.le, fun _ => ⟨N, hN, le, reg⟩, (ok U g k).letter⟩, rfl, ne⟩

end ArtinAllFields.EF.Rat.CompressionRigidity
