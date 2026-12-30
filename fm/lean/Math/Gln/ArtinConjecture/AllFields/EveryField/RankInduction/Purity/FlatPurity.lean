import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Family
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.CriticalComplex
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Hironaka
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S}
namespace LevelAlphabet.Generic
variable (G : 𝔞.Generic A 𝔶 b) {I : ℕ → Ideal (𝕋 (OO W) D.K n)} (hI : I = 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)))
  (inn : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶) (alone : 𝔞.Alone 𝔶 b 𝔭) (good : ¬ 𝔞.Bad 𝔶 b 𝔭)
include G hI inn alone good

omit hI inn alone good in
theorem _root_.ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity.liftingCondition : FlatPurity.FamilyHypotheses₂ b 𝔞 (hecke ((blk D b).locus 𝔶 S)) := by
  obtain ⟨r, f, k⟩ := G.ribbon rfl
  refine ⟨r, FlatPurity.noeth f, fun m => (k m).2, fun R _ _ _ g m ce l => ?_⟩
  have : ArtinSoluble.CA.IsCNL R := {}
  have i : Inner ((blk D b).locus 𝔶 S) ((blk D b).locus 𝔶 S) 𝔶 := PurityFamilies.inner_blk G.unob le_rfl
  obtain ⟨e, val, h, su, v⟩ := (PurityFamilies.exists_on G i G.pure G.good rfl ce (PurityFamilies.dvd_of_le G i G.pure G.good rfl ce l)).2
  exact ⟨e, val, su, h, v.has⟩

theorem flat : Flat I 𝔭 := by rw [hI]; exact (FlatPurity.main G inn alone good (FlatPurity.liftingCondition G)).1

theorem regular {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] {s : 𝒰 (OO W) D.K n →+* ResidueField R} (hs : RingHom.ker s = (blk D b).locus 𝔶 S)
    {g : 𝕋 (OO W) D.K n →+* R} (ov : ∀ r, residue R (g r) = s (data _ _ n r)) {m} (k : I m ≤ RingHom.ker g) :
    ∃ val, 𝔞.Deforms 𝔶 b (𝔱.crit n b S) s g val ∧ 𝔞.Cuts (𝔱.crit n b S) g val ∧
      ∀ X ∈ (𝔱.fr n S).polys {X | (𝔱.fr n S).IsLetter X}, ∃ a, ∃ c ∉ hecke 𝔭, g c * val X = g a := by
  rw [hI] at k; exact (FlatPurity.main G inn alone good (FlatPurity.liftingCondition G)).2 R s g m hs ov k

end LevelAlphabet.Generic
end ArtinAllFields.EF.RankInduction₂.Purity₃
