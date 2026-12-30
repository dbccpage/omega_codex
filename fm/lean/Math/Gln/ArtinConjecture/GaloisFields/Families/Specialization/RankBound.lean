import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.RankBound
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.RankBound
set_option autoImplicit false
theorem ArtinGalois.Fam.rankBound_holds : ArtinGalois.Fam.RankBoundOfLevelZeroSummand := by
  unfold ArtinGalois.Fam.RankBoundOfLevelZeroSummand
  exact fun h52 B D c W0 hN hS C hC =>
    ⟨fun i => C.rk 0 i, fun n i => ArtinGaloisProofs.ComplexRankBound.rk_le h52 W0 hN hS C hC n i⟩
