import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.LocalReductions
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.LatticeMatrices
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.AbstractFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.HessianAtNode
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalInertiaExcision
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice

theorem picardLefschetzAt_of_dworkCoreAt (l : ℕ) [Fact l.Prime] (hc : DworkCoreAt l) : DworkPicardLefschetzAt l := by
  intro j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨W, hW, hr⟩ := hc j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨v, li, hs, hT⟩ := LatticeMatrixRankOne.act_basis hM hp hl h0 (LatticeMatrixRankOne.g0_one hp hd hg)
  exact LatticeMatrixRankOne.rank_le_one li hs hT hW hr

theorem picardLefschetzUnipotentAt_of_coreAt (l : ℕ) [Fact l.Prime] (hc : DworkUnipotentCoreAt l) : DworkPicardLefschetzUnipotentAt l := by
  intro j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨W, hW, hr, hU⟩ := hc j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨v, li, hs, hT⟩ := LatticeMatrixRankOne.act_basis hM hp hl h0 (LatticeMatrixRankOne.g0_one hp hd hg)
  exact ⟨LatticeMatrixRankOne.rank_le_one li hs hT hW hr, LatticeMatrixRankOne.sq_zero li hs hT hW hU⟩

theorem familyPicardLefschetzAt_of_reduction (l : ℕ) [Fact l.Prime] (hR : ReductionRankSubOneLe) (hQ : DworkPicardLefschetzAt l) : FamilyPicardLefschetzAt l := fun j => by
  refine ⟨FermatCohomologyPairing.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  obtain ⟨F, hF⟩ := ExplicitDworkFamily.fam_explicit l j hM hP hl
  refine ⟨F, fun t0 p g h1 h2 h3 => ?_⟩
  rw [hF]
  exact (hR l n _).trans (hQ j M hM n u hP hl (DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl (fermat_hypersurface_eigenspaces_allRanks l j)) t0 p g h1 h2 h3)

theorem familyUnipotentAt_of_reduction (l : ℕ) [Fact l.Prime] (hR : ReductionRankSubOneLe) (hQ : DworkPicardLefschetzUnipotentAt l) : FamilyUnipotentAt l := fun j => by
  refine ⟨FermatCohomologyPairing.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  obtain ⟨F, hF⟩ := ExplicitDworkFamily.fam_explicit l j hM hP hl
  refine ⟨F, fun t0 p g h1 h2 h3 => ?_⟩
  rw [hF]
  obtain ⟨a, b⟩ := hQ j M hM n u hP hl (DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl (fermat_hypersurface_eigenspaces_allRanks l j)) t0 p g h1 h2 h3
  exact ⟨(hR l n _).trans a, ExplicitDworkFamily.rd_sub_one_sq_eq_zero _ b⟩


end DworkFamily.DworkPicardLefschetz.LocalInertiaExcision

namespace DworkFamily.DworkPicardLefschetz

theorem primewiseReductions_holds : DworkFamily.DworkPicardLefschetz.PrimewiseReductions :=
  ⟨fun _ hE hQ => LocalInertiaExcision.nodeLocalStepAt_of_excision hE hQ,
   fun l _ hq hl hm => LocalInertiaExcision.dworkLocalInertiaTrivialAt_of_excision l hq hl hm,
   fun l _ hA hL hM => LocalInertiaExcision.dworkCoreAt_of_abstract l hA hL hM,
   fun l _ hA hL hM hLo => LocalInertiaExcision.dworkUnipotentCoreAt_of_abstract l hA hL hM hLo,
   fun l _ hc => LocalInertiaExcision.picardLefschetzAt_of_dworkCoreAt l hc,
   fun l _ hc => LocalInertiaExcision.picardLefschetzUnipotentAt_of_coreAt l hc,
   fun l _ hR hQ => LocalInertiaExcision.familyPicardLefschetzAt_of_reduction l hR hQ,
   fun l _ hR hQ => LocalInertiaExcision.familyUnipotentAt_of_reduction l hR hQ⟩

end DworkFamily.DworkPicardLefschetz

end
end
section

noncomputable section
namespace DworkFamily.DworkPicardLefschetz

theorem familyUnipotentOdd_of_local (hq : DoublePointCohomologyOdd) (hqu : DoublePointInertiaTrivialOdd) (hm : DworkMorseCharts) (hmu : DworkEquivariantMorseCharts) : FamilyUnipotentOdd := fun l _ hl =>
  primewiseReductions_holds.2.2.2.2.2.2.2 l red (primewiseReductions_holds.2.2.2.2.2.1 l (primewiseReductions_holds.2.2.2.1 l abstractPicardLefschetzUnipotent_holds (primewiseReductions_holds.1 l localCohomologyEtaleExcision_holds (hq l hl)) hm
    (primewiseReductions_holds.2.1 l (hqu l hl) localCokernelEtaleExcision_holds hmu)))

theorem familyPicardLefschetzOdd_of_local (hq : DoublePointCohomologyOdd) (hm : DworkMorseCharts) : FamilyPicardLefschetzOdd := fun l _ hl =>
  primewiseReductions_holds.2.2.2.2.2.2.1 l red (primewiseReductions_holds.2.2.2.2.1 l (primewiseReductions_holds.2.2.1 l abstractPicardLefschetz_holds (primewiseReductions_holds.1 l localCohomologyEtaleExcision_holds (hq l hl)) hm))

theorem of_local_char0 (hq : DoublePointCohomologyOdd) (hqu : DoublePointInertiaCharZeroOdd) (hm : DworkMorseCharts) (hmu : DworkEquivariantMorseCharts) : FamilyUnipotentOdd := fun l _ hl =>
  primewiseReductions_holds.2.2.2.2.2.2.2 l red (primewiseReductions_holds.2.2.2.2.2.1 l (primewiseReductions_holds.2.2.2.1 l abstractPicardLefschetzUnipotent_holds (primewiseReductions_holds.1 l localCohomologyEtaleExcision_holds (hq l hl)) hm
    (dworkLocalInertiaReductionCharZero_holds l (hqu l hl) localCokernelEtaleExcision_holds hmu)))

theorem familyPicardLefschetzOdd_of_doublePointCohomologyOdd (hq : DoublePointCohomologyOdd) : FamilyPicardLefschetzOdd := familyPicardLefschetzOdd_of_local hq dworkMorseCharts_holds

theorem familyUnipotentOdd_of_doublePoint_of_morseCharts (hq : DoublePointCohomologyOdd) (hqu : DoublePointInertiaCharZeroOdd) (hmu : DworkEquivariantMorseCharts) : FamilyUnipotentOdd :=
  of_local_char0 hq hqu dworkMorseCharts_holds hmu

theorem familyUnipotentOdd_of_doublePoint_charZero (hq : DoublePointCohomologyOdd) (hqu : DoublePointInertiaCharZeroOdd) : FamilyUnipotentOdd := familyUnipotentOdd_of_doublePoint_of_morseCharts hq hqu dworkEquivariantMorseCharts_holds

end DworkFamily.DworkPicardLefschetz

end
end
