import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.UnramifiedRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.GenericOfSmallParameter

theorem gen_of_small (hL0 : LocalCorrespondence.LLC) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (x : LocalCorrespondence.LF) (n : ℕ) (τ : LocalCorrespondence.Irr x n) (hn : 0 < n) (hsm : ArtinGalois.Par.SmallF (rec x n τ)) : τ.Generic := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have hS : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have hmod := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists hS a ε rec hL x M).2.2 n τ
  obtain ⟨D⟩ := (hL0.2.1.1 x).1
  have hG := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).good x M D.ψ D.cont D.ne
  refine (LocalCorrespondence.generic_induced_data_holds.genM x M n τ _ hG).2 ?_
  have hg : (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp).Good := M.tp.good (LocalCorrespondence.generic_induced_data_holds.good x n τ)
  refine (LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL LocalCoefficients.wlf (LocalCoefficients.ht hS) M.pt n _ _ hg hG).2 ?_
  rw [← hmod]
  obtain ⟨k, d, V, t, hV, hs, -⟩ := hsm
  have e1 := (LocalCorrespondence.dic.sum x M (Fin k) d V t n (rec x n τ)).1 hs
  choose b hb using fun i => ((LocalCorrespondence.dic.sp x M).2.2 _ (V i) 0).1 (hV i).1
  have hsmall : ∀ p ∈ M.par (rec x n τ), |p.2| < 1 / 2 := by
    intro p hp
    rw [e1] at hp
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hp
    rw [hb i] at hi
    simp [SymmetricPowerDeduction.Loc.shift] at hi
    rw [hi]
    simpa using (hV i).2
  intro p hp q hq hpq
  obtain ⟨-, j, hj1, -, hj3, hj4⟩ := hpq
  have h1 := abs_lt.1 (hsmall p hp)
  have h2 := abs_lt.1 (hsmall q hq)
  have c1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have c2 : ((SymmetricPowerDeduction.Loc.len _ p.1 : ℕ) : ℝ) + 1 ≤ j + (SymmetricPowerDeduction.Loc.len _ q.1 : ℕ) := by exact_mod_cast hj4
  linarith

end ArtinGaloisProofs.GenericOfSmallParameter
