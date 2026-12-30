import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductPieces
import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.Tempered
import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.FamilyMember
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ParameterUniqueness
namespace ArtinSoluble.X.L7
open ArtinGaloisProofs.TowerMemberLocalComponents ArtinGaloisProofs.FamilyCount

theorem splitFamilyTemperedMember_holds (hP : ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises) : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces.SplitFamilyTemperedMember := by
  obtain ⟨tr, -, -, -, -, e1, -, -, -, -, -, -, -, sl, -, -, sp, -⟩ := hP
  intro k _ _ k' L K _ _ hS T gc _ g n Tw hN i v h hv a ε r hL
  have hw : (g.Qs v h).w ∈ Tw.S := by classical rw [(g.hs v h).1]; exact Finset.mem_subtype.1 hv
  constructor
  · obtain ⟨t, m, ⟨N, _, φ, c⟩, M⟩ := ArtinGaloisProofs.EllipticSupercuspidalDual.mem_ex Tw i
    obtain rfl : N = 2 * n + 1 := M.1.1.trans hN
    exact ⟨t, m, φ, c, M⟩
  obtain ⟨t, ⟨⟨N, pos, φ, c⟩, M⟩, e⟩ := i.2.2
  obtain rfl : N = 2 * n + 1 := M.1.1.trans hN
  have s := member_sph M
  choose σ l _ using comp_gen tr _ s
  refine ⟨σ _, ?_, fun _ m _ _ M' => loc_all tr hN.symm (e.le m).2 hw M M' (l _)⟩
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL s
  obtain ⟨w, m⟩ := Tw.ne
  obtain ⟨temp, -⟩ := tr.caraianiRamanujanSupercuspidalCase a ε r hL k ⟨_, pos, φ, c⟩ Φ M.1.2.2 ⟨n, rfl⟩ ⟨w, σ w, l w, sc_sd sp sl e1 M m (l w)⟩ hΦ
  obtain ⟨hn, par⟩ := (tr.compF a ε r hL k _ s).2.2 Φ hΦ
  exact weilDeligne_tempered_of_cast hn _ (weilDeligne_tempered_of_iso ((par (g.Qs v h).w _).1 ⟨σ _, l _, wd_iso_refl _⟩) (temp _))

theorem ParIso_holds (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (ne : ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty) (m : ArtinGalois.AdelicMeasuresSpectralDensities.TrMeas) : ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.ParIso := ArtinGaloisProofs.ParameterIsomorphism.parIso tr ne m

end ArtinSoluble.X.L7
