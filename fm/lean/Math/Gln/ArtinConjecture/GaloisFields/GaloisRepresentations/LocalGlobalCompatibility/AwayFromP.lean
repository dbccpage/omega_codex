import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.TameData
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.Statement
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.GaloisImage
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RelativeDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.RankOneTransfer
import Gln.ArtinConjecture.GaloisFields.NumberFields.FieldChains.DatumTotallyComplex
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem ArtinGalois.Fam.InductionLocalCompatibility.inducedLocalGlobalOffPReduction_holds : ArtinGalois.Fam.InductionLocalCompatibility.InducedLocalGlobalOffPReduction := by
  unfold ArtinGalois.Fam.InductionLocalCompatibility.InducedLocalGlobalOffPReduction ArtinGalois.Fam.DescentLocalParameters.InducedLocalGlobalCompatOffP
  intro hUS hLI hFI _ B D A η φ hH a ε r hL v σ i hLoc hi hv
  obtain ⟨hIns, -, h100, -, -, -, -, hfo, -, -, hNF, χ, hχ, hφ, hBel, hWk⟩ := hH
  have hA : A.Ari η := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h100 hfo
  have hMid : A.Mid D.K := ArtinGaloisProofs.DescentMatchAlmostAll.mid A
  have hk : D.kF ≤ D.K := hMid.1.1
  obtain ⟨ι, hft, wv, e, P, Vi, hOv, hPar, hInd, hUnr, i', hi', hch'⟩ :=
    hLI hIns B D A η hA D.K hMid (D.K ⊔ A.M) le_sup_left rfl χ ⟨hχ, hBel.1⟩
      (fun ar ε r hL w V j hp hV hj => ArtinGaloisProofs.ConjugatePlaceSatake.isWeilDeligneAwayFromP_of_belongs hBel hL hp hV hj) v hv a ε r hL
  obtain ⟨U, hSum, hUu, hUc⟩ := hUS (lf v) B.p Vi hUnr
  let _ := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
  have hfin : Module.finrank D.K ↥(D.K ⊔ A.M) = B.p := by
    rw [ArtinGaloisProofs.LocalInductionOfCharacter.finrank_rel le_sup_left]
    exact ArtinGaloisProofs.LocalInductionOfCharacter.relIndex_p A hMid.1
  have hfd : FiniteDimensional D.K ↥(D.K ⊔ A.M) :=
    FiniteDimensional.of_finrank_pos (by rw [hfin]; exact B.fp.out.pos)
  have hL3 := hIns.l3b D.K (D.K ⊔ A.M) le_sup_left D.N (show 0 < D.N from B.fp.out.pos) χ hχ φ hφ hfd hWk v ι wv e
    hOv a ε r hL P hPar Vi hInd U hSum
  have hSumV : LocalCorrespondence.WD.IsSum U 0 (r _ _ σ) := hL3.2 _ ⟨σ, hLoc, 1, by simp, fun w => by simp⟩
  obtain ⟨-, hall⟩ := ArtinGalois.Fam.LocalInductionOfCharacter.wGal_holds D.K v
  obtain ⟨hex, P0, hP0, hine⟩ := hall i hi
  obtain ⟨hex', -, -, -⟩ := hall i' hi'
  obtain ⟨U', hSum', hUu', hUc'⟩ :=
    hUS (lf v) B.p (ArtinGaloisProofs.LocalInductionOfCharacter.InducedWeilDeligneRep A η i hex hi hk hP0 hv hine) (ArtinGaloisProofs.LocalInductionOfCharacter.Vw_unramified A η i hex hi hk hP0 hv hine)
  have : IsTotallyComplex D.K := ArtinGalois.ZCoh.datumTotallyComplex_holds D
  obtain ⟨Φ, t, hΦ, ht1, ht2, ht3⟩ := ArtinGaloisProofs.CompatibilityOffP.tame_src hIns.hecke.2.2.1 B D.K v hv i hi hL
  obtain ⟨f, hf⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := D.K) P0 hP0.1
  obtain ⟨g, hg⟩ := hex Φ
  obtain ⟨g', hg'⟩ := hex' Φ
  have hpc : ∏ j, (X - C ((U j).ρ Φ 0 0)) = ∏ j, (X - C ((U' j).ρ Φ 0 0)) := by
    rw [← hUc Φ hΦ, ← hUc' Φ hΦ, hch' Φ g' hΦ hg', ArtinGaloisProofs.LocalInductionOfCharacter.charpoly_Vw_eq_map_charpoly_indRep A η i hex hi hk hP0 hv hine Φ g hg,
      ← hFI B D A η hA D.K hMid v hv i' hi' Φ g' hΦ hg' P0 f hP0 hf, hFI B D A η hA D.K hMid v hv i hi Φ g hΦ hg P0 f hP0 hf]
  obtain ⟨hN, Y, hY⟩ := ArtinGaloisProofs.CompatibilityOffP.conj_of_sum hUu hUu' hSumV hSum' hΦ hpc
  refine ⟨Φ, t, 1, Y, hΦ, ht1, ht2, ht3, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_⟩
  intro m w g hw hgw
  rw [hN, smul_zero, IsNilpotent.exp_zero, _root_.one_zpow, Units.val_one, mul_one, mul_one, ArtinGaloisProofs.CompatibilityOffP.nrm_zero, one_smul,
    ← hY]
  congr 1
  have hgK : g ∈ Gal D.kF := ArtinGaloisProofs.LocalInductionOfCharacter.gal_anti hk (ArtinGaloisProofs.LocalInductionOfCharacter.img_mem i hi hgw)
  show _ = ArtinGaloisProofs.LocalInductionOfCharacter.inducedWeilRepresentation A η i hex hi hk (Φ ^ m * w)
  rw [ArtinGaloisProofs.LocalInductionOfCharacter.inducedWeilRepresentation_apply, ArtinGaloisProofs.LocalInductionOfCharacter.img_uniq i (ArtinGaloisProofs.LocalInductionOfCharacter.gal_spec i hex _) hgw,
    ← ArtinGaloisProofs.LocalInductionOfCharacter.indRep_val A η hgK]
