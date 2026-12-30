import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummandDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand.Assembly
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand.FittingSummand
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.CochainProjection
namespace ArtinSoluble.L.PatchedFamilies.OrdinarySummand
open CategoryTheory ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting ArtinGaloisProofs.RetractFromCohomologyInjection
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D} {n cc : ℕ} {w w' : RamanujanSelberg.Pl D.K} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}

theorem op_comm (hop : OpHyp D c W0 n 𝔞 cc) {ψ ψ'} (hw : D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (h : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ)
    (h' : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ') : cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ := by
  suffices e : ψ ≫ ψ' = ψ' ≫ ψ from ArtinGaloisProofs.LevelMatchingDescent.fmap_comm (groupCohomology.cochainsFunctor _ _) e
  have hw : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
    rcases hw with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
    exacts [⟨v, .inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩, ⟨v, .inr hv, h⟩]
  rcases ne_or_eq w' w with e | rfl
  · exact distinctPlacesCommuteAllBases_holds J D c W0 n 𝔞 cc ψ ψ' w hop h (.inl ⟨w', e, h'⟩)
  rcases h.resolve_left (fun a => a.1 hw) with ⟨a, π, h⟩ | ⟨a, h⟩ <;>
    rcases h'.resolve_left (fun a => a.1 hw) with ⟨a', π', h'⟩ | ⟨a', h'⟩
  · exact upOperatorsCommuteForUniformisers_holds J D c W0 n 𝔞 cc ψ ψ' w' π π' hop a h h'
  · exact (not_mem_both_place_sets D n w' a a').elim
  · exact (not_mem_both_place_sets D n w' a' a).elim
  · exact positiveOperatorsCommute_holds J D c W0 n 𝔞 cc ψ ψ' w' hop a h h'

theorem comm_ops {πU ψT ψU ψP ψM} (hok : HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM) {t}
    (ht : ∀ w ψ, D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → cochainMapOfHom D ψ ≫ t = t ≫ cochainMapOfHom D ψ) :
    ∀ u, Sum.elim (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) u ≫ t = t ≫ Sum.elim (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) u := by
  obtain ⟨-, hU, hP, hM⟩ := hok
  have bP := fun w i hi => ht _ (ψP w i) (.inr (Subtype.prop w)) (.inr (.inr ⟨w.2, .inl ⟨i, hP w i hi⟩⟩))
  have bM := fun w i hi => ht _ (ψM w i) (.inr (Subtype.prop w)) (.inr (.inr ⟨w.2, .inr (.inl ⟨i, hM w i hi⟩)⟩))
  rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
  · exact ht w.1 (ψU w) (.inl w.2) (.inr (.inl ⟨w.2, _, hU w⟩))
  · exact bP w _ le_rfl
  · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (bP w j.1 (by omega)) _ _
  · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (bM w j.1 (by omega)) (bP w _ le_rfl) _ _

theorem exists_model (hD : D.Neat) (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (h1 : 1 ≤ cc) :
    ∃ Y M, Nice Y M ∧ (∀ j, Finite (Y.X j)) ∧ Nonempty (HomotopyEquiv (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) Y) := by
  obtain ⟨w0, hw0, htf⟩ := hD
  obtain ⟨-, ho, hc⟩ := levelSubgroupOpenCompactAllBases_holds J D n cc h1
  obtain ⟨Y, top, hz, hY, e⟩ := lem5A_holds J D _ (coefficientModuleRep D c W0 n 𝔞 cc) (opsIn2.2.1 J D n cc w0 hw0 htf) ho hc
  obtain ⟨_, _, -⟩ := descendedLatticeFreeSpanningAllBases_holds J D c W0
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  choose r s t hts using hY
  exact ⟨Y, top, ⟨fun j => Module.Projective.of_split (s j) (t j) (hts j),
    fun j hj x => (ModuleCat.isZero_iff_subsingleton.1 (hz j hj)).elim x 0⟩, fun j => Finite.of_injective (s j)
      (Function.LeftInverse.injective (g := t j) fun x => LinearMap.congr_fun (hts j) x), e⟩

theorem summand_open (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (hop : OpHyp D c W0 n 𝔞 cc)
    {πU} (hM : MatchT W0 C πU n 𝔞 cc) : Nonempty (Summand C n 𝔞 cc) := by
  obtain ⟨ψT, ψU, ψP, ψM, hok, f, hf, hT⟩ := hM
  obtain ⟨Y, M, hY, hYf, ⟨e⟩⟩ := exists_model (W0 := W0) hD hfin hop.2.1
  obtain ⟨m, hm⟩ := C.bnd
  have hc := fun w ψ (h : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ) => comm_ops hok fun _ _ a b => op_comm hop a b h
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  obtain ⟨i, r, hir, H⟩ := exists_ret (nice_mono (nice_base C n 𝔞 (hm n)) (le_max_left m M))
    (nice_mono hY (le_max_right m M)) hYf (finite_homology hYf e) e (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) f hf
    fun u v => comm_ops hok (fun w ψ _ h => (hc w ψ h v).symm) u
  refine ⟨⟨hop.2.1, hop.2.2, i, r, ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy hir, fun w k ψ hψ => ?_, fun w hw π ψ hψ => ?_⟩⟩
  · refine ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy ((H _ (hc w.1 ψ (.inl ⟨w.2, .inl ⟨k.1 + 1, by omega, k.2, hψ⟩⟩))).1 _ ?_)
    rw [top_eq w.2 hψ (hok.1 w k)]
    exact Hq.of_homotopy (hT (w, k)).some
  · obtain ⟨s, hs⟩ := uOperatorUniformizerChange_holds J D c W0 n 𝔞 cc hop w hw _ _ _ _ (hok.2.1 ⟨w, hw⟩) hψ
    obtain ⟨u, v, h1, h2, h3⟩ := (H _ (hc w ψ (.inr (.inl ⟨hw, π, hψ⟩)))).2 (.inl ⟨w, hw⟩) fun q => by
      rw [hs, cohomologyEnd_smul₂, fittingInvertiblePart_smul]; rfl
    exact ⟨⟨u, v, (ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h1).some, (ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h2).some⟩, ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h3⟩

end ArtinSoluble.L.PatchedFamilies.OrdinarySummand
