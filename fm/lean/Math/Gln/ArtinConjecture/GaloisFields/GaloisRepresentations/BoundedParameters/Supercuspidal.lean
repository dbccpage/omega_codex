import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalBounded
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.locBddS
open LocalCorrespondence (lf)
open ArtinGalois.Aut

theorem unr_bdd (hT : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hLLC : LocalCorrespondence.LLC) (L : ArtinGalois.AutomorphicParameterComparison.Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (f : RamanujanSelberg.Form k) (hM : Tw.Member e t f) (v : RamanujanSelberg.Pl k)
    (hv : v ∉ Tw.S) (σ : LocalCorrespondence.Irr (lf v) f.n) (hσ : Loc v f.φ σ) : Bd (r _ f.n σ) := by
  have hsph : Sph f.φ := hM.1.2.2.1
  obtain ⟨hU, hroots⟩ := ArtinGalois.TopN3.nSatRec2_holds (x2 hLLC L) L2 k f.n f.φ v (t ⟨v, hv⟩) f.cusp hsph (hM.2.2.1 ⟨v, hv⟩)
    a ε r hL (r _ f.n σ) ⟨σ, hσ, ArtinGaloisProofs.SatakeLocalReciprocity.iso_refl _⟩
  obtain ⟨Φ, hΦ⟩ := frob hLLC (lf v)
  refine bdd_unr _ hU Φ hΦ fun z hz => ?_
  rw [hroots Φ hΦ] at hz
  exact hT k Tw e t ⟨f, hM⟩ ⟨v, hv⟩ z hz

theorem sc_irr (hLLC : LocalCorrespondence.LLC) (L : ArtinGalois.AutomorphicParameterComparison.Lent) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : DworkFamily.St.Fld} [NumberField k]
    (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (hSC : IsSupercuspidalAt v f.φ) (σ : LocalCorrespondence.Irr (lf v) f.n) (hσ : Loc v f.φ σ) :
    (r _ f.n σ).Irr := by
  obtain ⟨σ0, h0, hsc⟩ := hSC
  have hi := (hL.2.2.inj _ _ σ0 σ).1 (ArtinGalois.TopN2.localComponentsUniqueOf_holds (x2 hLLC L) k f.n f.φ v σ0 σ h0 hσ)
  exact ArtinGaloisProofs.SatakeLocalReciprocity.irr_of_iso (ArtinGaloisProofs.SatakeLocalReciprocity.iso_symm hi) ((hL.2.2.sc _ _ σ0 f.pos).1 hsc)

theorem tempered_of_bounded_at_one_place (L : ArtinGalois.AutomorphicParameterComparison.Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : DworkFamily.St.Fld} [NumberField k]
    [IsCMField k] (f : RamanujanSelberg.Form k) (hsph : Sph f.φ) (v1 : RamanujanSelberg.Pl k) (σ1 : LocalCorrespondence.Irr (lf v1) f.n) (hσ1 : Loc v1 f.φ σ1)
    (hb : Bd (r _ f.n σ1)) (v : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (lf v) f.n) (hσ : Loc v f.φ σ) : (r _ f.n σ).IsTemperedParameter := by
  have hBF := ArtinGalois.ComparisonReductions.finitePlaceComparisonOfLocalGlobal_holds L2 L k f hsph
  obtain ⟨π, hπ⟩ := hBF.1
  have hC := hπ.1
  have hU := hπ.2.1
  obtain ⟨ψ, hRec⟩ := ((L.fn.1.2.2 a ε r hL).1 k f.n π hC).2.1
  have loc_rec : ∀ (u : RamanujanSelberg.Pl k) (τ : LocalCorrespondence.Irr (lf u) f.n), Loc u f.φ τ →
      ∃ τ' : LocalCorrespondence.Irr (lf u) f.n, (r _ f.n τ).Iso (r _ f.n τ') ∧ (r _ f.n τ').Iso (ψ.fin u) := by
    intro u τ h
    obtain ⟨τ', h1, h2⟩ := hRec.1 u
    exact ⟨τ', (hL.2.2.inj _ _ τ τ').1 (L.ck.1.1 k f.n π u τ τ' ((hBF.2 π hπ u τ).1 h) h1), h2⟩
  have hRam := (((L.fn.1.2.2 a ε r hL).2.2.2 ℚ).2.2.2.2 k (Or.inr inferInstance)).1 f.n π ψ hC hU hRec
  obtain ⟨σ', i1, i2⟩ := loc_rec v1 σ1 hσ1
  obtain ⟨C, hCb⟩ := bd_iso i2 (bd_iso i1 hb)
  have hT := (hRam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1, C, hCb⟩)))))).2.1
  obtain ⟨τ', j1, j2⟩ := loc_rec v σ hσ
  exact ArtinGaloisProofs.RamanujanSupercuspidalIntegralExponents.tempered_of_iso j1 (ArtinGaloisProofs.RamanujanSupercuspidalIntegralExponents.tempered_of_iso j2 (hT.1 v))

theorem main (hT0 : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hLLC : LocalCorrespondence.LLC) (L : ArtinGalois.AutomorphicParameterComparison.Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) : ArtinGalois.DeepLocalFacts.LocBddS := by
  unfold ArtinGalois.DeepLocalFacts.LocBddS
  intro a ε r hL k _ _ Tw e t f hM v σ hσ
  have hsph : Sph f.φ := hM.1.2.2.1
  show Bd (r _ f.n σ)
  by_cases hv : v ∈ Tw.S
  · have hSC : IsSupercuspidalAt v f.φ := by
      rcases Finset.mem_union.1 hv with hd | hf
      · exact ellsc (ArtinGalois.TopN3.nLocEx2_holds (x2 hLLC L) L2) k f e v hsph (hM.2.2.2.1 v hd)
      · exact (hM.2.2.2.2 v hf).2
    have hI := sc_irr hLLC L hL f v hSC σ hσ
    have := ArtinGaloisProofs.e_e51.infinite_places₄ k
    obtain ⟨v1, hv1⟩ := Infinite.exists_notMem_finset Tw.S
    obtain ⟨σ1, hσ1⟩ := ArtinGalois.TopN3.nLocEx2_holds (x2 hLLC L) L2 k f.n f.φ v1 f.cusp hsph
    have hT := tempered_of_bounded_at_one_place L L2 hL f hsph v1 σ1 hσ1 (unr_bdd hT0 hLLC L L2 hL Tw e t f hM v1 hv1 σ1 hσ1) v σ hσ
    obtain ⟨Φ, hΦ⟩ := frob hLLC (lf v)
    exact bdd_irr _ hI (norm_det_eq_one_of_irreducible_tempered _ hI hT) Φ hΦ
  · exact unr_bdd hT0 hLLC L L2 hL Tw e t f hM v hv σ hσ

end ArtinGaloisProofs.locBddS

theorem ArtinGalois.LocalBoundedLanglands.localBoundedOfTemperedLanglands_holds : ArtinGalois.LocalBoundedLanglands.LocalBoundedOfTemperedLanglands := by
  unfold ArtinGalois.LocalBoundedLanglands.LocalBoundedOfTemperedLanglands
  exact fun hT hLLC L L2 => ArtinGaloisProofs.locBddS.main hT hLLC L L2
