import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {n : ℕ}
theorem ht_tr {l : ℕ} [Fact l.Prime] (L : PadicHodge.T.HodgeTateDeRhamProperties l) {k k' : Fld} (le : k ≤ k') (fd : FiniteDimensional ℚ k')
    {R R' : Rep n (Ql l)} (a : IsHom (Gal k) R) (a' : IsHom (Gal k') R') (i : Iso (Gal k') R R')
    (h : PadicHodge.isHodgeTateAboveEll k R) : PadicHodge.isHodgeTateAboveEll k' R' ∧ ∀ τ, PadicHodge.ht k' R' τ = PadicHodge.ht k R (τ.comp (incl le)) := by
  obtain ⟨X, hX⟩ := i
  have key := fun j : Qb →+* Ql l => (PadicHodge.local_properties_restrict_iso L (H := (Gal k).comap (PadicHodge.res j)) (H' := (Gal k').comap (PadicHodge.res j))
    (ρ := fun γ => R (PadicHodge.res j γ)) (ρ' := fun γ => R' (PadicHodge.res j γ))
    ((isOpen_Gal k').preimage ((PadicHodge.trans l).inj j).2.1) (fun _ m => gal_anti le m)
    fun _ m => hX _ m).2.2.2.1 (h j)
  refine ⟨fun j => (key j).1, fun τ => ?_⟩
  obtain ⟨j, hj⟩ := S.exists_ext' k' τ
  exact (S.ht_spec L a' (fun j => (key j).1) hj).2.uniq
    (((key j).2 1 _).1 (S.ht_spec L a h (j := j) (τ := τ.comp (incl le)) fun x => hj (incl le x)).2)
theorem hodgeTate_laws : WeilDeligneTheory.HodgeTateCompatible (rest galoisHodgeTateData₂) := fun _ _ r => ⟨ofG r, ofGaloisRep_val r, id, fun _ => rfl⟩
theorem padicHodgeGaloisLaws_of_laws (L : ∀ (l : ℕ) [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l) : PadicHodgeGaloisLaws where
  iso {ι K} r r' i h := by
    obtain ⟨m, a⟩ := r
    obtain ⟨m', a'⟩ := r'
    obtain rfl : m = m' := gIso_n i
    have := ht_tr (L ι.l) le_rfl K.fd (isHom_ofGaloisRep ⟨m, a⟩) (isHom_ofGaloisRep ⟨m, a'⟩)
      ((iso_mk (fun g => (ofGaloisRep_val ⟨m, a⟩ g).symm) fun g => (ofGaloisRep_val ⟨m, a'⟩ g).symm).1 i) h
    exact ⟨this.1, fun v => (this.2 (ι.e.symm.toRingHom.comp v.embedding)).symm⟩
  res {ι F K} le r h := by
    have := ht_tr (L ι.l) le K.fd (isHom_ofGaloisRep r) (isHom_ofGaloisRep (r.res le)) (iso_ofGaloisRep_restrict le r) h
    refine ⟨this.1, fun w => (this.2 _).trans (congrArg _ ?_)⟩
    have e : (w.comap (SymmetricPowerDeduction.incl le)).embedding = w.embedding.comp (SymmetricPowerDeduction.incl le) := by
      conv_lhs => rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk]
      exact InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal (K := F.K) _)
    rw [e]; rfl
  ten {ι K} r r' h h' := by
    have key := fun j : Qb →+* Ql ι.l => ((L ι.l).tens _ _ ((Gal K.K).comap (PadicHodge.res j)) _ _
      (fun γ => ofG (r.kroneckerTensorProduct r') (PadicHodge.res j γ)) fun _ m => ofG_ten_val_eq_kr r r' m).2.2 (h j) (h' j)
    refine ⟨fun j => (key j).1, fun v => ?_⟩
    obtain ⟨j, hj⟩ := S.exists_ext' K.K (ι.e.symm.toRingHom.comp v.embedding)
    exact (S.ht_spec (L _) (isHom_ofGaloisRep _) (fun j => (key j).1) hj).2.uniq ((key j).2 1 _ _
      (S.ht_spec (L _) (isHom_ofGaloisRep _) h hj).2 (S.ht_spec (L _) (isHom_ofGaloisRep _) h' hj).2)
  sen r r' v := S.sen (fun _ _ => PadicHodge.tate) PadicHodge.trans L hodgeTate_laws r r' v
theorem galFacts (X : Ctx) (H : PadicHodgeGaloisLaws) (h1 : ∀ (K : TotallyRealSubfield) v, W0.par (W0.one K) v = {((W0.loc K v).one, 0)}) :
    SymmetricPowerDeduction.GalFacts W0 :=
  have D := galoisWeilDeligneProperties_of_chebotarev X.W.cheb (rest galoisHodgeTateData₂)
  have A : WeilDeligneTheory.ArtinMapCompatible (rest galoisHodgeTateData₂) := X.art.1 galoisHodgeTateData₂
  { auxiliaryCompatibilityDatum := auxiliaryCompatibilityDatum X
    wd_iso := fun r r' c c' i => ⟨D.iso r r' c c' i, H.iso r r' i⟩
    wd_res := fun h r c => ⟨D.res h r c, H.res h r⟩
    weilDeligne_tensor := fun r r' c c' => ⟨D.ten r r' c c', H.ten r r'⟩
    wd_twist := weilDeligneRep_twist D A
    wd_irr := D.irr
    cheb := D.cheb
    sen := fun r r' v _ _ => H.sen r r' v
    weaklyCompatibleTensor := weaklyCompatible_tensor X.Q X.P.chev
    potaut := potential_automorphy_of_weaklyCompatible X
    descent := descent X.K X.P
    artinCharacter_rank := rank_artin_character A
    artin := artin_induction_parameters D A h1 }
theorem galFacts' (X : Ctx) (L : ∀ (l : ℕ) [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l) (A : SymmetricPowerDeduction.AutFacts W0) :
    SymmetricPowerDeduction.GalFacts W0 := galFacts X (padicHodgeGaloisLaws_of_laws L) A.par_one
end AutomorphicRepresentationsGL
