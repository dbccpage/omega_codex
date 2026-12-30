import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.TwistComparison
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinGaloisFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open DworkFamily.St (Fld AbsGaloisRat)

theorem isTotallyReal_or_isTotallyComplex (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : IsTotallyReal K ∨ IsTotallyComplex K := by
  by_cases h : ∃ w : InfinitePlace K, w.IsReal
  · left
    obtain ⟨w, hw⟩ := h
    refine ⟨fun w' => ?_⟩
    obtain ⟨σ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := ℚ) (w := w) (w' := w') (Subsingleton.elim _ _)
    exact InfinitePlace.isReal_smul_iff.2 hw
  · right
    push_neg at h
    exact ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 (h w)⟩

theorem isGalois_rat_of_galois (F : Fld) (h : ArtinGalois.Top.GalQ F) : IsGalois ℚ F := by
  refine (InfiniteGalois.normal_iff_isGalois F).1 ⟨fun n hn g => ?_⟩
  have hg : g ∈ DworkFamily.St.Gal ⊥ := by
    rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes q
  exact h.2 g hg n hn

theorem admissible_of_tr (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : SolubleTowers.Admissible K := by
  refine ⟨⊤, K, inferInstance, inferInstance, Algebra.id K, ?_, ?_, ?_⟩
  · exact ⟨fun w => (InfinitePlace.isReal_comap_iff (f := (Subfield.topEquiv : (⊤ : Subfield K) ≃+* K).symm)).1
      (IsTotallyReal.isReal _)⟩
  · have hb : Function.Bijective (algebraMap (⊤ : Subfield K) K) :=
      ⟨(algebraMap (⊤ : Subfield K) K).injective, fun x => ⟨⟨x, Subfield.mem_top x⟩, rfl⟩⟩
    exact IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId (⊤ : Subfield K) (⊤ : Subfield K)) ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩ |>.trans
      (AlgEquiv.ofBijective (Algebra.ofId (⊤ : Subfield K) K) hb))
  · haveI : Subsingleton (K ≃ₐ[(⊤ : Subfield K)] K) := ⟨fun σ τ => AlgEquiv.ext fun x => by
      have h1 := σ.commutes (⟨x, Subfield.mem_top x⟩ : (⊤ : Subfield K))
      have h2 := τ.commutes (⟨x, Subfield.mem_top x⟩ : (⊤ : Subfield K))
      exact h1.trans h2.symm⟩
    exact inferInstance

theorem hasTowerBaseChanges_gal (hB : Base) (F : Fld) [NumberField F] (hF : ArtinGalois.Top.GalQ F) :
    ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ := by
  haveI := isGalois_rat_of_galois F hF
  have h : IsTotallyComplex F ∨ SolubleTowers.Admissible F := by
    rcases isTotallyReal_or_isTotallyComplex F with h | h
    · exact Or.inr (admissible_of_tr F)
    · exact Or.inl h
  exact (hB.solC F F h).2

theorem push_ae {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {p : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → p w := by
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset ?_
  intro v hv
  simp only [Set.mem_setOf_eq] at hv
  push Not at hv
  obtain ⟨w, hw, hp⟩ := hv
  exact ⟨w, hp, hw⟩

theorem ae_ind {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {b b' : Dat K} (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  filter_upwards [push_ae (F := F) h] with v hv m hm
  unfold ind
  refine finsum_mem_congr rfl fun w hw => ?_
  split_ifs with hd
  · rw [hv w hw _ (Nat.div_pos (Nat.le_of_dvd hm hd) (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w))]
  · rfl

theorem weakInd_of_near (hD : WeakTransferIffDataEq) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {g g' : RamanujanSelberg.Form K} {S : RamanujanSelberg.RealIsobaricSum F} (hg : Sph g.φ) (hn : EqAtAlmostAllPlaces (cuspFormDatum g') (cuspFormDatum g)) (h : WeakInd g' S) :
    WeakInd g S := by
  have hS : IsSum S := (hD F K).2.2.1 g' S h
  have h1 := ((hD F K).1 g' S h.1 hS).1 h
  refine ((hD F K).1 g S hg hS).2 ?_
  filter_upwards [h1, ae_ind (F := F) hn] with v a b m hm
  rw [a m hm, b m hm]

theorem good_of_spherical_of_galois (hB : Base) (hWG : GaloisInducibilityHypothesis) (F : Fld) [NumberField F] (hF : ArtinGalois.Top.GalQ F) :
    ∀ π : RamanujanSelberg.Form F, Sph π.φ → Gd π := fun π hπ =>
  ⟨hasTowerBaseChanges_gal hB F hF π hπ, fun g hg => hWG.1 F hF g hg.1⟩

theorem good_of_character (hB : Base) (hWG : GaloisInducibilityHypothesis) (E : Fld) [NumberField E] (hE : Layer E) (χ : RamanujanSelberg.Form E)
    (hχ : Sph χ.φ) (hn : χ.n = 1) : Gd χ := by
  refine ⟨hB.towOne E χ hχ hn, fun g hg => ?_⟩
  obtain ⟨hgS, ξ, hξn, hξ, hgd⟩ := hg
  obtain ⟨g', hg's, hg'n, hg'd⟩ := (hB.tw E).1 χ ξ hχ hξ hξn
  obtain ⟨S, hS⟩ := hWG.2 E hE g' hg's (hg'n.trans hn)
  refine ⟨S, weakInd_of_near hB.dict hgS ?_ hS⟩
  filter_upwards [hg'd, hgd] with v h1 h2 m hm
  rw [h1 m hm, h2 m hm]

theorem hyp41 (hB : Base) (hWG : GaloisInducibilityHypothesis) (hBCG : InducibleGaloisBaseChange) (h52 : WeakInductionExists) (F : Fld) [NumberField F]
    (hF : ArtinGalois.Top.GalQ F) : CharacterInductionHypothesis F := by
  intro E _ h hE χ hχ hn
  have hI : Inducible F := hWG.1 F hF
  have hBC : HasWeakBaseChangeFromRat F := hBCG F hF hI
  exact h52 F E F h le_rfl hI hF hI hBC hBC (good_of_spherical_of_galois hB hWG F hF) χ hχ (good_of_character hB hWG E hE χ hχ hn)

theorem sa_gal (hB : Base) (hWG : GaloisInducibilityHypothesis) (hBCG : InducibleGaloisBaseChange) (h52 : WeakInductionExists) (h41 : StrongArtinOfHypothesis) (F : Fld) [NumberField F]
    (hF : ArtinGalois.Top.GalQ F) : ∀ d, StrongArtinUpToDimension F d :=
  h41 F (hyp41 hB hWG hBCG h52 F hF)

end ArtinGaloisProofs.StrongArtinGaloisFamilies
