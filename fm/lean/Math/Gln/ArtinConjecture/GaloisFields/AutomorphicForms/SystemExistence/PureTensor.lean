import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem x_local (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (p : (places k).P) (x : (W0 T Tw n gc).K) :
    (W0 T Tw n gc).x i p (Pi.mulSingle (pl p) (x (pl p))) = (W0 T Tw n gc).x i p x := by
  simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime]

theorem fOf_mono (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (μ : (places k).P →₀ ℕ) (x : (W0 T Tw n gc).K) :
    ∏ᶠ v, fOf T Tw n gc i μ v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ := by
  have hsub : (Function.mulSupport fun v => fOf T Tw n gc i μ v (x v)) ⊆ (μ.support.image pl : Finset _) := by
    intro v hv
    by_contra hn
    apply hv
    simp only [fOf]
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_filter] at hp
    exact absurd (Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩) hn
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  unfold mono Finsupp.prod
  refine (Finset.prod_congr rfl (fun v _ => ?_)).trans (Finset.prod_fiberwise_of_maps_to (g := pl)
    (t := μ.support.image pl) (fun p hp => Finset.mem_image_of_mem pl hp) (fun p => (W0 T Tw n gc).x i p x ^ μ p))
  simp only [fOf]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  obtain ⟨-, rfl⟩ := hp
  congr 1
  have e : Pi.mulSingle (M := fun v : (places k).V => grp n ((places k).split v)) (pl p) (x (pl p)) (pl p) = x (pl p) :=
    Pi.mulSingle_eq_same _ _
  simp only [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime]
  erw [e]

theorem fOf_cof (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (μ : (places k).P →₀ ℕ) : ∀ᶠ v in cofinite, fOf T Tw n gc i μ v = 1 := by
  refine Filter.eventually_cofinite.mpr ((μ.support.image pl).finite_toSet.subset ?_)
  intro v hv
  by_contra hn
  apply hv
  funext y
  simp only [fOf]
  apply Finset.prod_eq_one
  intro p hp
  rw [Finset.mem_filter] at hp
  exact absurd (Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩) hn

theorem lenAt_eq_one {μ : (places k).P →₀ ℕ} {v : (places k).V} (hv : v ∉ μ.support.image pl) : lenAt μ v = 1 := by
  unfold lenAt
  apply Finset.prod_eq_one
  intro p hp
  rw [Finset.mem_filter] at hp
  exact absurd (Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩) hv

theorem pureTensorData_of_localFamily {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {O₁ O₂ : ℕ}
    {Lf : LocFam Tw n g} (hok : IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L8.IsUniformPureDatum T Tw n gc g i (fOf T Tw n gc i μ) (Lf.Φf i μ) (Lf.Φs i μ) (Lf.Φi i μ) := by
  obtain ⟨C, R, t, -, -, -, -, -, -, hm⟩ := hok.2.main
  refine ⟨fun s hs => by simp [LocFam.Φf, LocFam.loc, hs], ?_, ?_, ?_⟩
  · have hfin : ((R ∪ (W0 T Tw n gc).S ∪ μ.support.image pl : Finset _) : Set (places k).V).Finite :=
      Finset.finite_toSet _
    refine Filter.eventually_cofinite.mpr (hfin.subset ?_)
    intro v hv
    by_contra hn'
    have hR : v ∉ R := fun h => hn' (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hSv : v ∉ (W0 T Tw n gc).S := fun h =>
      hn' (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hI : v ∉ μ.support.image pl := fun h => hn' (Finset.mem_coe.2 (Finset.mem_union_right _ h))
    apply hv
    intro s hs hK
    have hnot : ¬ IsSplitPlaceOfS T Tw n gc v := fun h' => hSv h'.1
    have := (hm i μ hμ v hnot).2.1 hR (lenAt_eq_one hI) s hs hK
    simpa [LocFam.loc] using this
  · intro v h
    by_cases hv : v ∈ (W0 T Tw n gc).S
    · exact hok.1.cl i μ v h hv
    · exact hok.2.clS i μ hμ v h hv
  · intro v h
    exact hok.2.clI i μ hμ v h

theorem gPureP : GPureP := by
  intro k _ _ k' L K _ _ hS T gc hB g n O₁ O₂ Tw Lf hn hN hok i μ hμ
  exact ⟨fOf T Tw n gc i μ, fOf_mono T Tw n gc i μ, fOf_cof T Tw n gc i μ, pureTensorData_of_localFamily hok i μ hμ⟩

theorem fOf_one {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (μ : (places k).P →₀ ℕ) (v : (places k).V) (hv : ∀ p ∈ μ.support, ArtinGalois.AW.Places.pl p ≠ v) :
    fOf T Tw n gc i μ v = 1 := by
  funext y
  unfold fOf
  rw [Finset.filter_false_of_mem (fun p hp => hv p hp), Finset.prod_empty]
  rfl

end ArtinGaloisProofs.TestSystemExistence
