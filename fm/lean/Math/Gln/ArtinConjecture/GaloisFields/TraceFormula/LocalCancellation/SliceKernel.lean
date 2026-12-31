import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.GlobalKernel
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def SlicePer {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (P : Finset (places k).V) (v : (places k).V) {r : ℕ}
    (c : Cf (base T) r) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k))
    (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ) (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k))
    (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (ℓ : ValuationSlice k → ℤ → ArtinGalois.Pair.Dat k → ℂ) : Prop :=
  ∀ u : ValuationSlice k, (∀ w ∈ u.support, w ∈ P) → u v = 0 → ∀ G : (Fin c.1 → ℝ) → ℂ, Continuous G → HasCompactSupport G →
    (∀ j : ℤ, ∫ x, lift (Sg (u + Finsupp.single v j)) c.2.1 G x * d (u + Finsupp.single v j) x ∂ν (u + Finsupp.single v j) =
      ∫ x, lift (Sg₀ u) c.2.1 G x * ℓ u j x ∂ν₀ u) ∧
    (∀ j : ℤ, Integrable (fun x => lift (Sg₀ u) c.2.1 G x * ℓ u j x) (ν₀ u)) ∧
    Summable fun j : ℤ => ∫ x, ‖lift (Sg₀ u) c.2.1 G x * ℓ u j x‖ ∂ν₀ u

def GlobalSliceKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → ∀ c : Cf (base T) (r' + 1),
    ∀ (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    HasSummableSliceSpectralData g (r' + 1) (S.Φa * D.Φ) M P Sg ν d → HasSummableSliceSpectralData g (r' + 1) (S.Φa * D'.Φ) M P Sg' ν' d' →
    ∃ (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (κ₀ LD LD' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
      (ℓ ℓ' : ValuationSlice k → ℤ → ArtinGalois.Pair.Dat k → ℂ),
      SlicePer T P v c Sg ν d Sg₀ ν₀ ℓ ∧ SlicePer T P v c Sg' ν' d' Sg₀ ν₀ ℓ' ∧
      ∀ u, ∀ᵐ x ∂ν₀ u, HasSum (fun j => ℓ u j x) (κ₀ u x * LD u x) ∧ HasSum (fun j => ℓ' u j x) (κ₀ u x * LD' u x) ∧
        ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum (Sg₀ u) (r' + 1) St x ∧
          (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD u x) (LD' u x)) ∧
          (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD u x) (LD' u x))

def ConditionalGlobalSliceKernel : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm →
  ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' →
  MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc →
  ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ∀ r', r = r' + 1 → GlobalSliceKernel T gc g n O κ Tw S M r'

section pf
variable {k : Fld} [NumberField k] [IsCMField k]

def fibEquiv {P : Finset (places k).V} {v : (places k).V} (hv : v ∈ P) (u : ValuationSlice k) (hu : ∀ w ∈ u.support, w ∈ P)
    (hu0 : u v = 0) : ℤ ≃ {t : {t : ValuationSlice k // ∀ w ∈ t.support, w ∈ P} // t.1.erase v = u} where
  toFun j := ⟨⟨u + Finsupp.single v j, fun w hw => by
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact hu w h
      · rw [Finsupp.support_single_subset h |> Finset.mem_singleton.mp]; exact hv⟩, by
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero,
      Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hu0)]⟩
  invFun t := t.1.1 v
  left_inv j := by simp [hu0]
  right_inv t := by
    obtain ⟨⟨t, ht⟩, he⟩ := t
    apply Subtype.ext; apply Subtype.ext
    simp only
    ext w
    by_cases hw : w = v
    · subst hw; simp [hu0]
    · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hw), add_zero, ← he, Finsupp.erase_ne hw]

theorem sliceSum_of_per {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} {P : Finset (places k).V}
    {v : (places k).V} (hv : v ∈ P) {c : Cf (base T) r} {Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)} {ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)}
    {d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ} {Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)}
    {ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)} {ℓ : ValuationSlice k → ℤ → ArtinGalois.Pair.Dat k → ℂ} (hper : SlicePer T P v c Sg ν d Sg₀ ν₀ ℓ)
    {κ₀ LD : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ} (hsum : ∀ u, ∀ᵐ x ∂ν₀ u, HasSum (fun j => ℓ u j x) (κ₀ u x * LD u x)) :
    SliceSum T P v c Sg ν d Sg₀ ν₀ (fun u x => κ₀ u x * LD u x) := by
  intro u hu hu0 G hG hGc
  obtain ⟨hid, hint, hsm⟩ := hper u hu hu0 G hG hGc
  have h1 := hasSum_integral_of_summable_integral_norm hint hsm
  have h2 : ∫ x, ∑' j, lift (Sg₀ u) c.2.1 G x * ℓ u j x ∂ν₀ u =
      ∫ x, lift (Sg₀ u) c.2.1 G x * (κ₀ u x * LD u x) ∂ν₀ u :=
    integral_congr_ae ((hsum u).mono fun x hx => by dsimp only; rw [tsum_mul_left, hx.tsum_eq])
  rw [h2] at h1
  have h3 : HasSum (fun j : ℤ => ∫ x, lift (Sg (u + Finsupp.single v j)) c.2.1 G x * d (u + Finsupp.single v j) x
      ∂ν (u + Finsupp.single v j)) (∫ x, lift (Sg₀ u) c.2.1 G x * (κ₀ u x * LD u x) ∂ν₀ u) := by
    simp only [hid]; exact h1
  exact ((fibEquiv hv u hu hu0).hasSum_iff).mp h3
end pf

theorem globalKernel_of_globalSliceKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
    {Tw : Tower2 k} {S : Sys T Tw n gc g κ O} {M : ℝ} {r' : ℕ} (hK : GlobalSliceKernel T gc g n O κ Tw S M r') :
    SliceClassGlobalKernel T gc g n O κ Tw S M r' := by
  intro P v D D' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  obtain ⟨Sg₀, ν₀, κ₀, LD, LD', ℓ, ℓ', hp, hp', hx⟩ := hK P v D D' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  refine ⟨Sg₀, ν₀, κ₀, LD, LD', sliceSum_of_per hv hp (fun u => (hx u).mono fun x h => h.1),
    sliceSum_of_per hv hp' (fun u => (hx u).mono fun x h => h.2.1), fun u => (hx u).mono fun x h => h.2.2⟩

theorem assemble3 (hK : ConditionalGlobalSliceKernel) : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalVariation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalVariation
  unfold ConditionalGlobalSliceKernel at hK
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalFactorComparison
  refine pre7_big _ _ ?_ (hK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
  intro k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r hRn hr hk
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact boundedLocalFactorComparison_of_crossIdentity (crossIdentity_of_globalKernel h11 h12 (by omega) (globalKernel_of_globalSliceKernel (hk r' rfl)))

end ArtinGaloisProofs.SliceClassKernel
