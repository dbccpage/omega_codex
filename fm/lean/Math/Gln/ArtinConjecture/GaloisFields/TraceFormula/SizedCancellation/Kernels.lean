import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.SliceKernel
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SizedKernels
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SizedSliceKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGaloisProofs.SliceClassKernel

def SizedSliceCrossIdentity {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D → ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D' → v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' →
    HasLocalMean T g n r M v D → HasLocalMean T g n r M v D' → ∀ c : Cf (base T) r,
    ∀ (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    HasSummableSliceSpectralData g r (S.Φa * D.Φ) M P Sg ν d → HasSummableSliceSpectralData g r (S.Φa * D'.Φ) M P Sg' ν' d' →
    ∃ (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (JD JD' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      SliceSum T P v c Sg ν d Sg₀ ν₀ JD ∧ SliceSum T P v c Sg' ν' d' Sg₀ ν₀ JD' ∧
      ∀ u : ValuationSlice k, ∀ᵐ x ∂ν₀ u, ∀ G : (Fin c.1 → ℝ) → ℂ,
        lift (Sg₀ u) c.2.1 (fun t => G t * MvC T g n r M v D' c t) x * JD u x =
          lift (Sg₀ u) c.2.1 (fun t => G t * MvC T g n r M v D c t) x * JD' u x

def SizedGlobalKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D → ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D' → v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → ∀ c : Cf (base T) (r' + 1),
    ∀ (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    HasSummableSliceSpectralData g (r' + 1) (S.Φa * D.Φ) M P Sg ν d → HasSummableSliceSpectralData g (r' + 1) (S.Φa * D'.Φ) M P Sg' ν' d' →
    ∃ (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (κ₀ LD LD' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      SliceSum T P v c Sg ν d Sg₀ ν₀ (fun u x => κ₀ u x * LD u x) ∧
      SliceSum T P v c Sg' ν' d' Sg₀ ν₀ (fun u x => κ₀ u x * LD' u x) ∧
      ∀ u, ∀ᵐ x ∂ν₀ u, ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum (Sg₀ u) (r' + 1) St x ∧
        (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD u x) (LD' u x)) ∧
        (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD u x) (LD' u x))

def SizedGlobalSliceKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D → ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D' → v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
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

section lw
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {g : GlobalChoices k} {r : ℕ}

theorem sizedEpsilonComparisonAtPlace_of_crossIdentity {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k} {S : Sys T Tw n gc g κ O} {M : ℝ}
    (hK : SizedSliceCrossIdentity T gc g n O κ Tw S M r) :
    ArtinGalois.AutomorphicHeckeAnalysis.L13.SizedLocalComparisonAtPlace T gc g n O κ Tw S M r (MvC T g n r M) := by
  intro P v D D' hz hz' hv hD hD' hA hb hb' hM hM' hcc Λ Λ' hΛ hΛ' c F hF hFc
  obtain ⟨hc, hc'⟩ := hcc c
  obtain ⟨Sg, ν, d, hsl, hsm, hsum⟩ := hΛ
  obtain ⟨Sg', ν', d', hsl', hsm', hsum'⟩ := hΛ'
  obtain ⟨Sg₀, ν₀, JD, JD', hs, hs', hx⟩ := hK P v D D' hz hz' hv hD hD' hA hb hb' hM hM' c Sg Sg' ν ν' d d' ⟨hsl, hsm⟩ ⟨hsl', hsm'⟩
  have e1 := sum_classes hs hsum (fun t => F t * MvC T g n r M v D' c t) (hF.mul hc')
    (hFc.mul_right (f' := MvC T g n r M v D' c))
  have e2 := sum_classes hs' hsum' (fun t => F t * MvC T g n r M v D c t) (hF.mul hc)
    (hFc.mul_right (f' := MvC T g n r M v D c))
  have hφ : (fun u : {u : ValuationSlice k // (∀ w ∈ u.support, w ∈ P) ∧ u v = 0} =>
      ∫ x, lift (Sg₀ u.1) c.2.1 (fun t => F t * MvC T g n r M v D' c t) x * JD u.1 x ∂ν₀ u.1) =
      fun u => ∫ x, lift (Sg₀ u.1) c.2.1 (fun t => F t * MvC T g n r M v D c t) x * JD' u.1 x ∂ν₀ u.1 :=
    funext fun u => integral_congr_ae ((hx u.1).mono fun x hx' => hx' F)
  rw [hφ] at e1
  exact e1.unique e2
end lw

theorem kerG_of_sizedGlobalSliceKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
    {Tw : Tower2 k} {S : Sys T Tw n gc g κ O} {M : ℝ} {r' : ℕ} (hK : SizedGlobalSliceKernel T gc g n O κ Tw S M r') :
    SizedGlobalKernel T gc g n O κ Tw S M r' := by
  intro P v D D' hz hz' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  obtain ⟨Sg₀, ν₀, κ₀, LD, LD', ℓ, ℓ', hp, hp', hx⟩ := hK P v D D' hz hz' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  refine ⟨Sg₀, ν₀, κ₀, LD, LD', sliceSum_of_per hv hp (fun u => (hx u).mono fun x h => h.1),
    sliceSum_of_per hv hp' (fun u => (hx u).mono fun x h => h.2.1), fun u => (hx u).mono fun x h => h.2.2⟩

theorem sizedSliceCrossIdentity_of_sizedGlobalKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
    {Tw : Tower2 k} {S : Sys T Tw n gc g κ O} {M : ℝ} {r' : ℕ} (hB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hW : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary)
    (hr : 2 * (r' + 1) < 2 * n + 1) (hK : SizedGlobalKernel T gc g n O κ Tw S M r') : SizedSliceCrossIdentity T gc g n O κ Tw S M (r' + 1) := by
  intro P v D D' hz hz' hv hD hD' hA hb hb' hM hM' c Sg Sg' ν ν' d d' hok hok'
  obtain ⟨Sg₀, ν₀, κ₀, LD, LD', hs, hs', hloc⟩ := hK P v D D' hz hz' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  refine ⟨Sg₀, ν₀, fun u x => κ₀ u x * LD u x, fun u x => κ₀ u x * LD' u x, hs, hs', fun u => ?_⟩
  filter_upwards [hloc u] with x hx
  obtain ⟨St, hX, hSp, hIn⟩ := hx
  intro G
  apply lift_cross
  intro t ht
  have hpt : IsPt c t St := isPt_of hX ht
  suffices key : MvC T g n (r' + 1) M v D' c t * LD u x = MvC T g n (r' + 1) M v D c t * LD' u x by
    linear_combination κ₀ u x * key
  have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
  by_cases h : (places k).split v
  · obtain ⟨a, ε, rr, σ₁, σ₂, σb, ω₁, ω₂, V, Nn, cf, W₁, W₂, Li, Li', ω, ω', E, E', hL, hP1, hP2, hTr, hg1, hg2, hx1,
      hx2, hc1, hc2, hV, hVc, hVm, hH, hH', hT, hU, hlev, hu, hT', hU', hlev', hu', hWs, hLD, hLD'⟩ := hSp h
    have e1 : MvC T g n (r' + 1) M v D c t = Classical.choose ((hM c t).1 h) := by
      unfold MvC; rw [dif_pos h, dif_pos ((hM c t).1 h)]
    have e2 : MvC T g n (r' + 1) M v D' c t = Classical.choose ((hM' c t).1 h) := by
      unfold MvC; rw [dif_pos h, dif_pos ((hM' c t).1 h)]
    have sp1 := Classical.choose_spec ((hM c t).1 h) St hpt a ε rr hL σ₁ σb σ₂ hP1 hP2 hTr ω E hT hU
    have sp2 := Classical.choose_spec ((hM' c t).1 h) St hpt a ε rr hL σ₁ σb σ₂ hP1 hP2 hTr ω' E' hT' hU'
    obtain ⟨-, hNK, hNKy, -⟩ := g.hs v h
    obtain ⟨cc, M₀, hA55⟩ := (hW _ _ g.G (2 * n) r' hodd hr).2 (g.Qs v h) a ε rr hL hNK hNKy
    obtain ⟨pa, pb, hγ⟩ := hB.l5s _ _ g.G (g.Qs v h) r' σ₁ σ₂ hg1 hg2
    have hci : ∀ i, Li i * Classical.choose ((hM' c t).1 h) = Li' i * Classical.choose ((hM c t).1 h) := by
      intro i
      obtain ⟨hW1, hW2, hsp1, hsp2, hJ, hJ'⟩ := hWs i
      have h1 := hA55 ω (D.Φs v h) E hT hU hu σ₁ σ₂ ω₁ ω₂ hg1 hg2 hx1 hx2 hc1 hc2 V hV hVc hVm hH pa pb hγ hlev
        (W₁ i) hW1 (W₂ i) hW2 hsp1 hsp2
      have h2 := hA55 ω' (D'.Φs v h) E' hT' hU' hu' σ₁ σ₂ ω₁ ω₂ hg1 hg2 hx1 hx2 hc1 hc2 V hV hVc hVm hH' pa pb hγ hlev'
        (W₁ i) hW1 (W₂ i) hW2 hsp1 hsp2
      have hc := cross_split (g.Qs v h) hγ.1 h1 h2 hJ.summable hJ'.summable sp1 sp2
      rw [hJ.tsum_eq, hJ'.tsum_eq] at hc
      exact hc
    rw [e1, e2, hLD, hLD', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination cf i * hci i
  · obtain ⟨a, ε, rr, lam, σ', ωP, V, Nn, cf, W', Li, Li', ω, ω', E, E', hL, hlam, hlam0, hP, hg, hx, hc, hV, hVc,
      hVm, hH, hH', hT, hU, hlev, hu, hT', hU', hlev', hu', hWs, hLD, hLD'⟩ := hIn h
    have e1 : MvC T g n (r' + 1) M v D c t = Classical.choose ((hM c t).2 h) := by
      unfold MvC; rw [dif_neg h, dif_pos ((hM c t).2 h)]
    have e2 : MvC T g n (r' + 1) M v D' c t = Classical.choose ((hM' c t).2 h) := by
      unfold MvC; rw [dif_neg h, dif_pos ((hM' c t).2 h)]
    have sp1 := Classical.choose_spec ((hM c t).2 h) St hpt a ε rr hL σ' hP ω E hT hU
    have sp2 := Classical.choose_spec ((hM' c t).2 h) St hpt a ε rr hL σ' hP ω' E' hT' hU'
    obtain ⟨-, hNK, hNKy, -⟩ := g.hi v h
    obtain ⟨cc, j, M₀, hA55⟩ := (hW _ _ g.G (2 * n) r' hodd hr).1 (g.Qi v h) a ε rr lam hL hlam hNK hNKy
    obtain ⟨pa, pb, hγ⟩ := hB.l5 _ _ g.G (g.Qi v h) r' σ' hg
    have hci : ∀ i, Li i * Classical.choose ((hM' c t).2 h) = Li' i * Classical.choose ((hM c t).2 h) := by
      intro i
      obtain ⟨hWm, hsp, hJ, hJ'⟩ := hWs i
      have h1 := hA55 ω (D.Φi v h) E hT hU hu σ' ωP hg hx hc pa pb hγ V hV hVc hVm hH hlev (W' i) hWm hsp
      have h2 := hA55 ω' (D'.Φi v h) E' hT' hU' hu' σ' ωP hg hx hc pa pb hγ V hV hVc hVm hH' hlev' (W' i) hWm hsp
      have hc' := cross_inert (g.Qi v h) hlam0 hγ.1 h1 h2 hJ.summable hJ'.summable sp1 sp2
      rw [hJ.tsum_eq, hJ'.tsum_eq] at hc'
      exact hc'
    rw [e1, e2, hLD, hLD', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination cf i * hci i

end ArtinGaloisProofs.SizedSliceKernel
