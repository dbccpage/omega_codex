import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def HasSummableSliceSpectralData {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (P : Finset (places k).V) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k))
    (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ) : Prop :=
  (∀ t, (g.Z r).Unr (Sg t) ∧ (g.Z r).InPoincareClosure (Sg t) ((g.Z r).P (slice g N r Φ M t)) ∧
    (g.Z r).IsWhittakerSpectralMeasure (Sg t) ((g.Z r).P (slice g N r Φ M t)) (ν t) (d t)) ∧
  ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P}, ν t.1 Set.univ < ⊤

def SliceSum {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (P : Finset (places k).V) (v : (places k).V) {r : ℕ} (c : Cf (base T) r)
    (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
    (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (J : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ) : Prop :=
  ∀ u : ValuationSlice k, (∀ w ∈ u.support, w ∈ P) → u v = 0 → ∀ G : (Fin c.1 → ℝ) → ℂ, Continuous G → HasCompactSupport G →
    HasSum (fun t : {t : {t : ValuationSlice k // ∀ w ∈ t.support, w ∈ P} // t.1.erase v = u} =>
        ∫ x, lift (Sg t.1.1) c.2.1 G x * d t.1.1 x ∂ν t.1.1)
      (∫ x, lift (Sg₀ u) c.2.1 G x * J u x ∂ν₀ u)

def SliceClassCrossIdentity {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' →
    HasLocalMean T g n r M v D → HasLocalMean T g n r M v D' → ∀ c : Cf (base T) r,
    ∀ (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    HasSummableSliceSpectralData g r (S.Φa * D.Φ) M P Sg ν d → HasSummableSliceSpectralData g r (S.Φa * D'.Φ) M P Sg' ν' d' →
    ∃ (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (JD JD' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      SliceSum T P v c Sg ν d Sg₀ ν₀ JD ∧ SliceSum T P v c Sg' ν' d' Sg₀ ν₀ JD' ∧
      ∀ u : ValuationSlice k, ∀ᵐ x ∂ν₀ u, ∀ G : (Fin c.1 → ℝ) → ℂ,
        lift (Sg₀ u) c.2.1 (fun t => G t * MvC T g n r M v D' c t) x * JD u x =
          lift (Sg₀ u) c.2.1 (fun t => G t * MvC T g n r M v D c t) x * JD' u x

end ArtinGaloisProofs.SliceClassKernel

namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {g : GlobalChoices k} {N : ℕ} {r : ℕ}

theorem sum_classes {P : Finset (places k).V} {v : (places k).V}
    {c : Cf (base T) r} {Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)} {ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)}
    {J : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ} {Λ : ConfigurationMeasure k} {Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)} {ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)}
    {d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ} (hS : SliceSum T P v c Sg ν d Sg₀ ν₀ J)
    (hsum : ∀ (m : ℕ) (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
      (∃ B, ∀ t, ‖F t‖ ≤ B) →
      HasSum (fun t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P} => ∫ x, lift (Sg t.1) π F x * d t.1 x ∂ν t.1)
        (∫ t, F t * Λ.d π t ∂Λ.ν π))
    (G : (Fin c.1 → ℝ) → ℂ) (hG : Continuous G) (hGc : HasCompactSupport G) :
    HasSum (fun u : {u : ValuationSlice k // (∀ w ∈ u.support, w ∈ P) ∧ u v = 0} => ∫ x, lift (Sg₀ u.1) c.2.1 G x * J u.1 x ∂ν₀ u.1)
      (∫ t, G t * Λ.d c.2.1 t ∂Λ.ν c.2.1) := by
  obtain ⟨B, hB⟩ := hG.bounded_above_of_compact_support hGc
  have h1 := hsum c.1 c.2.1 c.2.2 G hG.measurable ⟨B, hB⟩
  let f : {t : ValuationSlice k // ∀ w ∈ t.support, w ∈ P} → {u : ValuationSlice k // (∀ w ∈ u.support, w ∈ P) ∧ u v = 0} :=
    fun t => ⟨t.1.erase v, fun w hw => t.2 w (Finsupp.support_erase.subset hw |> Finset.mem_of_mem_erase),
      Finsupp.erase_same⟩
  have h2 := (Equiv.sigmaFiberEquiv f).hasSum_iff.mpr h1
  refine h2.sigma fun u => ?_
  have h3 := hS u.1 u.2.1 u.2.2 G hG hGc
  let e : {t : {t : ValuationSlice k // ∀ w ∈ t.support, w ∈ P} // f t = u} ≃
      {t : {t : ValuationSlice k // ∀ w ∈ t.support, w ∈ P} // t.1.erase v = u.1} :=
    Equiv.subtypeEquivRight fun t => by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
  exact e.hasSum_iff.mpr h3

theorem boundedLocalFactorComparison_of_crossIdentity {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k} {S : Sys T Tw n gc g κ O} {M : ℝ}
    (hK : SliceClassCrossIdentity T gc g n O κ Tw S M r) :
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.BoundedLocalFactorComparisonAt (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r)
      (MvC T g n r M) := by
  intro P v D D' hv hD hD' hA hb hb' hM hM' hcc Λ Λ' hΛ hΛ' c F hF hFc
  obtain ⟨hc, hc'⟩ := hcc c
  obtain ⟨Sg, ν, d, hsl, hsm, hsum⟩ := hΛ
  obtain ⟨Sg', ν', d', hsl', hsm', hsum'⟩ := hΛ'
  obtain ⟨Sg₀, ν₀, JD, JD', hs, hs', hx⟩ := hK P v D D' hv hD hD' hA hb hb' hM hM' c Sg Sg' ν ν' d d' ⟨hsl, hsm⟩ ⟨hsl', hsm'⟩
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

theorem pre7_mono (B₁ B₂ : B7)
    (h : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
      (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
      (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ),
      B₁ k k' L K hS T gc g R n O κ Tw S M r → B₂ k k' L K hS T gc g R n O κ Tw S M r) (H : ForLargeUniformSystems B₁) : ForLargeUniformSystems B₂ := by
  intro k _ _ k' L K _ _ hS T gc hb g R
  obtain ⟨n₀, h₁⟩ := H k k' L K hS T gc hb g R
  refine ⟨n₀, fun n hn O => ?_⟩
  obtain ⟨M₁, h₁⟩ := h₁ n hn O
  refine ⟨M₁, fun M₀ hM => ?_⟩
  obtain ⟨κ₀, h₁⟩ := h₁ M₀ hM
  exact ⟨κ₀, fun κ hκ Tw hTw S M hU hM1 hM2 r hr => h k k' L K hS T gc g R n O κ Tw S M r (h₁ κ hκ Tw hTw S M hU hM1 hM2 r hr)⟩

end ArtinGaloisProofs.SliceClassKernel
