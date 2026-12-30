import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.RationalAgreement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section defs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def IsSplitLocalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (m : ℂ) : Prop :=
  ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) → IsUniformSplitFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ)))

def IsInertLocalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : ¬ (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (m : ℂ) : Prop :=
  ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
      ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) → IsUniformInertFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
        hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ)))

def LocValB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ∃ φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ c, Continuous (φ c)) ∧
    ∀ c t m, (∀ h, IsSplitLocalMean T g n r M v (DsT S i μ) h c t m ↔ m = φ c t) ∧
      ∀ h, IsInertLocalMean T g n r M v (DsT S i μ) h c t m ↔ m = φ c t

def LocalMeanFactorisation (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∃ (Ap : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (e : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Ap v c t ≠ 0) ∧ (∀ v c, Continuous (Ap v c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → (∀ v c t, MvC T g n r M v (DsT S i μ) c t = Ap v c t * e i μ v c t) ∧
      ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P : Finset (places k).V, ∀ t ∈ Kc,
          ‖∏ v ∈ P, e i μ v c t‖ ≤ B) ∧
        ∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc →
          TendstoUniformlyOn (fun (P : Finset (places k).V) t => ∏ v ∈ P, e i μ v c t) (E7 T Tw n gc R M i μ c)
            Filter.atTop Kc
end defs

def LocVal7 : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocValB T gc g n O κ Tw S M r
def LocalMeanFactorisationForSystems : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalMeanFactorisation T gc g R n O κ Tw S M r
def UnderNormHypotheses (P : Prop) : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.L8.PerPlaceLocalIdentity → ArtinGalois.AsaiFamilyMasses.L6 →
  ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound → ArtinGalois.AutomorphicHeckeAnalysis.L8.TrEx → ArtinGalois.AdelicMeasuresSpectralDensities.TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic →
  ArtinGalois.PW.MemShape → ArtinGalois.DeligneLocalConstants.Loc → P
def XLocVal : Prop := UnderNormHypotheses LocVal7
def ConditionalLocalMeanFactorisation : Prop := UnderNormHypotheses LocalMeanFactorisationForSystems

section proofs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem localMean_eq_of_iff (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (hφ : ∀ c t m, (∀ h, IsSplitLocalMean T g n r M v D h c t m ↔ m = φ c t) ∧ ∀ h, IsInertLocalMean T g n r M v D h c t m ↔ m = φ c t)
    (c : Cf (base T) r) (t : Fin c.1 → ℝ) : MvC T g n r M v D c t = φ c t := by
  unfold MvC
  by_cases h : (places k).split v
  · rw [dif_pos h]
    split_ifs with hm
    · exact ((hφ c t _).1 h).mp (Classical.choose_spec hm)
    · exact absurd ⟨φ c t, ((hφ c t (φ c t)).1 h).mpr rfl⟩ hm
  · rw [dif_neg h]
    split_ifs with hm
    · exact ((hφ c t _).2 h).mp (Classical.choose_spec hm)
    · exact absurd ⟨φ c t, ((hφ c t (φ c t)).2 h).mpr rfl⟩ hm

theorem hasLocalMean_of_iff (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (hφ : ∀ c t m, (∀ h, IsSplitLocalMean T g n r M v D h c t m ↔ m = φ c t) ∧ ∀ h, IsInertLocalMean T g n r M v D h c t m ↔ m = φ c t) :
    HasLocalMean T g n r M v D := fun c t =>
  ⟨fun h => ⟨φ c t, ((hφ c t (φ c t)).1 h).mpr rfl⟩, fun h => ⟨φ c t, ((hφ c t (φ c t)).2 h).mpr rfl⟩⟩

theorem normA_of (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ)
    (h1 : LocValB T gc g n O κ Tw S M r) (h2 : LocalMeanFactorisation T gc g R n O κ Tw S M r) :
    LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) (DsT S) := by
  have hMc : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, HasLocalMean T g n r M v (DsT S i μ) ∧
      ∀ c, Continuous (MvC T g n r M v (DsT S i μ) c) := by
    intro i μ hμ v
    obtain ⟨φ, hφc, hφ⟩ := h1 i μ hμ v
    refine ⟨hasLocalMean_of_iff T g n r M v _ φ hφ, fun c => ?_⟩
    have : MvC T g n r M v (DsT S i μ) c = φ c := funext (localMean_eq_of_iff T g n r M v _ φ hφ c)
    rw [this]; exact hφc c
  refine ⟨hMc, ?_⟩
  obtain ⟨Ap, e, hAp0, hApc, hF⟩ := h2
  refine ⟨fun P c t => ∏ v ∈ P, Ap v c t, fun P c t => Finset.prod_ne_zero_iff.mpr fun v _ => hAp0 v c t,
    fun P c => continuous_finsetProd _ fun v _ => hApc v c, ?_⟩
  intro i μ hμ c
  obtain ⟨hfac, hc⟩ := hF i μ hμ
  obtain ⟨hB, hU⟩ := hc c
  have key : ∀ (P : Finset (places k).V) t, (∏ v ∈ P, MvC T g n r M v (DsT S i μ) c t) / (∏ v ∈ P, Ap v c t) =
      ∏ v ∈ P, e i μ v c t := by
    intro P t
    simp_rw [hfac _ c t]
    rw [Finset.prod_mul_distrib, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun v _ => hAp0 v c t)]
  have hGc : ∀ P : Finset (places k).V, Continuous fun t => ∏ v ∈ P, e i μ v c t := by
    intro P
    have : (fun t => ∏ v ∈ P, e i μ v c t) =
        fun t => (∏ v ∈ P, MvC T g n r M v (DsT S i μ) c t) / (∏ v ∈ P, Ap v c t) := funext fun t => (key P t).symm
    rw [this]
    exact (continuous_finsetProd _ fun v _ => (hMc i μ hμ v).2 c).div (continuous_finsetProd _ fun v _ => hApc v c)
      fun t => Finset.prod_ne_zero_iff.mpr fun v _ => hAp0 v c t
  refine ⟨fun Kc hK => ?_, fun Λ F hF hFc => ?_⟩
  · obtain ⟨B, hB⟩ := hB Kc hK
    exact ⟨B, fun P t ht => by rw [key]; exact hB P t ht⟩
  · simp_rw [key]
    have := (Λ.fin _ c.2.1).1
    exact ArtinGaloisProofs.a12_l7n_norm7.tend_int (Λ.ν c.2.1) (Λ.d c.2.1) ((Λ.fin _ c.2.1).2.1) ((Λ.fin _ c.2.1).2.2) F hF hFc
      (fun P t => ∏ v ∈ P, e i μ v c t) (E7 T Tw n gc R M i μ c) hGc (hU _ hFc)
end proofs

theorem pre7_and (B1 B2 : B7) (h1 : ForLargeUniformSystems B1) (h2 : ForLargeUniformSystems B2) :
    ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r =>
      B1 k k' L K hS T gc g R n O κ Tw S M r ∧ B2 k k' L K hS T gc g R n O κ Tw S M r := by
  intro k _ _ k' L K _ _ hS T gc hk g R
  obtain ⟨n1, H1⟩ := h1 k k' L K hS T gc hk g R
  obtain ⟨n2, H2⟩ := h2 k k' L K hS T gc hk g R
  refine ⟨max n1 n2, fun n hn O => ?_⟩
  obtain ⟨M1, H1⟩ := H1 n (le_of_max_le_left hn) O
  obtain ⟨M2, H2⟩ := H2 n (le_of_max_le_right hn) O
  refine ⟨max M1 M2, fun M0 hM0 => ?_⟩
  obtain ⟨κ1, H1⟩ := H1 M0 (le_of_max_le_left hM0)
  obtain ⟨κ2, H2⟩ := H2 M0 (le_of_max_le_right hM0)
  exact ⟨max κ1 κ2, fun κ hκ Tw hTw S M hSU hM hM' r hr =>
    ⟨H1 κ (le_of_max_le_left hκ) Tw hTw S M hSU hM hM' r hr, H2 κ (le_of_max_le_right hκ) Tw hTw S M hSU hM hM' r hr⟩⟩

theorem norm7_of (h1 : LocVal7) (h2 : LocalMeanFactorisationForSystems) : UniformLocalMeanProductLimit := by
  have h := pre7_and _ _ h1 h2
  intro k _ _ k' L K _ _ hS T gc hk g R
  obtain ⟨n0, H⟩ := h k k' L K hS T gc hk g R
  refine ⟨n0, fun n hn O => ?_⟩
  obtain ⟨M1, H⟩ := H n hn O
  refine ⟨M1, fun M0 hM0 => ?_⟩
  obtain ⟨κ0, H⟩ := H M0 hM0
  exact ⟨κ0, fun κ hκ Tw hTw S M hSU hM hM' r hr =>
    normA_of T gc g R n O κ Tw S M r (H κ hκ Tw hTw S M hSU hM hM' r hr).1 (H κ hκ Tw hTw S M hSU hM hM' r hr).2⟩

theorem xNorm_of (h1 : XLocVal) (h2 : ConditionalLocalMeanFactorisation) : ArtinGalois.AutomorphicHeckeAnalysis.L8.UniformMeanLimitOfLocalIdentity := by
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  exact norm7_of (h1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) (h2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)

section rat
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def RatAt (I : ℂ → ℂ) (q : ℕ) (M : ℝ) (y : ℂ) : Prop :=
  ∃ pa pb : Polynomial ℂ, pb.eval ((q : ℂ) ^ (-(M : ℂ))) ≠ 0 ∧ pa.eval ((q : ℂ) ^ (-(M : ℂ))) = y * pb.eval ((q : ℂ) ^ (-(M : ℂ))) ∧
    ∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * pb.eval ((q : ℂ) ^ (-s)) = pa.eval ((q : ℂ) ^ (-s))

def SplitRationalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ) : Prop :=
  (∃ S, IsPt c t S ∧ ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
    ∃ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
    IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) ∧ IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
    ∃ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) ∧ IsUniformSplitFamily E ∧
    RatAt (fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
      rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) (g.Qs v h).x.q M y) ∧
  ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
    ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
    IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
    ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) → IsUniformSplitFamily E →
    (∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧ ∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
      rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s))) →
    RatAt (fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
      rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) (g.Qs v h).x.q M y

def InertRationalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : ¬ (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ) : Prop :=
  (∃ S, IsPt c t S ∧ ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
    ∃ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') ∧
    ∃ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) ∧ IsUniformInertFamily E ∧
    RatAt (fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) (g.Qi v h).x.q M y) ∧
  ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
    ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
    ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) → IsUniformInertFamily E →
    (∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧ ∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
        hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s))) →
    RatAt (fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) (g.Qi v h).x.q M y

def LocRatB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ∃ φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ c, Continuous (φ c)) ∧
    ∀ c t, (∀ h, SplitRationalMean T g n r M v (DsT S i μ) h c t (φ c t)) ∧ ∀ h, InertRationalMean T g n r M v (DsT S i μ) h c t (φ c t)

theorem isSplitLocalMean_iff_of_rationalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y m : ℂ) (hT : SplitRationalMean T g n r M v D h c t y) :
    IsSplitLocalMean T g n r M v D h c t m ↔ m = y := by
  have hq : 1 < (g.Qs v h).x.q := NumberField.HeightOneSpectrum.one_lt_absNorm (g.Qs v h).x.v
  constructor
  · intro hm
    obtain ⟨⟨S, hS, a, ε, rr, hL, σ₁, σb, σ₂, h1, h2, h3, ω, E, h4, h5, pa, pb, hpb, hpa, C, hC⟩, -⟩ := hT
    have hpb0 : pb ≠ 0 := fun h0 => hpb (by simp [h0])
    exact mul_right_cancel₀ hpb ((hm S hS a ε rr hL σ₁ σb σ₂ h1 h2 h3 ω E h4 h5 pa pb hpb0 ⟨C, hC⟩).trans hpa)
  · rintro rfl
    intro S hS a ε rr hL σ₁ σb σ₂ h1 h2 h3 ω E h4 h5 ha hb hb0 hC'
    obtain ⟨C', hC'⟩ := hC'
    obtain ⟨pa, pb, hpb, hpa, C, hC⟩ := hT.2 S hS a ε rr hL σ₁ σb σ₂ h1 h2 h3 ω E h4 h5 ⟨ha, hb, hb0, C', hC'⟩
    exact ArtinGaloisProofs.a12_l7n_norm7.rat_val _ _ hq _ _ pa pb ha hb hpb hpa C C' hC hC'

theorem isInertLocalMean_iff_of_rationalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : ¬ (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y m : ℂ) (hT : InertRationalMean T g n r M v D h c t y) :
    IsInertLocalMean T g n r M v D h c t m ↔ m = y := by
  have hq : 1 < (g.Qi v h).x.q := NumberField.HeightOneSpectrum.one_lt_absNorm (g.Qi v h).x.v
  constructor
  · intro hm
    obtain ⟨⟨S, hS, a, ε, rr, hL, σ', h1, ω, E, h4, h5, pa, pb, hpb, hpa, C, hC⟩, -⟩ := hT
    have hpb0 : pb ≠ 0 := fun h0 => hpb (by simp [h0])
    exact mul_right_cancel₀ hpb ((hm S hS a ε rr hL σ' h1 ω E h4 h5 pa pb hpb0 ⟨C, hC⟩).trans hpa)
  · rintro rfl
    intro S hS a ε rr hL σ' h1 ω E h4 h5 ha hb hb0 hC'
    obtain ⟨C', hC'⟩ := hC'
    obtain ⟨pa, pb, hpb, hpa, C, hC⟩ := hT.2 S hS a ε rr hL σ' h1 ω E h4 h5 ⟨ha, hb, hb0, C', hC'⟩
    exact ArtinGaloisProofs.a12_l7n_norm7.rat_val _ _ hq _ _ pa pb ha hb hpb hpa C C' hC hC'

theorem locVal_of_rat (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (h : LocRatB T gc g n O κ Tw S M r) :
    LocValB T gc g n O κ Tw S M r := by
  intro i μ hμ v
  obtain ⟨φ, hφc, hφ⟩ := h i μ hμ v
  exact ⟨φ, hφc, fun c t m => ⟨fun hs => isSplitLocalMean_iff_of_rationalMean T g n r M v _ hs c t _ m ((hφ c t).1 hs),
    fun hi => isInertLocalMean_iff_of_rationalMean T g n r M v _ hi c t _ m ((hφ c t).2 hi)⟩⟩
end rat

def LocRat7 : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocRatB T gc g n O κ Tw S M r
def XLocRat : Prop := UnderNormHypotheses LocRat7

theorem locVal7_of (h : LocRat7) : LocVal7 := by
  intro k _ _ k' L K _ _ hS T gc hk g R
  obtain ⟨n0, H⟩ := h k k' L K hS T gc hk g R
  refine ⟨n0, fun n hn O => ?_⟩
  obtain ⟨M1, H⟩ := H n hn O
  refine ⟨M1, fun M0 hM0 => ?_⟩
  obtain ⟨κ0, H⟩ := H M0 hM0
  exact ⟨κ0, fun κ hκ Tw hTw S M hSU hM hM' r hr =>
    locVal_of_rat T gc g n O κ Tw S M r (H κ hκ Tw hTw S M hSU hM hM' r hr)⟩

theorem xNorm_of_rat (h1 : XLocRat) (h2 : ConditionalLocalMeanFactorisation) : ArtinGalois.AutomorphicHeckeAnalysis.L8.UniformMeanLimitOfLocalIdentity := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
  xNorm_of (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    locVal7_of (h1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) h2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14

end ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation
