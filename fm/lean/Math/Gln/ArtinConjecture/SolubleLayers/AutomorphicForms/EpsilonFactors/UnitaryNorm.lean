import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.LocalContinuation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
noncomputable section
namespace ArtinSoluble.X.L7.Un
open ArtinGaloisProofs.a12_l7n_norm7 ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
section
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem standard_auxData {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) := by
  have hex : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S x := hX.2
  have hD : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ D := by
    simp only [ArtinGalois.AutomorphicHeckeAnalysis.L10.E0, ArtinGalois.AutomorphicHeckeAnalysis.L10.T0, dif_pos hex]
    exact hex.choose_spec.2.2.2.2.2.2 i μ hμ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW
  rw [dif_pos hD]
  exact hD.choose_spec

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} in
def LocalContinuationIdentity (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∃ (Av : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (εv : ArtinGalois.PW.Fam Tw → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Av v c t ≠ 0) ∧ (∀ v c, Continuous (Av v c)) ∧ (∀ i v c, Continuous (εv i v c)) ∧
    (∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, εv i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, εv i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ →
      (∀ v, (∀ h, ∃ ω, (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) ∧ IsUnitaryCharacter₂ ω) ∧
        ∀ h, ∃ ω, (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) ∧ IsUnitaryCharacter₂ ω) ∧
      ∃ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
      (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) ∧
      ∀ v c t, (∀ h, SplitMeanContinuesTo T g n r M v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) h c t
          (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ∧
        ∀ h, InertMeanContinuesTo T g n r M v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) h c t
          (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)
def LocId9E : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalContinuationIdentity T gc g R n O κ Tw S M r

theorem locId : LocalCorrespondence.LLC → ParEx → UnitEx9 → LocVal9N → LocId9E := by
  intro hL hP hU hV
  obtain ⟨_, _, ⟨a, ε, rr, hIsL⟩, _⟩ := hL
  unfold LocId9E ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n2, h2⟩ := hU k k' L K hS T gc hB g R
  obtain ⟨n3, h3⟩ := hV k k' L K hS T gc hB g R
  refine ⟨max n2 n3, fun n hn O => ?_⟩
  obtain ⟨M2, h2⟩ := h2 n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M3, h3⟩ := h3 n (le_trans (le_max_right _ _) hn) O
  refine ⟨max M2 M3, fun M₀ hM => ?_⟩
  obtain ⟨κ2, h2⟩ := h2 M₀ (le_trans (le_max_left _ _) hM)
  obtain ⟨κ3, h3⟩ := h3 M₀ (le_trans (le_max_right _ _) hM)
  refine ⟨max κ2 κ3, fun κ hκ Tw hTw S M hX hM0 hM1 r hr => ?_⟩
  have U := h2 κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  have V := h3 κ (le_trans (le_max_right _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  obtain ⟨Av, εv, h0, hc, hεc, hZ, hval⟩ := V
  refine ⟨Av, εv, h0, hc, hεc, hZ, fun i μ hμ => ⟨U i μ hμ, ?_⟩⟩
  obtain ⟨f, hf1, hf2, hpure, -⟩ := standard_auxData S hX i μ hμ
  have hv := hval i μ hμ f hf1 hf2 hpure
  refine ⟨f, hf1, hf2, fun v c t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨S', hPt, hw⟩ := hP k k' L K hS T r c t a ε rr hIsL
    obtain ⟨σ₁, σb, σ₂, e1, e2, e3⟩ := hw (g.Qs v h).w
    obtain ⟨ω, E, hT, hUn, hdual, hyp453⟩ := hpure.2.2.1 v h
    have hAd : IsAdmissibleSplitMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t (fun s => ∫ o, E.f o *
        (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) :=
      ⟨S', hPt, a, ε, rr, hIsL, σ₁, σb, σ₂, e1, e2, e3, ω, E, hT, hUn, rfl⟩
    exact ⟨_, hAd, (hv v c t).1 h a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453⟩
  · obtain ⟨S', hPt, hw⟩ := hP k k' L K hS T r c t a ε rr hIsL
    obtain ⟨σ', -, -, e1, -, -⟩ := hw (g.Qi v h).w
    obtain ⟨ω, E, hT, hUn, hyp453⟩ := hpure.2.2.2 v h
    have hAd : IsAdmissibleInertMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t (fun s => ∫ o, E.f o *
        rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) :=
      ⟨S', hPt, a, ε, rr, hIsL, σ', e1, ω, E, hT, hUn, rfl⟩
    exact ⟨_, hAd, (hv v c t).2 h a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453⟩

end
section
open NumberField MeasureTheory
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit

section loc
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem inertLocalValue_iff_eq (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx) (hPG : ParGen)
    (hGP : GamPar) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (hr0 : 0 < r) (hrn : 2 * r < 2 * n + 1) (M : ℝ)
    (v : (places k).V) (D : FiniteLocalData g n) (h : ¬ (places k).split v)
    (hTU : ∃ ω, (g.Qi v h).Test ω (D.Φi v h) ∧ IsUnitaryCharacter₂ ω) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ)
    (hy : InertMeanContinuesTo T g n r M v D h c t y) (m : ℂ) : IsInertLocalMean T g n r M v D h c t m ↔ m = y := by
  have hq : 1 < (g.Qi v h).x.q := NumberField.HeightOneSpectrum.one_lt_absNorm (g.Qi v h).x.v
  obtain ⟨I, hA, U, G, hUo, hUc, hM, hG, hGM, C, hC⟩ := hy
  obtain ⟨S₀, hS₀, a₀, ε₀, rr₀, hL₀, σ₀, hσ₀, ω₀, E₀, hT₀, hU₀, hI⟩ := hA
  obtain ⟨hg₀, he₀, hc₀⟩ := (hPG k k' L K hS T r c t S₀ hS₀ a₀ ε₀ rr₀ hL₀ (g.Qi v h).w).1 σ₀ hσ₀
  have hLUv := (hLU hLo hLB hLam k g n r v hr0 hrn a₀ ε₀ rr₀ hL₀).1 h σ₀ hg₀ he₀ hc₀ (D.Φi v h)
  constructor
  · intro hm
    obtain ⟨⟨ha, hb, hb0, C', hrel⟩, -⟩ := hLUv hTU.choose hTU.choose E₀ E₀ hTU.choose_spec.1 hTU.choose_spec.2 hU₀ hTU.choose_spec.1 hTU.choose_spec.2 hU₀
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C C' → G s * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      rw [← (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2]; exact hrel s (lt_of_lt_of_le hs (min_le_right _ _))
    obtain ⟨a₀', b₀, hb₀0, hb₀X, ha₀X, C'', hr⟩ := reduce hq M hUo hUc hM hG C (fun s hs => (hC s hs).1) ha hb hb0 _ hrelG
    have := hm S₀ hS₀ a₀ ε₀ rr₀ hL₀ σ₀ hσ₀ ω₀ E₀ hT₀ hU₀ a₀' b₀ hb₀0 ⟨min C C'', fun s hs => by
      have e := (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2
      dsimp only at e
      rw [e]; exact hr s (lt_of_lt_of_le hs (min_le_right _ _))⟩
    rw [ha₀X, hGM] at this
    exact mul_right_cancel₀ hb₀X this
  · rintro rfl
    intro S hSp a ε rr hL σ' hσ ω E hT hUn ha hb hb0 hrel'
    obtain ⟨C', hrel'⟩ := hrel'
    have hgp := (hGP k k' L K hS T r c t S₀ S hS₀ hSp a₀ ε₀ rr₀ a ε rr hL₀ hL (g.Qi v h).w).1 σ₀ σ' hσ₀ hσ
    obtain ⟨-, C₁, heq⟩ := hLUv hTU.choose hTU.choose E₀ E hTU.choose_spec.1 hTU.choose_spec.2 hU₀ hTU.choose_spec.1 hTU.choose_spec.2 hUn
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C (min C₁ C') → G s * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      have h1 : s.re < C := lt_of_lt_of_le hs (min_le_left _ _)
      have h2 : s.re < C₁ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : s.re < C' := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
      have e1 := (hC s h1).2
      dsimp only at e1
      have e3 := hrel' s h3
      simp_rw [← hgp] at e3
      rw [← e1, heq s h2]; exact e3
    have := eqOn_G hq hUo hUc hG C (fun s hs => (hC s hs).1) ha hb _ hrelG (M : ℂ) hM
    rw [hGM] at this; exact this

theorem splitLocalValue_iff_eq (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx) (hPG : ParGen)
    (hGP : GamPar) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (hr0 : 0 < r) (hrn : 2 * r < 2 * n + 1) (M : ℝ)
    (v : (places k).V) (D : FiniteLocalData g n) (h : (places k).split v)
    (hTU : ∃ ω, (g.Qs v h).Test ω (D.Φs v h) ∧ IsUnitaryCharacter₂ ω) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ)
    (hy : SplitMeanContinuesTo T g n r M v D h c t y) (m : ℂ) : IsSplitLocalMean T g n r M v D h c t m ↔ m = y := by
  have hq : 1 < (g.Qs v h).x.q := NumberField.HeightOneSpectrum.one_lt_absNorm (g.Qs v h).x.v
  obtain ⟨I, hA, U, G, hUo, hUc, hM, hG, hGM, C, hC⟩ := hy
  obtain ⟨S₀, hS₀, a₀, ε₀, rr₀, hL₀, σ₁, σb, σ₂, h1₀, h2₀, h3₀, ω₀, E₀, hT₀, hU₀, hI⟩ := hA
  have hPGv := hPG k k' L K hS T r c t S₀ hS₀ a₀ ε₀ rr₀ hL₀ (g.Qs v h).w
  obtain ⟨hg₁, he₁, hc₁⟩ := hPGv.1 σ₁ h1₀
  obtain ⟨hg₂, he₂, hc₂⟩ := hPGv.2 σb σ₂ h2₀ h3₀
  have hLUv := (hLU hLo hLB hLam k g n r v hr0 hrn a₀ ε₀ rr₀ hL₀).2 h σ₁ σ₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ (D.Φs v h)
  constructor
  · intro hm
    obtain ⟨⟨ha, hb, hb0, C', hrel⟩, -⟩ := hLUv hTU.choose hTU.choose E₀ E₀ hTU.choose_spec.1 hTU.choose_spec.2 hU₀ hTU.choose_spec.1 hTU.choose_spec.2 hU₀
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C C' → G s * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      have e1 := (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2
      dsimp only at e1
      rw [← e1]; exact hrel s (lt_of_lt_of_le hs (min_le_right _ _))
    obtain ⟨a₀', b₀, hb₀0, hb₀X, ha₀X, C'', hr⟩ := reduce hq M hUo hUc hM hG C (fun s hs => (hC s hs).1) ha hb hb0 _ hrelG
    have := hm S₀ hS₀ a₀ ε₀ rr₀ hL₀ σ₁ σb σ₂ h1₀ h2₀ h3₀ ω₀ E₀ hT₀ hU₀ a₀' b₀ hb₀0 ⟨min C C'', fun s hs => by
      have e := (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2
      dsimp only at e
      rw [e]; exact hr s (lt_of_lt_of_le hs (min_le_right _ _))⟩
    rw [ha₀X, hGM] at this
    exact mul_right_cancel₀ hb₀X this
  · rintro rfl
    intro S hSp a ε rr hL τ₁ τb τ₂ k1 k2 k3 ω E hT hUn ha hb hb0 hrel'
    obtain ⟨C', hrel'⟩ := hrel'
    have hgpv := hGP k k' L K hS T r c t S₀ S hS₀ hSp a₀ ε₀ rr₀ a ε rr hL₀ hL (g.Qs v h).w
    have hgp1 := hgpv.1 σ₁ τ₁ h1₀ k1
    have hgp2 := hgpv.2 σb τb σ₂ τ₂ h2₀ k2 h3₀ k3
    obtain ⟨-, C₁, heq⟩ := hLUv hTU.choose hTU.choose E₀ E hTU.choose_spec.1 hTU.choose_spec.2 hU₀ hTU.choose_spec.1 hTU.choose_spec.2 hUn
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C (min C₁ C') → G s * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      have h1 : s.re < C := lt_of_lt_of_le hs (min_le_left _ _)
      have h2 : s.re < C₁ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : s.re < C' := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
      have e1 := (hC s h1).2
      dsimp only at e1
      have e3 := hrel' s h3
      simp_rw [← hgp1, ← hgp2] at e3
      rw [← e1, heq s h2]; exact e3
    have := eqOn_G hq hUo hUc hG C (fun s hs => (hC s hs).1) ha hb _ hrelG (M : ℂ) hM
    rw [hGM] at this; exact this
end loc
end
section
open NumberField MeasureTheory
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit

section gen
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def HasCommonMeanContinuation (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ)
    (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  ∃ (Ap : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (e : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Ap v c t ≠ 0) ∧ (∀ v c, Continuous (Ap v c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → (∀ v c, Continuous (e i μ v c)) ∧
      (∀ v, (∀ h, ∃ ω, (g.Qs v h).Test ω ((Ds i μ).Φs v h) ∧ IsUnitaryCharacter₂ ω) ∧ ∀ h, ∃ ω, (g.Qi v h).Test ω ((Ds i μ).Φi v h) ∧ IsUnitaryCharacter₂ ω) ∧
      (∀ v c t, (∀ h, SplitMeanContinuesTo T g n r M v (Ds i μ) h c t (Ap v c t * e i μ v c t)) ∧
        ∀ h, InertMeanContinuesTo T g n r M v (Ds i μ) h c t (Ap v c t * e i μ v c t)) ∧
      ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P : Finset (places k).V, ∀ t ∈ Kc,
          ‖∏ v ∈ P, e i μ v c t‖ ≤ B) ∧
        ∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc →
          TendstoUniformlyOn (fun (P : Finset (places k).V) t => ∏ v ∈ P, e i μ v c t) (E7 T Tw n gc R M i μ c)
            Filter.atTop Kc

theorem norm_of_hasCommonMeanContinuation (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx) (hPG : ParGen)
    (hGP : GamPar) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ)
    (Tw : Tower2 k) (M : ℝ) (r : ℕ) (hr0 : 0 < r) (hrn : 2 * r < 2 * n + 1) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n)
    (hN : HasCommonMeanContinuation T gc g R n Tw M r Ds) :
    LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) Ds := by
  obtain ⟨Ap, e, hAp0, hApc, hF⟩ := hN
  have hφ : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v c t m,
      (∀ h, IsSplitLocalMean T g n r M v (Ds i μ) h c t m ↔ m = Ap v c t * e i μ v c t) ∧
        ∀ h, IsInertLocalMean T g n r M v (Ds i μ) h c t m ↔ m = Ap v c t * e i μ v c t := fun i μ hμ v c t m =>
    ⟨fun h => splitLocalValue_iff_eq hLU hLo hLB hLam hPG hGP T g n r hr0 hrn M v _ h (((hF i μ hμ).2.1 v).1 h) c t _
        (((hF i μ hμ).2.2.1 v c t).1 h) m,
     fun h => inertLocalValue_iff_eq hLU hLo hLB hLam hPG hGP T g n r hr0 hrn M v _ h (((hF i μ hμ).2.1 v).2 h) c t _
        (((hF i μ hμ).2.2.1 v c t).2 h) m⟩
  refine normA_ofD T gc g R n Tw M r Ds (fun i μ hμ v => ⟨fun c t => Ap v c t * e i μ v c t,
    fun c => (hApc v c).mul ((hF i μ hμ).1 v c), fun c t m => hφ i μ hμ v c t m⟩) ⟨Ap, e, hAp0, hApc, fun i μ hμ => ?_⟩
  refine ⟨fun v c t => ?_, (hF i μ hμ).2.2.2⟩
  exact localMean_eq_of_iff T g n r M v _ (fun c t => Ap v c t * e i μ v c t) (fun c t m => hφ i μ hμ v c t m) c t
end gen

def CommonMeanContinuationExists : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r =>
  HasCommonMeanContinuation T gc g R n Tw M r (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S)

theorem norm_of_commonMeanContinuationExists (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx)
    (hPG : ParGen) (hGP : GamPar) (h : CommonMeanContinuationExists) : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMeanProductLimit := by
  intro k _ _ k' L K _ _ hS T gc hk g R
  obtain ⟨n0, H⟩ := h k k' L K hS T gc hk g R
  refine ⟨max n0 (R + 1), fun n hn O => ?_⟩
  obtain ⟨M1, H⟩ := H n (le_of_max_le_left hn) O
  refine ⟨M1, fun M0 hM0 => ?_⟩
  obtain ⟨κ0, H⟩ := H M0 hM0
  have hnR : R + 1 ≤ n := le_of_max_le_right hn
  exact ⟨κ0, fun κ hκ Tw hTw S M hSU hM hM' r hr => by
    have hr' := Finset.mem_Icc.mp hr
    exact norm_of_hasCommonMeanContinuation hLU hLo hLB hLam hPG hGP T gc g R n Tw M r (by omega) (by omega) _
      (H κ hκ Tw hTw S M hSU hM hM' r hr)⟩

theorem unitaryNorm_of_commonMeanContinuation (hLU : LocUniq') (hLam : LamEx) (hPG : ParGen) (hGP : GamPar) (h : NormalizationHypotheses CommonMeanContinuationExists) :
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.MeanLimitOfUnitaryLocalIdentity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.MeanLimitOfUnitaryLocalIdentity
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  exact norm_of_commonMeanContinuationExists hLU a5 a4 hLam hPG hGP (h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
end
section
open NumberField MeasureTheory Complex
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData ArtinGaloisProofs.a12_l7n_norm7

section proofs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem hasCommonMeanContinuation_of_prodLimB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (h1 : LocalContinuationIdentity T gc g R n O κ Tw S M r) (h2 : ProdLimB T gc g R n Tw M r) :
    HasCommonMeanContinuation T gc g R n Tw M r (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S) := by
  obtain ⟨Av, εv, hA0, hAc, hεc, hZ, hL⟩ := h1
  set fF : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v : (places k).V, grp n ((places k).split v) → ℂ :=
    fun i μ hμ => Classical.choose (hL i μ hμ).2 with hfF
  have hfS : ∀ i μ (hμ : IsSupportedOffS T Tw n gc μ), _ := fun i μ hμ => Classical.choose_spec (hL i μ hμ).2
  set H : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ :=
    fun i μ v c t => if hμ : IsSupportedOffS T Tw n gc μ then HvC (W0 T Tw n gc) (th R) i v (fF i μ hμ v) c.2.1 t M else 0 with hH
  refine ⟨Av, fun i μ v c t => εv i v c t * H i μ v c t, hA0, hAc, fun i μ hμ => ?_⟩
  have hHe : ∀ v c t, H i μ v c t = HvC (W0 T Tw n gc) (th R) i v (fF i μ hμ v) c.2.1 t M := fun v c t => by
    simp only [hH, dif_pos hμ]
  obtain ⟨hmono, hone, hloc⟩ := hfS i μ hμ
  have hP := h2 i μ hμ (fF i μ hμ) hmono hone
  refine ⟨fun v c => ?_, (hL i μ hμ).1, fun v c t => ?_, fun c => ?_⟩
  · show Continuous (fun t => εv i v c t * H i μ v c t)
    have : (fun t => εv i v c t * H i μ v c t) = fun t => εv i v c t * HvC (W0 T Tw n gc) (th R) i v (fF i μ hμ v) c.2.1 t M :=
      funext fun t => by rw [hHe]
    rw [this]; exact (hεc i v c).mul ((hP c).1 v)
  · show (∀ h, SplitMeanContinuesTo T g n r M v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) h c t (Av v c t * (εv i v c t * H i μ v c t))) ∧
      ∀ h, InertMeanContinuesTo T g n r M v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) h c t (Av v c t * (εv i v c t * H i μ v c t))
    rw [hHe, ← mul_assoc]; exact hloc v c t
  · obtain ⟨hcont, hB, hU⟩ := hP c
    obtain ⟨Z, hZ1, hZ2⟩ := hZ i c
    have hprod : ∀ (P : Finset (places k).V) t, ∏ v ∈ P, (εv i v c t * H i μ v c t) =
        (∏ v ∈ P ∩ Z, εv i v c t) * ∏ v ∈ P, HvC (W0 T Tw n gc) (th R) i v (fF i μ hμ v) c.2.1 t M := by
      intro P t
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [← Finset.prod_filter_mul_prod_filter_not P (· ∈ Z)]
        rw [Finset.prod_eq_one (s := P.filter (· ∉ Z)) (fun v hv => hZ1 v (Finset.mem_filter.mp hv).2 t), mul_one]
        congr 1
      · exact Finset.prod_congr rfl fun v _ => hHe v c t
    have hεB : ∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ Bε : ℝ, 0 ≤ Bε ∧ ∀ P : Finset (places k).V, ∀ t ∈ Kc,
        ‖∏ v ∈ P ∩ Z, εv i v c t‖ ≤ Bε := by
      intro Kc hK
      have hb : ∀ v, ∃ b : ℝ, 1 ≤ b ∧ ∀ t ∈ Kc, ‖εv i v c t‖ ≤ b := by
        intro v
        obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (hεc i v c).continuousOn
        exact ⟨max b 1, le_max_right _ _, fun t ht => (hb t ht).trans (le_max_left _ _)⟩
      choose b hb1 hb2 using hb
      refine ⟨∏ v ∈ Z, b v, Finset.prod_nonneg fun v _ => (zero_le_one.trans (hb1 v)), fun P t ht => ?_⟩
      rw [norm_prod]
      calc ∏ v ∈ P ∩ Z, ‖εv i v c t‖ ≤ ∏ v ∈ P ∩ Z, b v :=
            Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => hb2 v t ht
        _ ≤ ∏ v ∈ Z, b v := Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
            (fun v _ => zero_le_one.trans (hb1 v)) fun v _ _ => hb1 v
    refine ⟨fun Kc hK => ?_, fun Kc hK => ?_⟩
    · obtain ⟨Bε, hBε0, hBε⟩ := hεB Kc hK
      obtain ⟨BH, hBH⟩ := hB Kc hK
      refine ⟨Bε * BH, fun P t ht => ?_⟩
      rw [hprod, norm_mul]
      exact mul_le_mul (hBε P t ht) (hBH P t ht) (norm_nonneg _) hBε0
    · obtain ⟨Bε, hBε0, hBε⟩ := hεB Kc hK
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      have hU' := Metric.tendstoUniformlyOn_iff.mp (hU Kc hK) (δ / (Bε + 1)) (by positivity)
      filter_upwards [hU', Filter.eventually_ge_atTop Z] with P hP hPZ t ht
      have hPZ' : P ∩ Z = Z := Finset.inter_eq_right.mpr hPZ
      rw [hprod, hPZ']
      unfold E7
      rw [← hZ2 t, dist_eq_norm, ← mul_sub, norm_mul]
      have h1 := hP t ht
      rw [dist_eq_norm] at h1
      have h2 : ‖∏ v ∈ Z, εv i v c t‖ ≤ Bε := by simpa [hPZ'] using hBε P t ht
      calc ‖∏ v ∈ Z, εv i v c t‖ * ‖_‖ ≤ Bε * (δ / (Bε + 1)) := mul_le_mul h2 h1.le (norm_nonneg _) hBε0
        _ < δ := by
          rw [mul_div_assoc']
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
end proofs

theorem localMeanValueSystem_ofE (h1 : LocId9E) (h2 : ProdLim9) : CommonMeanContinuationExists := by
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
    hasCommonMeanContinuation_of_prodLimB T gc g R n O κ Tw S M r (H1 κ (le_of_max_le_left hκ) Tw hTw S M hSU hM hM' r hr)
      (H2 κ (le_of_max_le_right hκ) Tw hTw S M hSU hM hM' r hr)⟩
end

open ArtinGalois.AutomorphicHeckeAnalysis in
theorem XNorm_holds (hLU : LocalMeanUniquenessFixedData.LocUniq') (hLam : LocalMeanUniquenessFixedData.LamEx) (hPG : LocalMeanUniquenessFixedData.ParGen) (hGP : LocalMeanUniquenessFixedData.GamPar) (hP : FamilyMeanLocalValue.ParEx)
    (hU : FamilyMeanLocalValue.UnitEx9) (hV : FamilyMeanLocalValue.LocVal9N) (hA3 : ArtinGalois.PW.CompactGroupMomentBounds) (hPC : Lf.LocalMeanWithTestPolynomial) : BoundedLocalFactor.MeanLimitOfUnitaryLocalIdentity :=
  fun a1 _ a3 a4 a5 a6 a7 a8 _ _ a11 a12 _ _ => norm_of_commonMeanContinuationExists hLU a5 a4 hLam hPG hGP
    (localMeanValueSystem_ofE (locId a1.llc hP hU hV) (prodLim9_of (locCont9_of a11 a12 a3 hA3 a6 a7 a8 hPC)))
end ArtinSoluble.X.L7.Un
