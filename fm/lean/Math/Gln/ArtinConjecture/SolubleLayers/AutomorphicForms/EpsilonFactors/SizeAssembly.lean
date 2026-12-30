import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.SizeDefs
import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.Conjunction
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGaloisProofs.a12_l7n ArtinGaloisProofs.a12_l7j
section lim
variable {k : Fld} [NumberField k] [IsCMField k]

theorem limit_over_places {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (Mv : LocalMeanFamily T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n)
    (E₀ : Finset (places k).V)
    (hloc : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Mv v E = Mv v E')
    (hHloc : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → HasLocalMean T g n r M v E → HasLocalMean T g n r M v E')
    (hL : SizedLocalComparisonAtPlace (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Mv)
    (hsz : ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → ∀ P, Sized (FiniteLocalData.mix P (Ds i' μ') (Ds i μ)))
    (hok : ∀ i μ, IsSupportedOffS T Tw n gc μ → (Ds i μ).IsAdmissibleLocalData₂)
    (hbd : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v (Ds i μ))
    (hN : LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) Mv Ds)
    (hE : TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds)
    (hTl : TruncatedMeasuresConverge₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds)
    (hU : ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' →
      ∀ (P Q : Finset (places k).V) (Λ Λ' : ConfigurationMeasure k) (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
      (IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M Q Λ → IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M Q Λ' →
        ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1) ∧
      (E₀ ⊆ P → (∀ p ∈ μ.support, pl p ∈ P) → (∀ p ∈ μ'.support, pl p ∈ P) →
        IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M P Λ → IsLamP g _ r (S.Φa * (Ds i' μ').Φ) M P Λ' →
        ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1)) :
    L7B (T := T) (gc := gc) (g := g) (R := R) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) := by
  unfold L7B
  intro i i' μ μ' Λ Λ' hμ hμ' hΛ hΛ' c F hF hFc
  unfold SizedLocalComparisonAtPlace at hL
  unfold LocalMeanProductLimit₂ at hN
  obtain ⟨hHM, A, hA0, hAc, hconv⟩ := hN
  unfold TruncatedMeasuresExist at hE
  unfold TruncatedMeasuresConverge₂ at hTl
  let Good : (places k).V → FiniteLocalData g n → Prop := fun v E =>
    HasLocalMean T g n r M v E ∧ (∀ c', Continuous (Mv v E c')) ∧ ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v E
  have hLocalGLSubgroup : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Good v E → Good v E' := by
    intro v E E' h hg
    refine ⟨hHloc v E E' h hg.1, fun c' => ?_, bdd_at v E E' h hg.2.2⟩
    rw [← hloc v E E' h]; exact hg.2.1 c'
  have exD : ∀ (i₀ : ArtinGalois.PW.Fam Tw) μ₀, IsSupportedOffS T Tw n gc μ₀ → ∀ P, ∃ Λ₁ : ConfigurationMeasure k,
      IsLamP g _ r (S.Φa * (Ds i₀ μ₀).Φ) M P Λ₁ := by
    intro i₀ μ₀ h₀ P
    obtain ⟨Λ₁, h⟩ := hE i₀ μ₀ i₀ μ₀ h₀ h₀ P P
    rw [mix_self] at h
    exact ⟨Λ₁, h⟩
  choose ΛP hΛP using exD i μ hμ
  choose ΛP' hΛP' using exD i' μ' hμ'
  let P₁ : Finset (places k).V := E₀ ∪ μ.support.image (fun p => pl p) ∪ μ'.support.image (fun p => pl p)
  have hfin : ∀ P : Finset (places k).V, P₁ ⊆ P →
      ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i' μ') c t) / A P c t) * (ΛP P).d c.2.1 t ∂(ΛP P).ν c.2.1 =
        ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t) * (ΛP' P).d c.2.1 t ∂(ΛP' P).ν c.2.1 := by
    intro P hP
    have hS1 : E₀ ⊆ P := fun v hv => hP (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
    have hS2 : ∀ p ∈ μ.support, pl p ∈ P := fun p hp => hP (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    have hS3 : ∀ p ∈ μ'.support, pl p ∈ P := fun p hp => hP (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    have e := fin_id c.2.1 (fun E Λ₁ => Sized E ∧ IsLamP g _ r (S.Φa * E.Φ) M P Λ₁) (fun v E => Mv v E c) P (Ds i μ) (Ds i' μ') Good
      (fun v E E' h => congrFun (hloc v E E' h) c) hLocalGLSubgroup
      (fun v => ⟨(hHM i μ hμ v).1, (hHM i μ hμ v).2, hbd i μ hμ v⟩)
      (fun v => ⟨(hHM i' μ' hμ' v).1, (hHM i' μ' hμ' v).2, hbd i' μ' hμ' v⟩)
      (fun v => (hHM i μ hμ v).2 c) (fun v => (hHM i' μ' hμ' v).2 c)
      (fun v E E' hv hE' hE'' hat hg hg' Λ₁ Λ₂ h1 h2 G hG hGc =>
        hL P v E E' h1.1 h2.1 hv hE' hE'' hat hg.2.2 hg'.2.2 hg.1 hg'.1 (fun c' => ⟨hg.2.1 c', hg'.2.1 c'⟩) Λ₁ Λ₂ h1.2 h2.2 c G hG hGc)
      (fun Λ₁ Λ₂ h1 h2 G hG hGb => (hU i μ i μ hμ hμ P P Λ₁ Λ₂ c G hG hGb).1
        (by rw [mix_self]; exact h1.2) (by rw [mix_self]; exact h2.2))
      (fun Λ₁ Λ₂ h1 h2 G hG hGb => (hU i μ i' μ' hμ hμ' P P Λ₁ Λ₂ c G hG hGb).2 hS1 hS2 hS3 h1.2 h2.2)
      (fun Q => (hE i μ i' μ' hμ hμ' Q P).imp fun _ h => ⟨hsz i μ i' μ' hμ hμ' Q, h⟩) (hok i μ hμ) (hok i' μ' hμ') 
      (ΛP P) ⟨by simpa only [mix_self] using hsz i μ i μ hμ hμ P, hΛP P⟩
      (ΛP' P) ⟨by simpa only [mix_self] using hsz i' μ' i' μ' hμ' hμ' P, hΛP' P⟩
      (fun t => F t * (A P c t)⁻¹) (hF.mul ((hAc P c).inv₀ (hA0 P c))) hFc.mul_right
    calc _ = ∫ t, F t * (A P c t)⁻¹ * (∏ v ∈ P, Mv v (Ds i' μ') c t) * (ΛP P).d c.2.1 t ∂(ΛP P).ν c.2.1 := by
          congr 1; funext t; ring
      _ = ∫ t, F t * (A P c t)⁻¹ * (∏ v ∈ P, Mv v (Ds i μ) c t) * (ΛP' P).d c.2.1 t ∂(ΛP' P).ν c.2.1 := e
      _ = _ := by congr 1; funext t; ring
  have side : ∀ (i₀ : ArtinGalois.PW.Fam Tw) μ₀ (i₁ : ArtinGalois.PW.Fam Tw) μ₁ (Λ₀ : ConfigurationMeasure k) (ΛQ : Finset (places k).V → ConfigurationMeasure k),
      IsSupportedOffS T Tw n gc μ₀ → IsSupportedOffS T Tw n gc μ₁ → IsLam g _ r (S.Φ i₀ μ₀) M Λ₀ →
      (∀ P, IsLamP g _ r (S.Φa * (Ds i₀ μ₀).Φ) M P (ΛQ P)) →
      Tendsto (fun P => ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i₁ μ₁) c t) / A P c t) * (ΛQ P).d c.2.1 t ∂(ΛQ P).ν c.2.1)
        atTop (𝓝 (∫ t, F t * E7 T Tw n gc R M i₁ μ₁ c t * Λ₀.d c.2.1 t ∂Λ₀.ν c.2.1)) := by
    intro i₀ μ₀ i₁ μ₁ Λ₀ ΛQ h₀ h₁ hΛ₀ hΛQ
    obtain ⟨B, hB⟩ := (hconv i₁ μ₁ h₁ c).1 (tsupport F) hFc.isCompact
    refine lim_side c.2.1 Λ₀ ΛQ (fun P t => (∏ v ∈ P, Mv v (Ds i₁ μ₁) c t) / A P c t) F _ hF hFc
      (fun P => (continuous_finsetProd _ fun w _ => (hHM i₁ μ₁ h₁ w).2 c).div (hAc P c) (hA0 P c)) B hB
      ((hconv i₁ μ₁ h₁ c).2 Λ₀ F hF hFc) ?_
    intro e he
    obtain ⟨P₀, hP₀⟩ := hTl i₀ μ₀ h₀ Λ₀ hΛ₀ e he
    exact ⟨P₀, fun P hP G hG hGb => hP₀ P hP (ΛQ P) (hΛQ P) c G hG hGb⟩
  have hl := side i μ i' μ' Λ ΛP hμ hμ' hΛ hΛP
  have hr' := side i' μ' i μ Λ' ΛP' hμ' hμ hΛ' hΛP'
  exact tendsto_nhds_unique (hl.congr' (eventually_atTop.2 ⟨P₁, fun P hP => hfin P hP⟩)) hr'
end lim

open ArtinGalois.AutomorphicHeckeAnalysis in
theorem join : SizedLocalEpsilonComparison → L10.MixSize → L10.StandardSystemMeanProductLimit → L10.StandardSystemTruncationsExist → L10.StandardSystemTruncationsConverge → L10.StandardSystemTruncationsAgree → L10.StandardSystemEstimate := by
  intro p1 p0 p2 p3 p4 p5
  have q := pre9_and _ _ (pre9_and _ _ (pre7_pre9 _ p1) p0) (pre9_and _ _ p2 (pre9_and _ _ p3 (pre9_and _ _ p4 p5)))
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData at q
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemEstimate ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb g R
  obtain ⟨n₀, hn⟩ := q k k' L K hS T gc hb g R
  refine ⟨n₀, fun n hn₀ O => ?_⟩
  obtain ⟨M₁, hM⟩ := hn n hn₀ O
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hM M₀ hM₀
  refine ⟨κ₀, fun κ hκ₀ Tw hTw S M hSX h1 h2 r hr => ?_⟩
  obtain ⟨a, b, c, d, e⟩ := hκ κ hκ₀ Tw hTw S M hSX h1 h2 r hr
  exact limit_over_places T gc g R n O κ Tw S M r (MvC T g n r M) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S)
    (fun v D D' h => mvC_eq_of_agree_at T g n r M v D D' h) (fun v D D' h hD => hasM_of_agree_at T g n r M v D D' h hD) a.1 a.2
    (fun i μ h => (datum_admissible_and_bounded S hSX i μ h).1) (fun i μ h => (datum_admissible_and_bounded S hSX i μ h).2) b c d e

end ArtinSoluble.X.L7
