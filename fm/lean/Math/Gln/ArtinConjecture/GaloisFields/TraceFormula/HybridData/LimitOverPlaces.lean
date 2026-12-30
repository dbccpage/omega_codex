import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.FiniteChain
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.L8

section lim
variable {k : Fld} [NumberField k] [IsCMField k]

theorem lim_side {ι : Type} [SemilatticeSup ι] [Nonempty ι] {m : ℕ} (π : Fin m → Form k) (Λ : ConfigurationMeasure k) (ΛP : ι → ConfigurationMeasure k)
    (R : ι → (Fin m → ℝ) → ℂ) (F : (Fin m → ℝ) → ℂ) (L : ℂ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (hRc : ∀ P, Continuous (R P)) (B : ℝ) (hB : ∀ P, ∀ t ∈ tsupport F, ‖R P t‖ ≤ B)
    (hconv : Tendsto (fun P => ∫ t, F t * R P t * Λ.d π t ∂Λ.ν π) atTop (𝓝 L))
    (htail : ∀ e > (0 : ℝ), ∃ P₀, ∀ P, P₀ ≤ P → ∀ G : (Fin m → ℝ) → ℂ, Measurable G → (∀ t, ‖G t‖ ≤ 1) →
      ‖(∫ t, G t * (ΛP P).d π t ∂(ΛP P).ν π) - ∫ t, G t * Λ.d π t ∂Λ.ν π‖ ≤ e) :
    Tendsto (fun P => ∫ t, F t * R P t * (ΛP P).d π t ∂(ΛP P).ν π) atTop (𝓝 L) := by
  obtain ⟨CF, hCF⟩ := hF.bounded_above_of_compact_support hFc
  set Bd : ℝ := max CF 0 * max B 0 + 1 with hBd
  have hBd0 : 0 < Bd := by positivity
  have hG : ∀ P t, ‖F t * R P t‖ ≤ Bd := by
    intro P t
    by_cases ht : t ∈ tsupport F
    · rw [norm_mul]
      have h1 : ‖F t‖ ≤ max CF 0 := (hCF t).trans (le_max_left _ _)
      have h2 : ‖R P t‖ ≤ max B 0 := (hB P t ht).trans (le_max_left _ _)
      have := mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      linarith
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, norm_zero]; exact hBd0.le
  have h1 : Tendsto (fun P => (∫ t, F t * R P t * (ΛP P).d π t ∂(ΛP P).ν π) - ∫ t, F t * R P t * Λ.d π t ∂Λ.ν π)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := htail (ε / (2 * Bd)) (by positivity)
    refine ⟨P₀, fun P hP => ?_⟩
    have hm : Measurable (fun t => F t * R P t / (Bd : ℂ)) := ((hF.mul (hRc P)).div_const _).measurable
    have hb : ∀ t, ‖F t * R P t / (Bd : ℂ)‖ ≤ 1 := by
      intro t
      rw [norm_div, Complex.norm_of_nonneg hBd0.le, div_le_one hBd0]
      exact hG P t
    have e := hP₀ P hP _ hm hb
    have q : ∀ Λ₀ : ConfigurationMeasure k, ∫ t, F t * R P t / (Bd : ℂ) * Λ₀.d π t ∂Λ₀.ν π =
        (∫ t, F t * R P t * Λ₀.d π t ∂Λ₀.ν π) / (Bd : ℂ) := by
      intro Λ₀
      rw [← integral_div]; congr 1; funext t; ring
    rw [q, q, ← sub_div, norm_div, Complex.norm_of_nonneg hBd0.le, div_le_iff₀ hBd0] at e
    rw [dist_zero_right]
    calc _ ≤ ε / (2 * Bd) * Bd := e
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have := h1.add hconv
  simp only [sub_add_cancel, zero_add] at this
  exact this

theorem chain_limit_over_places {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (Mv : LocalMeanFamily T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n)
    (hloc : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Mv v E = Mv v E')
    (hHloc : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → HasLocalMean T g n r M v E → HasLocalMean T g n r M v E')
    (hL : SinglePlaceFactorComparison (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Mv)
    (hok : ∀ i μ, IsSupportedOffS T Tw n gc μ → (Ds i μ).IsAdmissibleLocalData₂)
    (hN : LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) Mv Ds)
    (hE : TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds)
    (hTl : TruncatedMeasuresConverge₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds)
    (hTr : TrivialSliceIndependentOfData (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds)
    (hU : TruncatedMeasureUnique₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r)) :
    L7B (T := T) (gc := gc) (g := g) (R := R) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) := by
  unfold L7B
  intro i i' μ μ' Λ Λ' hμ hμ' hΛ hΛ' c F hF hFc
  unfold SinglePlaceFactorComparison at hL
  unfold LocalMeanProductLimit₂ at hN
  obtain ⟨hHM, A, hA0, hAc, hconv⟩ := hN
  unfold TruncatedMeasuresExist at hE
  unfold TruncatedMeasuresConverge₂ at hTl
  unfold TrivialSliceIndependentOfData at hTr
  unfold TruncatedMeasureUnique₂ at hU
  let Good : (places k).V → FiniteLocalData g n → Prop := fun v E => HasLocalMean T g n r M v E ∧ ∀ c', Continuous (Mv v E c')
  have hLocalGLSubgroup : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Good v E → Good v E' := by
    intro v E E' h hg
    refine ⟨hHloc v E E' h hg.1, fun c' => ?_⟩
    rw [← hloc v E E' h]; exact hg.2 c'
  have exD : ∀ (i₀ : ArtinGalois.PW.Fam Tw) μ₀, IsSupportedOffS T Tw n gc μ₀ → ∀ P, ∃ Λ₁ : ConfigurationMeasure k,
      IsLamP g _ r (S.Φa * (Ds i₀ μ₀).Φ) M P Λ₁ := by
    intro i₀ μ₀ h₀ P
    obtain ⟨Λ₁, h⟩ := hE i₀ μ₀ i₀ μ₀ h₀ h₀ P P
    rw [mix_self] at h
    exact ⟨Λ₁, h⟩
  choose ΛP hΛP using exD i μ hμ
  choose ΛP' hΛP' using exD i' μ' hμ'
  let P₁ : Finset (places k).V := (W0 T Tw n gc).S ∪ μ.support.image (fun p => pl p) ∪ μ'.support.image (fun p => pl p)
  have hfin : ∀ P : Finset (places k).V, P₁ ⊆ P →
      ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i' μ') c t) / A P c t) * (ΛP P).d c.2.1 t ∂(ΛP P).ν c.2.1 =
        ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t) * (ΛP' P).d c.2.1 t ∂(ΛP' P).ν c.2.1 := by
    intro P hP
    have hS1 : ∀ v ∈ (W0 T Tw n gc).S, v ∈ P := fun v hv => hP (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
    have hS2 : ∀ p ∈ μ.support, pl p ∈ P := fun p hp => hP (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    have hS3 : ∀ p ∈ μ'.support, pl p ∈ P := fun p hp => hP (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    have e := fin_id c.2.1 (fun E Λ₁ => IsLamP g _ r (S.Φa * E.Φ) M P Λ₁) (fun v E => Mv v E c) P (Ds i μ) (Ds i' μ') Good
      (fun v E E' h => congrFun (hloc v E E' h) c) hLocalGLSubgroup (fun v => hHM i μ hμ v) (fun v => hHM i' μ' hμ' v)
      (fun v => (hHM i μ hμ v).2 c) (fun v => (hHM i' μ' hμ' v).2 c)
      (fun v E E' hv hE' hE'' hat hg hg' Λ₁ Λ₂ h1 h2 G hG hGc =>
        hL P v E E' hv hE' hE'' hat hg.1 hg'.1 (fun c' => ⟨hg.2 c', hg'.2 c'⟩) Λ₁ Λ₂ h1 h2 c G hG hGc)
      (fun Λ₁ Λ₂ h1 h2 G hG hGb => hU (Ds i μ).Φ P Λ₁ Λ₂ h1 h2 c G hG hGb)
      (fun Λ₁ Λ₂ h1 h2 G hG hGb => hTr i μ i' μ' hμ hμ' P hS1 hS2 hS3 Λ₁ Λ₂ h1 h2 c G hG hGb)
      (fun Q => hE i μ i' μ' hμ hμ' Q P) (hok i μ hμ) (hok i' μ' hμ') (ΛP P) (hΛP P) (ΛP' P) (hΛP' P)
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

section data
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mvC_eq_of_agree_at (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V)
    (D D' : FiniteLocalData g n) (hA : D.AgreeAtPlace₂ D' v) : MvC T g n r M v D = MvC T g n r M v D' := by
  funext c t
  unfold MvC
  by_cases h : (places k).split v
  · rw [dif_pos h, dif_pos h]
    have e1 : D.Φs v h = D'.Φs v h := hA.1 h
    rw [e1]
  · rw [dif_neg h, dif_neg h]
    have e1 : D.Φi v h = D'.Φi v h := hA.2 h
    rw [e1]

theorem hasM_of_agree_at (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V)
    (D D' : FiniteLocalData g n) (hA : D.AgreeAtPlace₂ D' v) (hD : HasLocalMean T g n r M v D) : HasLocalMean T g n r M v D' := by
  have e1 : D.Φs v = D'.Φs v := funext hA.1
  have e2 : D.Φi v = D'.Φi v := funext hA.2
  unfold HasLocalMean at *
  rw [← e1, ← e2]
  exact hD

set_option maxHeartbeats 800000 in
theorem datum_admissible_and_testFunction_eq {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}
    (S : Sys T Tw n gc g κ O) (hSU : HasUniformLocalData S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (h : IsSupportedOffS T Tw n gc μ) :
    (DsT S i μ).IsAdmissibleLocalData₂ ∧ ∀ s, g.InAdelicSymmetricSpace s → S.Φf i μ s = (DsT S i μ).Φ s := by
  obtain ⟨Φs, Φi, f, h1, h2, h3⟩ := hSU i μ h
  unfold DsT
  split
  next hh =>
    obtain ⟨f', -, -, q⟩ := hh.choose_spec
    obtain ⟨q1, q2, q3, q4⟩ := q
    refine ⟨⟨q2, fun v hv => ?_, fun v hv => ?_⟩, q1⟩
    · obtain ⟨ω, E, hT, hUn, _⟩ := q3 v hv
      exact ⟨ω, E, hT, hUn⟩
    · obtain ⟨ω, E, hT, hUn, _⟩ := q4 v hv
      exact ⟨ω, E, hT, hUn⟩
  next hh => exact absurd ⟨⟨Φs, Φi⟩, f, h1, h2, h3⟩ hh
end data
end ArtinGaloisProofs.a12_l7n
