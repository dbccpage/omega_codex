import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.Expansion
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_exp10
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport ArtinGaloisProofs.a12_l7n_exp7

theorem tail10 (hLB0 : LiftB) (hSI0 : LiftIntegralIndepOfPlaces) (hT : Tree) (hN : ArtinGalois.BaseChangeIntermediate.NearPar) (hTr : TrMeas) (hF : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (hXM : IsobaricDataBorel)
    (hC : ConjStd) (hSl : SliceN') (hSM : SMa') : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemTruncationsConverge := by
  have hLB := hLB0 hT hN hTr hF hXM hSM
  have hSI := hSI0 hT hN hTr hF hXM hSM
  intro k _ _ k' L K _ _ hS T gc hB g R
  refine ⟨R, fun n hn O => ?_⟩
  obtain ⟨O', M₁, hsl⟩ := hSl k g n hB
  have hj : ∀ r : ℕ, ∃ j : ℕ, 0 < r → ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ)
      (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).Unr Sg' → (g.Z r).InPoincareClosure Sg w → (g.Z r).InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      (g.Z r).Sob j B w → (g.Z r).IsWhittakerSpectralMeasure Sg w ν d → (g.Z r).IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k)
      (F : (Fin m → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
        ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν' := by
    intro r
    by_cases h : 0 < r
    · obtain ⟨j, hj⟩ := hSI k r (g.Z r) h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose J hJ using hj
  refine ⟨max M₁ (∑ r ∈ Finset.range (R + 1), (J r : ℝ)), fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hsl M₀ (le_trans (le_max_left _ _) hM₀)
  refine ⟨κ₀, fun κ hκ' Tw hTw S M hW hM1 hM2 r hr => ?_⟩
  obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.1 hr
  have hr0 : 0 < r := hr1
  have hJM : (J r : ℝ) ≤ M := by
    have : (J r : ℝ) ≤ ∑ r ∈ Finset.range (R + 1), (J r : ℝ) :=
      Finset.single_le_sum (f := fun r => (J r : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (by omega))
    linarith [le_max_right M₁ (∑ r ∈ Finset.range (R + 1), (J r : ℝ))]
  obtain ⟨Csl, hCsl⟩ := hκ κ hκ' Tw.l S.Φa S.arch M hM1 hM2 (J r) hJM
  obtain ⟨CL, hCL⟩ := hLB k r
  obtain ⟨Cs, hCs⟩ := S.size
  intro i μ hμ Λ hΛ e he
  obtain ⟨Lv, -, hSize⟩ := hCs i μ hμ
  have hcpt : ∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') →
      S.Φf i μ s = S.Φf i μ s' := by
    intro s s' hs hs' hw
    rw [← datum_testFunction_eq_of_mem_symmetricSpace S hW i μ hμ s hs, ← datum_testFunction_eq_of_mem_symmetricSpace S hW i μ hμ s' hs']
    unfold FiniteLocalData.Φ; simp only [hw]
  have hsd := (hCsl (S.Φf i μ) _ Lv _ (le_max_left 1 _) hcpt (size_mono hSize (le_max_right 1 _)) r
    (Finset.mem_Icc.2 ⟨hr1, by omega⟩)).1
  obtain ⟨Sg, ν, d, hsl0, hmass, hsum⟩ := hΛ
  have hfs : Summable (fun t => (ν t Set.univ).toReal) := ENNReal.summable_toReal hmass.ne
  have hCL0 : 0 ≤ max CL 0 := le_max_right _ _
  have hev := (tendsto_tsum_compl_atTop_zero (fun t => (ν t Set.univ).toReal)).eventually
    (gt_mem_nhds (show (0:ℝ) < e / (max CL 0 + 1) by positivity))
  obtain ⟨T₀, hT₀⟩ := hev.exists
  refine ⟨T₀.biUnion (fun t => t.support), fun P hP Λ₁ hΛ₁ c G hG hG1 => ?_⟩
  obtain ⟨Sg₁, ν₁, d₁, hsl1, -, hsum1⟩ := hΛ₁
  have hA := hsum c.1 c.2.1 c.2.2 G hG ⟨1, hG1⟩
  have hA₁ := hsum1 c.1 c.2.1 c.2.2 G hG ⟨1, hG1⟩
  have hsleq : ∀ t, slice g _ r (S.Φa * (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φ) M t = slice g _ r (S.Φ i μ) M t := fun t =>
    slice_congr g hC (by omega) (fun s hs => by
      show S.Φa s * (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φ s = S.Φa s * S.Φf i μ s
      rw [datum_testFunction_eq_of_mem_symmetricSpace S hW i μ hμ s hs]) M t
  have heq : ∀ t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P},
      ∫ x, lift (Sg₁ t.1) c.2.1 G x * d₁ t.1 x ∂ν₁ t.1 = ∫ x, lift (Sg t.1) c.2.1 G x * d t.1 x ∂ν t.1 := by
    intro t
    have h1 := hsl0 t.1
    have h2 := hsl1 t.1
    rw [hsleq] at h2
    refine (slice_eq (g.Z r) (J r) (hJ r hr0) _ ?_ (Sg t.1) (Sg₁ t.1) (ν t.1) (ν₁ t.1) (d t.1) (d₁ t.1) h1 h2
      c.1 c.2.1 G hG ⟨1, hG1⟩).symm
    by_cases h0 : slice g _ r (S.Φ i μ) M t.1 = 0
    · left; rw [h0, P_zero]
    · right
      obtain ⟨-, L', Sg', hL', -, -, -, hLev, hSob⟩ := hsd t.1 h0
      exact ⟨L', _, hL', hLev, hSob⟩
  have hb : ∀ t, ‖∫ x, lift (Sg t) c.2.1 G x * d t x ∂ν t‖ ≤ max CL 0 * (ν t Set.univ).toReal := by
    intro t
    obtain ⟨-, -, hSM⟩ := hsl0 t
    have := hSM.1
    have := norm_integral_le_of_norm_le_const (μ := ν t) (C := max CL 0)
      (f := fun x => lift (Sg t) c.2.1 G x * d t x) (by
        filter_upwards [hSM.2.2.2.1] with x hx
        obtain ⟨S', hX⟩ := hx
        rw [norm_mul]
        calc ‖lift (Sg t) c.2.1 G x‖ * ‖d t x‖ ≤ max CL 0 * 1 :=
              mul_le_mul ((hCL (Sg t) c.1 c.2.1 S' x (Nat.lt_succ_iff.1 c.1.isLt) hX G hG1).trans (le_max_left _ _))
                (hSM.2.2.1 x) (norm_nonneg _) hCL0
          _ = max CL 0 := mul_one _)
    simpa [Measure.real] using this
  have hA₁' : HasSum (fun t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P} =>
      ∫ x, lift (Sg t.1) c.2.1 G x * d t.1 x ∂ν t.1) (∫ t, G t * Λ₁.d c.2.1 t ∂Λ₁.ν c.2.1) := by
    rw [← funext heq]; exact hA₁
  have key := tail_abs (fun t => ∫ x, lift (Sg t) c.2.1 G x * d t x ∂ν t) (fun t => (ν t Set.univ).toReal) (max CL 0)
    hCL0 (fun t => ENNReal.toReal_nonneg) hfs hb T₀ (fun t => ∀ v ∈ t.support, v ∈ P)
    (fun t ht v hv => hP (Finset.mem_biUnion.2 ⟨t, ht, hv⟩)) hA hA₁'
  have hT : ∑' t : {t // t ∉ T₀}, (ν t.1 Set.univ).toReal < e / (max CL 0 + 1) := hT₀
  calc _ ≤ max CL 0 * ∑' t : {t // t ∉ T₀}, (ν t.1 Set.univ).toReal := key
    _ ≤ max CL 0 * (e / (max CL 0 + 1)) := mul_le_mul_of_nonneg_left hT.le hCL0
    _ ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
end ArtinGaloisProofs.a12_exp10
