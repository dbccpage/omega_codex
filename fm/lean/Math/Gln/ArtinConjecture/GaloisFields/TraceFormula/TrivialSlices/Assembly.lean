import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.SliceAgreement
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.SobolevZero
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L10

theorem trivialSlices_of_inputs (hSg : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces) (hFO : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (hXM : IsobaricDataBorel) (hTr : Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar)
    (hSl : SliceN') (uniformSliceProperty : SMa') (hTM : TrMeas) (hC : ConjStd) (hMix : MixSize) : StandardSystemTruncationsAgree := by
  intro k _ _ k' L K _ _ hS T gc hBF g R
  obtain ⟨n₁, hn₁⟩ := hMix k k' L K hS T gc hBF g R
  have hSg' := hSg hTr hNP hTM hFO hXM uniformSliceProperty k
  let jf : ℕ → ℕ := fun r => if h : 0 < r then (hSg' r (g.Z r) h).choose else 0
  let J : ℕ := (Finset.range (R + 1)).sup jf
  refine ⟨max n₁ R, fun n hn O => ?_⟩
  obtain ⟨M₂, hM₂⟩ := hn₁ n (le_trans (le_max_left _ _) hn) O
  obtain ⟨O', M₃, hM₃⟩ := hSl k g n hBF
  refine ⟨max (max M₂ M₃) J, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₁, hκ₁⟩ := hM₂ M₀ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀)
  obtain ⟨κ₂, hκ₂⟩ := hM₃ M₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀)
  refine ⟨max κ₁ κ₂, fun κ hκ Tw hN S M hW hM0 hM2 r hr => ?_⟩
  intro i μ i' μ' hμ hμ' P Q Λ Λ' c F hF hB
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
  have hr0 : 0 < r := hr1
  have hrn' : r ≤ n := le_trans hrR (le_trans (le_max_right _ _) hn)
  obtain ⟨B, Lv, y, hB1, hSize⟩ := hκ₁ κ (le_trans (le_max_left _ _) hκ) Tw hN S M hW hM0 hM2 r hr i μ i' μ' hμ hμ' P
  have hjr : jf r ≤ J := Finset.le_sup (f := jf) (Finset.mem_range.2 (Nat.lt_succ_of_le hrR))
  have hjM : (jf r : ℝ) ≤ M := by
    have h1 : (J : ℝ) ≤ M₀ := le_trans (le_max_right _ _) hM₀
    have h2 : (jf r : ℝ) ≤ J := by exact_mod_cast hjr
    linarith
  obtain ⟨C, hC'⟩ := hκ₂ κ (le_trans (le_max_right _ _) hκ) Tw.l S.Φa S.arch M hM0 hM2 (jf r) hjM
  have hinv : ∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') →
      (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ s = (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ s' := by
    intro s s' _ _ h
    simp only [FiniteLocalData.Φ, h]
  have hrn : r ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hr1, hrn'⟩
  have hsl := (hC' _ B Lv y hB1 hinv hSize r hrn).1
  have hspec := (hSg' r (g.Z r) hr0).choose_spec
  have hjf : jf r = (hSg' r (g.Z r) hr0).choose := dif_pos hr0
  have slc : ∀ (t : ValuationSlice k) (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M t)) ν d →
      (g.Z r).Unr Sg' → (g.Z r).InPoincareClosure Sg' ((g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg' ((g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M t)) ν' d' →
      ∀ (m : ℕ) (π : Fin m → Form k) (F' : (Fin m → ℝ) → ℂ), Measurable F' → (∃ B, ∀ t, ‖F' t‖ ≤ B) →
        ∫ x, lift Sg π F' x * d x ∂ν = ∫ x, lift Sg' π F' x * d' x ∂ν' := by
    intro t Sg Sg' ν ν' d d' u1 i1 s1 u2 i2 s2 m π F' hF' hB'
    by_cases h0 : slice g _ r (S.Φa * (FiniteLocalData.mix P (DsW S i' μ') (DsW S i μ)).Φ) M t = 0
    · rw [h0, P_zero] at i1 i2 s1 s2
      exact hspec _ _ _ 1 0 _ _ _ _ u1 u2 i1 i2 one_pos lev_zero le_rfl (sobolev_zero₂ _ _) s1 s2 m π F' hF' hB'
    · obtain ⟨-, L', Sg0, hL', -, -, -, hLev, hSob⟩ := hsl t h0
      rw [hjf] at hSob
      exact hspec _ _ _ L' _ _ _ _ _ u1 u2 i1 i2 hL' hLev (le_max_right _ _) (sobolev_max_zero₂ _ hSob) s1 s2 m π F' hF' hB'
  refine ⟨fun hΛ hΛ' => ?_, fun hE hsμ hsμ' hΛ hΛ' => ?_⟩
  · refine truncatedMeasure_eq_of_slice_eq g _ r _ _ M Q Λ Λ' hΛ hΛ' ?_ c.1 c.2.1 c.2.2 F hF hB
    intro Sg Sg' ν ν' d d' h1 h1' m π F' hF' hB' t
    obtain ⟨u1, i1, s1⟩ := h1 t.1
    obtain ⟨u2, i2, s2⟩ := h1' t.1
    exact slc t.1 _ _ _ _ _ _ u1 i1 s1 u2 i2 s2 m π F' hF' hB'
  · refine truncatedMeasure_eq_of_slice_eq g _ r _ _ M P Λ Λ' hΛ hΛ' ?_ c.1 c.2.1 c.2.2 F hF hB
    intro Sg Sg' ν ν' d d' h1 h1' m π F' hF' hB' t
    obtain ⟨u1, i1, s1⟩ := h1 t.1
    obtain ⟨u2, i2, s2⟩ := h1' t.1
    have e := slice_eq2 g hC S hW i i' μ μ' hμ hμ' P hE
      (fun p hp => hsμ p hp) (fun p hp => hsμ' p hp) r hrn' M t.1 t.2
    rw [← e] at i2 s2
    exact slc t.1 _ _ _ _ _ _ u1 i1 s1 u2 i2 s2 m π F' hF' hB'

end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
