import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.SliceTail
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_exp10
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport ArtinGaloisProofs.a12_l7n_exp7

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem datum_testFunction_eq_of_mem_symmetricSpace (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) : (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φ s = S.Φf i μ s := by
  obtain ⟨-, E, hE⟩ := hW
  have hx : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S x := ⟨E, hE⟩
  have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S = hx.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.E0; rw [dif_pos hx]
  have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S = hx.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.T0; rw [dif_pos hx]
  have hex : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ D := by
    rw [h1, h2]; exact hx.choose_spec.2.2.2.2.2.2 i μ hμ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW
  rw [dif_pos hex]
  obtain ⟨f, -, -, hP, -⟩ := hex.choose_spec
  exact (hP.1 s hs).symm
end

theorem geometric_expansion_of_slices (hO : SliceSpectralMeasureExists) (hT : Tree) (hN : ArtinGalois.BaseChangeIntermediate.NearPar) (hTr : TrMeas) (hF : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (hXM : IsobaricDataBorel)
    (hSl : SliceN') (hSM : SMa') (hPsi : PsiLoc) (hMix : ArtinGalois.AutomorphicHeckeAnalysis.L10.MixSize) : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemTruncationsExist := by
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n₀, hmix⟩ := hMix k k' L K hS T gc hB g R
  refine ⟨max n₀ R, fun n hn O => ?_⟩
  obtain ⟨M₁m, hmix2⟩ := hmix n (le_trans (le_max_left _ _) hn) O
  obtain ⟨O', M₁s, hsl⟩ := hSl k g n hB
  have hsm : ∀ r : ℕ, ∃ (j : ℕ) (C : ℝ), 0 < r → ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → (g.Z r).Sob j B w →
      ∃ ν d, (g.Z r).IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (C * (L : ℝ) ^ C * B) := by
    intro r
    by_cases h : 0 < r
    · obtain ⟨j, C, hjc⟩ := hSM k r (g.Z r) h
      exact ⟨j, C, fun _ Sg w L B h1 h2 h3 h4 h5 h6 => (hjc Sg w L B h1 h2 h3 h4 h5 h6).1⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose J Cm hJC using hsm
  refine ⟨max (max M₁m M₁s) (∑ r ∈ Finset.range (R + 1), ((J r : ℝ) + |O'| * (|Cm r| + 2) + 1)), fun M₀ hM₀ => ?_⟩
  have hM₀m : M₁m ≤ M₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀
  have hM₀s : M₁s ≤ M₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀
  have hM₀b : ∑ r ∈ Finset.range (R + 1), ((J r : ℝ) + |O'| * (|Cm r| + 2) + 1) ≤ M₀ := le_trans (le_max_right _ _) hM₀
  obtain ⟨κm, hmix3⟩ := hmix2 M₀ hM₀m
  obtain ⟨κs, hsl2⟩ := hsl M₀ hM₀s
  refine ⟨max κm κs, fun κ hκ Tw hTw S M hW hM1 hM2 r hr => ?_⟩
  obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.1 hr
  have hr0 : 0 < r := hr1
  have hterm : (J r : ℝ) + |O'| * (|Cm r| + 2) + 1 ≤ ∑ r ∈ Finset.range (R + 1), ((J r : ℝ) + |O'| * (|Cm r| + 2) + 1) :=
    Finset.single_le_sum (f := fun r => ((J r : ℝ) + |O'| * (|Cm r| + 2) + 1)) (fun r _ => by positivity)
      (Finset.mem_range.2 (by omega))
  have hoc : 0 ≤ |O'| * (|Cm r| + 2) := by positivity
  have hJ0 : (0:ℝ) ≤ J r := Nat.cast_nonneg _
  have hJM : (J r : ℝ) ≤ M := by linarith
  have hsM : |O'| < M - |O'| * (|Cm r| + 1) := by nlinarith
  intro i μ i' μ' hμ hμ' P Q
  obtain ⟨B, Lv, y, hB1, hSize⟩ := hmix3 κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hW hM1 hM2 r hr i μ i' μ' hμ hμ' P
  obtain ⟨Csl, hCsl⟩ := hsl2 κ (le_trans (le_max_right _ _) hκ) Tw.l S.Φa S.arch M hM1 hM2 (J r) hJM
  have hcpt : ∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') →
      (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ s =
        (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ s' := by
    intro s s' _ _ hw; unfold FiniteLocalData.Φ; simp only [hw]
  have hsd := hCsl _ B Lv y hB1 hcpt hSize r (Finset.mem_Icc.2 ⟨hr1, by omega⟩)
  obtain ⟨-, S₀, hS₀⟩ := hPsi k r (g.Z r)
  have hdat : ∀ t : ValuationSlice k, ∃ (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (Dat k)) (d : Dat k → ℂ),
      ((g.Z r).Unr Sg ∧ (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t)) ∧
        (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t)) ν d) ∧
      (slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t = 0 → ν = 0) ∧
      (1 < t.Q → ν Set.univ ≤ ENNReal.ofReal ((|Cm r| * (max 1 |Csl|) ^ |Cm r| * |Csl| * |B| * (Lv : ℝ) ^ (|O'| * (|Cm r| + 1))) *
        t.Q ^ (-(M - |O'| * (|Cm r| + 1))))) := by
    intro t
    by_cases h0 : slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t = 0
    · refine ⟨S₀, 0, 0, ⟨hS₀ S₀ subset_rfl, ?_, ?_⟩, fun _ => rfl, fun _ => by simp⟩
      · rw [h0, P_zero]; exact inH_zero _ _
      · rw [h0, P_zero]; exact isWhittakerSpectralMeasure_zero _ _
    · obtain ⟨-, L', Sg', hL'0, hL'le, hU, hH, hLev, hSob⟩ := hsd.1 t h0
      obtain ⟨ν, d, hIs, hνle⟩ := hJC r hr0 Sg' _ L' _ hU hH hL'0 hLev (le_max_right _ 0) (sobolev_max_zero _ hSob)
      exact ⟨Sg', ν, d, ⟨hU, hH, hIs⟩, fun h => absurd h h0, fun hQ => hνle.trans (ENNReal.ofReal_le_ofReal
        (real_bound Csl B (Cm r) O' M t.Q Lv L' hSize.pos hL'0 hQ hL'le))⟩
  choose Sg ν d hd using hdat
  have hmass : ∑' t, ν t Set.univ < ⊤ := by
    refine sum_fin (fun t : ValuationSlice k => t.Q)
      {t | slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t ≠ 0}
      (fun t => ν t Set.univ) (fun t ht => ?_) (fun t => ?_) (max 1 |Csl| * (Lv : ℝ) ^ |O'|) |O'|
      (|Cm r| * (max 1 |Csl|) ^ |Cm r| * |Csl| * |B| * (Lv : ℝ) ^ (|O'| * (|Cm r| + 1))) (M - |O'| * (|Cm r| + 1))
      (abs_nonneg _) hsM (by positivity) (fun x hx => ⟨(hsd.2.1 x hx).1, count_bound _ _ _ _ Lv hSize.pos hx (hsd.2.1 x hx).2⟩)
      (fun t _ hQ => (hd t).2.2 hQ)
    · have h0 : slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t = 0 := by
        simpa using ht
      simp [(hd t).2.1 h0]
    · have := (hd t).1.2.2.1
      exact measure_ne_top _ _
  have hm : ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ Q}, ν t.1 Set.univ < ⊤ :=
    lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun t => ν t Set.univ)) hmass
  obtain ⟨Λ, hΛ⟩ := hO hT hN hTr hF hXM hSM k r (g.Z r) {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ Q} (fun t => Sg t.1)
    (fun t => (g.Z r).P (slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t.1))
    (fun t => ν t.1) (fun t => d t.1) hr0 (fun t => (hd t.1).1.2.2) hm
  exact ⟨Λ, Sg, ν, d, fun t => (hd t).1, hm, hΛ⟩
end ArtinGaloisProofs.a12_exp10
