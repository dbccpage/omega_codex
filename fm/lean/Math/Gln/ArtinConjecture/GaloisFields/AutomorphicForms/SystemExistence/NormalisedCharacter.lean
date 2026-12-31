import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.MonomialAtPlace
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.NormalizingTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.CosetRepresentatives
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def TranslationNormalisesPsiAtSplit (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (h : (places k).split v) (t : RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  ∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : (g.Qs v h).x.K, ‖y‖ ≤ 1 → (g.Qs v h).D.ψ ((cpt (g.Qs v h).w t).val a a * ((cpt (g.Qs v h).w t).val b b)⁻¹ * y) = 1) ∧
    ∃ y : (g.Qs v h).x.K, ‖y‖ ≤ (g.Qs v h).x.q ∧
      (g.Qs v h).D.ψ ((cpt (g.Qs v h).w t).val a a * ((cpt (g.Qs v h).w t).val b b)⁻¹ * y) ≠ 1
def PsiNormalisedInert (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (h : ¬ (places k).split v) (t : RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  ∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : (g.Qi v h).x.K, ‖y‖ ≤ 1 → (g.Qi v h).Dx.ψ ((cpt (g.Qi v h).w t).val a a * ((cpt (g.Qi v h).w t).val b b)⁻¹ * y) = 1) ∧
    ∃ y : (g.Qi v h).x.K, ‖y‖ ≤ (g.Qi v h).x.q ∧
      (g.Qi v h).Dx.ψ ((cpt (g.Qi v h).w t).val a a * ((cpt (g.Qi v h).w t).val b b)⁻¹ * y) ≠ 1

def SplitLocalTestsPsiNormalised : Prop := LocalHypothesesOutsideS → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ O : ℕ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ v (h : (places k).split v), v ∉ (W0 T Tw n gc).S →
  ∃ (C : ℝ) (tv : RamanujanSelberg.G k (2 * n + 1)), (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
    (SplitAdditiveCharactersUnramified g.G (g.Qs v h) → C = 1 ∧ ∀ w, cpt w tv = 1) ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧
    (∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) → TranslationNormalisesPsiAtSplit g n v h t) ∧
    ∀ i, ∃ Φ : ((places k).P →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (SplitAdditiveCharactersUnramified g.G (g.Qs v h) → c = 1) ∧ ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ 0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val = c) ∧
          (Φ 0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
            cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
            cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
      ∀ μ, IsSupportedOffS T Tw n gc μ →
      ClS T Tw n gc g i v h (fOf T Tw n gc i μ v) (Φ μ) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φ μ (cpt (g.Qs v h).w s).val) v B a y ∧
        B ≤ C * (lenAt μ v : ℝ) ^ O ∧ ((places k).q v : ℝ) ^ a ≤ C * (lenAt μ v : ℝ) ^ O ∧ ∀ r, y r ≤ C * lenAt μ v) ∧
      (SplitAdditiveCharactersUnramified g.G (g.Qs v h) → lenAt μ v = 1 → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ μ (cpt (g.Qs v h).w s).val = 1) ∧
      (lenAt μ v = 1 → Φ μ = Φ 0) ∧
      (∀ r ≤ n, CornerInv n g (fun s => Φ 0 (cpt (g.Qs v h).w s).val) v r (if SplitAdditiveCharactersUnramified g.G (g.Qs v h) then 0 else ⌈C⌉₊)) ∧
      ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
          Φ 0 (cpt (g.Qs v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ 0 (cpt (g.Qs v h).w s).val) ∧
        ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
          (∀ j, ∀ p ∈ l j, p.1 ∈ above v) ∧
          (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
            ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
              ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v), ((∑ b, a (wOf p) b ^ ArtinGalois.AW.Places.deg p - ArtinGalois.AW.Places.mu p) / (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) ^ μ p) ∧
          ∀ s, g.InAdelicSymmetricSpace s → Φ μ (cpt (g.Qs v h).w s).val =
            ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ 0 (cpt (g.Qs v h).w (g.act s (x * t⁻¹))).val) t

def InertLocalTestsPsiNormalised : Prop := LocalHypothesesOutsideS → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ O : ℕ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ v (h : ¬ (places k).split v),
  ∃ (C : ℝ) (tv : RamanujanSelberg.G k (2 * n + 1)), (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
    (Unr g.G (g.Qi v h) → C = 1 ∧ ∀ w, cpt w tv = 1) ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧
    (∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) → PsiNormalisedInert g n v h t) ∧
    ∀ i, ∃ Φ : ((places k).P →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (Unr g.G (g.Qi v h) → c = 1) ∧ ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ 0 (cpt (g.Qi v h).w (g.act s t⁻¹)).val = c) ∧
          (Φ 0 (cpt (g.Qi v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
            cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
            cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
      ∀ μ, IsSupportedOffS T Tw n gc μ →
      ClI T Tw n gc g v h (fOf T Tw n gc i μ v) (Φ μ) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φ μ (cpt (g.Qi v h).w s).val) v B a y ∧
        B ≤ C * (lenAt μ v : ℝ) ^ O ∧ ((places k).q v : ℝ) ^ a ≤ C * (lenAt μ v : ℝ) ^ O ∧ ∀ r, y r ≤ C * lenAt μ v) ∧
      (Unr g.G (g.Qi v h) → lenAt μ v = 1 → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ μ (cpt (g.Qi v h).w s).val = 1) ∧
      (lenAt μ v = 1 → Φ μ = Φ 0) ∧
      (∀ r ≤ n, CornerInv n g (fun s => Φ 0 (cpt (g.Qi v h).w s).val) v r (if Unr g.G (g.Qi v h) then 0 else ⌈C⌉₊)) ∧
      ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
          Φ 0 (cpt (g.Qi v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ 0 (cpt (g.Qi v h).w s).val) ∧
        ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
          (∀ j, ∀ p ∈ l j, p.1 ∈ above v) ∧
          (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
            ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
              ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v), ((∑ b, a (wOf p) b ^ ArtinGalois.AW.Places.deg p - ArtinGalois.AW.Places.mu p) / (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) ^ μ p) ∧
          ∀ s, g.InAdelicSymmetricSpace s → Φ μ (cpt (g.Qi v h).w s).val =
            ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ 0 (cpt (g.Qi v h).w (g.act s (x * t⁻¹))).val) t

section oq
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
@[reducible] def LocalFamilyTranslationBounds (O₀ : ℕ) (Lf : LocFam Tw n g) (C : ℝ) (R : Finset (places k).V) (t : RamanujanSelberg.G k (2 * n + 1)) : Prop := (∀ w ∈ Tw.S, cpt w t = 1) ∧
    (∀ a b, (t.val a b).1 = if a = b then 1 else 0) ∧ t.val.IsDiag ∧ g.bar t = t ∧
    (∀ v, v ∉ R → ∀ w ∈ above v, cpt w t = 1) ∧
    (∀ i v, ¬ IsSplitPlaceOfS T Tw n gc v → ∃ c : ℂ, c ≠ 0 ∧ (v ∉ R → c = 1) ∧ ∀ s, g.InAdelicSymmetricSpace s →
      (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Lf.loc i 0 v (g.act s t⁻¹) = c) ∧
      (Lf.loc i 0 v (g.act s t⁻¹) ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧ cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ¬ IsSplitPlaceOfS T Tw n gc v →
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (Lf.loc i μ v) v B a y ∧
        B ≤ (if v ∈ R then C else 1) * (lenAt μ v : ℝ) ^ O₀ ∧
        ((places k).q v : ℝ) ^ a ≤ (if v ∈ R then C else 1) * (lenAt μ v : ℝ) ^ O₀ ∧
        ∀ r, y r ≤ (if v ∈ R then C else 1) * lenAt μ v) ∧
      (v ∉ R → lenAt μ v = 1 → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Lf.loc i μ v s = 1) ∧
      (lenAt μ v = 1 → Lf.loc i μ v = Lf.loc i 0 v) ∧
      (∀ r ≤ n, CornerInv n g (Lf.loc i 0 v) v r (if v ∈ R then ⌈C⌉₊ else 0)) ∧
      (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _, Lf.loc i 0 v (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)) = Lf.loc i 0 v s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
        (∀ j, ∀ p ∈ l j, p.1 ∈ above v) ∧
        (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
          ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
            ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v), ((∑ b, a (wOf p) b ^ ArtinGalois.AW.Places.deg p - ArtinGalois.AW.Places.mu p) / (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) ^ μ p) ∧
        ∀ s, g.InAdelicSymmetricSpace s → Lf.loc i μ v s =
          ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Lf.loc i 0 v (g.act s (x * t⁻¹))) t
@[reducible] def PsiAll (t : RamanujanSelberg.G k (2 * n + 1)) : Prop := ∀ v, v ∉ (W0 T Tw n gc).S →
  (∀ h : (places k).split v, TranslationNormalisesPsiAtSplit g n v h t) ∧ ∀ h : ¬ (places k).split v, PsiNormalisedInert g n v h t
@[reducible] def LocalFamilyPsiNormalised (O₀ : ℕ) (Lf : LocFam Tw n g) : Prop :=
  (∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v (h : (places k).split v), v ∉ (W0 T Tw n gc).S →
    ClS T Tw n gc g i v h (fOf T Tw n gc i μ v) (Lf.Φs i μ v h)) ∧ (∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v (h : ¬ (places k).split v), ClI T Tw n gc g v h (fOf T Tw n gc i μ v) (Lf.Φi i μ v h)) ∧ ∃ (C : ℝ) (R : Finset (places k).V) (t : RamanujanSelberg.G k (2 * n + 1)),
    LocalFamilyTranslationBounds T Tw n gc g O₀ Lf C R t ∧ PsiAll T Tw n gc g t
end oq

theorem localFamilyOffSplitPlaces_of_psiNormalised {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {O₀ : ℕ}
    {Lf : LocFam Tw n g} (h : LocalFamilyPsiNormalised T Tw n gc g O₀ Lf) : LocalFamilyOffSplitPlaces T Tw n gc g O₀ Lf :=
  ⟨h.1, h.2.1, by obtain ⟨C, R, t, hm, -⟩ := h.2.2; exact ⟨C, R, t, hm⟩⟩

def OutsideLocalTestsPsiNormalised : Prop := In → Tree → SatakeG → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic →
  ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n →
  ∃ O₀ : ℕ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ Lf : LocFam Tw n g, LocalFamilyPsiNormalised T Tw n gc g O₀ Lf

theorem hμ_spec (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (v : (places k).V) :
    IsProbabilityMeasure ((W0 T Tw n gc).hμ v) ∧ ((W0 T Tw n gc).hμ v).IsMulLeftInvariant := by
  have hex : ∃ μ : Measure (grp n ((places k).split v)), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant :=
    haarGrpP n _
  have e : (W0 T Tw n gc).hμ v = if h : ∃ μ : Measure (grp n ((places k).split v)),
      IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0 := rfl
  rw [e, dif_pos hex]
  exact hex.choose_spec

set_option maxHeartbeats 1000000 in
theorem splitLocalTestsPsiNormalised_of_comparison (hLS : LocalOutsideSplitNormalised) (hBS : ArtinGalois.AutomorphicHeckeAnalysis.ComparisonMaximalCompact.ComparisonOutsideSplitCompact) (hC : AdelicConjugationCompatible) (hCI : ConjugationOnAdelicComponents) : SplitLocalTestsPsiNormalised := by
  intro hP k _ _ k' L K _ _ hS T gc hB g n hn
  obtain ⟨hIn, hSubgroupTreeOfCharts, hSat, hLoc, hE1, hAs, hWU, hWS, -, -, -, -⟩ := hP
  obtain ⟨O, hO⟩ := hLS hLoc hSat hWU n hn
  refine ⟨O, fun Tw hN v h hvS => ?_⟩
  obtain ⟨hw, hND, hNDy, -⟩ := g.hs v h
  obtain ⟨hprob, hinv⟩ := hμ_spec T Tw n gc v
  obtain ⟨C, t₁, ht₁D, hunr, hψ, hζ⟩ :=
    hO _ _ g.G (g.Qs v h) hND hNDy ((places k).split v) h ((W0 T Tw n gc).hμ v) hprob hinv
  obtain ⟨ι, hlam, htbar, hstdB, hbr⟩ := hBS hC hCI k hB g n v h
  obtain ⟨tv, htv1, htv2, hc1, hc2, htvD, htvB, htv1'⟩ := htbar t₁ ht₁D
  have habove : ∀ w, w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v ↔ w = (g.Qs v h).w ∨ w = conjOf (g.Qs v h).w := by
    intro w; rw [hw]; exact mem_above
  have et : ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w t = cpt w tv) →
      cpt (g.Qs v h).w t = t₁ ∧ ι (cpt (conjOf (g.Qs v h).w) t) = t₁ := fun t ht =>
    ⟨by rw [ht _ ((habove _).mpr (Or.inl rfl)), hc1], by rw [ht _ ((habove _).mpr (Or.inr rfl)), hc2]⟩
  refine ⟨C, tv, htv1, htv2, fun hU => ⟨(hunr hU).1, htv1' (hunr hU).2⟩, htvD, htvB,
    fun t ht => by unfold TranslationNormalisesPsiAtSplit; rw [(et t ht).1]; exact hψ, fun i => ?_⟩
  obtain ⟨cst, Φ, hc0, hcU, ⟨ω₀, hω₀, -, hΦ0⟩, hΦ⟩ := hζ ((W0 T Tw n gc).ζ i v)
  refine ⟨fun μ => Φ (νOf μ v), ⟨cst, hc0, hcU, fun t ht s hs => ?_⟩, fun μ hμ => ?_⟩
  · simp only [νOf_zero]
    exact hstdB t t₁ cst (Φ 0) (et t ht).1 (et t ht).2 ω₀ hω₀ hΦ0 s hs
  · obtain ⟨⟨ω, E, hT, hU, hD, p, hpm, hmap, hp⟩, ⟨B, a, y, hPB, hB1, ha1, hy1⟩, hone, hcor, htinv, J, c, l, hsym, hhk⟩ :=
      hΦ (νOf μ v)
    have h0 := hΦ 0
    obtain ⟨-, -, -, hcor0, htinv0, -⟩ := h0
    obtain ⟨hPBb, hCorb, hOneb, hTb, hHkb⟩ := hbr tv (Φ 0) (Φ (νOf μ v))
    have hq := residueCard_splitPlace_eq₂ g v h
    simp only [νOf_zero]
    refine ⟨⟨ω, E, hT, hU, hD, ?_⟩, ⟨B, a, y, hPBb B a y hPB, ?_, ?_, fun r => ?_⟩, fun hUn hlen => ?_,
      fun hlen => by rw [νOf_eq_zero hlen], fun r hr => ?_, fun t ht => ?_⟩
    · rw [if_neg hvS]
      exact ⟨p, hpm, hmap, fun o => ⟨by rw [(hp o).1, fOf_eq], (hp o).2⟩⟩
    · rw [lenAt_eq, ← hq]; exact hB1
    · rw [lenAt_eq, ← hq]; exact ha1
    · rw [lenAt_eq, ← hq]; exact hy1 r
    · exact hOneb (hone hUn (νOf_eq_zero hlen))
    · exact hCorb r _ (hcor0 r hr)
    · have e1 : cpt (g.Qs v h).w t = t₁ := (et t ht).1
      have e2 : ι (cpt (conjOf (g.Qs v h).w) t) = t₁ := (et t ht).2
      obtain ⟨-, -, -, htb, -⟩ := hbr t (Φ 0) (Φ (νOf μ v))
      obtain ⟨-, -, -, -, hhkb⟩ := hbr t (Φ 0) (Φ (νOf μ v))
      refine ⟨htb (by rw [e1, e2]; exact htinv0), J, c, fun j => (l j).map (splitPlaceHeckeOperators (g.Qs v h).w ι), ?_, ?_,
        hhkb (by rw [e1, e2]; exact htinv0) J c l (by rw [e1, e2]; exact hhk)⟩
      · intro j q hq'
        obtain ⟨q0, -, rfl⟩ := List.mem_map.mp hq'
        rw [habove]
        unfold splitPlaceHeckeOperators
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · intro a' ha'
        have hs := hsym (a' (g.Qs v h).w) (a' (conjOf (g.Qs v h).w)) (ha' _) (ha' _)
        have hl : ∀ j, (((l j).map (splitPlaceHeckeOperators (g.Qs v h).w ι)).map fun q => sphericalHeckeEigenvalue₂ q.1 (a' q.1) q.2) =
            (l j).map fun q => sphericalHeckeEigenvalue₂ (g.Qs v h).w (if q.1 then a' (conjOf (g.Qs v h).w) else a' (g.Qs v h).w) q.2 := by
          intro j
          rw [List.map_map]
          refine List.map_congr_left (fun q _ => ?_)
          unfold splitPlaceHeckeOperators
          by_cases hq1 : q.1 = true
          · simp only [Function.comp_apply]
            rw [if_pos hq1, if_pos hq1]
            exact hlam _ _
          · simp only [Function.comp_apply]
            rw [if_neg hq1, if_neg hq1]
        simp only [hl, hs]
        rw [hw]
        exact symMono_eq μ v a'

theorem residueCard_inertPlace_eq₂ (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) : (g.Qi v h).x.q = (places k).q v := by
  have hw := (g.hi v h).1
  show Ideal.absNorm (g.Qi v h).w.asIdeal = Ideal.absNorm v.1.asIdeal
  rw [hw]

theorem conjOf_inert {v : (places k).V} (h : ¬ (places k).split v) : conjOf v.1 = v.1 := by
  by_contra hne; exact h hne

theorem locMono_inert (n : ℕ) {sp : Prop} (hsp : ¬ sp) (ζ : Circle) (ν : (Bool × ℕ+) →₀ ℕ) :
    locMono n sp ζ ν = locMono n sp 1 ν := by
  funext y
  unfold locMono xLoc
  simp only [if_neg hsp]

theorem νOf_side {μ : (places k).P →₀ ℕ} {v : (places k).V} (h : ¬ (places k).split v) :
    ∀ q ∈ (νOf μ v).support, q.1 = false := by
  intro q hq
  unfold νOf at hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  have hpv : ArtinGalois.AW.Places.pl p = v := by
    rw [Finsupp.support_filter] at hp
    exact (Finset.mem_filter.mp hp).2
  by_contra hne
  have ht : p.1.2.1 = true := by simpa using hne
  exact h (hpv ▸ p.2 ht)

set_option maxHeartbeats 1000000 in
theorem inertLocalTestsPsiNormalised_of_local (hLI : LocalOutsideInertNormalised) (hBI : AdelicOfLocalInertOutsideS) (hC : AdelicConjugationCompatible) (hCI : ConjugationOnAdelicComponents) : InertLocalTestsPsiNormalised := by
  intro hP k _ _ k' L K _ _ hS T gc hB g n hn
  obtain ⟨hIn, hSubgroupTreeOfCharts, hSat, hLoc, hE1, hAs, hWU, hWS, -, -, -, -⟩ := hP
  obtain ⟨O, hO⟩ := hLI hLoc hSat hWS n hn
  refine ⟨O, fun Tw hN v h => ?_⟩
  obtain ⟨hw, hND, hNDy, -⟩ := g.hi v h
  obtain ⟨hprob, hinv⟩ := hμ_spec T Tw n gc v
  obtain ⟨C, t₁, cst, Φ, ht₁D, ht₁σ, hc0, hunr, hψ, hΦ0, hΦ⟩ :=
    hO _ _ g.G (g.Qi v h) hND hNDy ((places k).split v) h ((W0 T Tw n gc).hμ v) hprob hinv
  obtain ⟨htbar, hstdB, hbr⟩ := hBI hC hCI k hB g n v h
  obtain ⟨tv, htv1, htv2, hc1, htvD, htvB, htv1'⟩ := htbar t₁ ht₁D ht₁σ
  have habove : ∀ w, w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v ↔ w = (g.Qi v h).w := by
    intro w; rw [hw, mem_above, conjOf_inert h, or_self]
  have et : ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w t = cpt w tv) →
      cpt (g.Qi v h).w t = t₁ := fun t ht => by rw [ht _ ((habove _).mpr rfl), hc1]
  refine ⟨C, tv, htv1, htv2, fun hU => ⟨(hunr hU).1, htv1' (hunr hU).2.1⟩, htvD, htvB,
    fun t ht => by unfold PsiNormalisedInert; rw [et t ht]; exact hψ, fun i => ?_⟩
  refine ⟨fun μ => Φ (νOf μ v), ⟨cst, hc0, fun hU => (hunr hU).2.2, fun t ht s hs => ?_⟩, fun μ hμ => ?_⟩
  · simp only [νOf_zero]
    exact hstdB t t₁ cst (Φ 0) (et t ht) hΦ0 s hs
  · obtain ⟨⟨ω, E, hT, hU, p, hpm, hmap, hp⟩, ⟨B, a, y, hPB, hB1, ha1, hy1⟩, hone, hcor, htinv, J, c, l, hsym, hhk⟩ :=
      hΦ (νOf μ v) (νOf_side h)
    obtain ⟨-, -, -, hcor0, htinv0, -⟩ := hΦ 0 (by simp)
    have hq := residueCard_inertPlace_eq₂ g v h
    simp only [νOf_zero]
    refine ⟨⟨ω, E, hT, hU, p, hpm, hmap, fun o => ⟨by rw [(hp o).1, fOf_eq, locMono_inert n h ((W0 T Tw n gc).ζ i v)], (hp o).2⟩⟩,
      ⟨B, a, y, (hbr tv (Φ 0) (Φ (νOf μ v))).1 B a y hPB, ?_, ?_, fun r => ?_⟩, fun hUn hlen => ?_,
      fun hlen => by rw [νOf_eq_zero hlen], fun r hr => ?_, fun t ht => ?_⟩
    · rw [lenAt_eq, ← hq]; exact hB1
    · rw [lenAt_eq, ← hq]; exact ha1
    · rw [lenAt_eq, ← hq]; exact hy1 r
    · exact (hbr tv (Φ 0) (Φ (νOf μ v))).2.2.1 (hone hUn (νOf_eq_zero hlen))
    · exact (hbr tv (Φ 0) (Φ (νOf μ v))).2.1 r _ (hcor0 r hr)
    · have e1 : cpt (g.Qi v h).w t = t₁ := et t ht
      obtain ⟨-, -, -, htb, hhkb⟩ := hbr t (Φ 0) (Φ (νOf μ v))
      refine ⟨htb (by rw [e1]; exact htinv0), J, c,
        fun j => (l j).map fun x => (⟨(g.Qi v h).w, x⟩ : Σ w' : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w'.adicCompletion k)),
        ?_, ?_, hhkb J c l (by rw [e1]; exact hhk)⟩
      · intro j q hq'
        obtain ⟨q0, -, rfl⟩ := List.mem_map.mp hq'
        exact (habove _).mpr rfl
      · intro a' ha'
        have hs := hsym (a' (g.Qi v h).w) (ha' _)
        have hl : ∀ j, (((l j).map fun x => (⟨(g.Qi v h).w, x⟩ : Σ w' : RamanujanSelberg.Pl k,
            GL (Fin (2 * n + 1)) (w'.adicCompletion k))).map fun q => sphericalHeckeEigenvalue₂ q.1 (a' q.1) q.2) =
            (l j).map fun x => sphericalHeckeEigenvalue₂ (g.Qi v h).w (a' (g.Qi v h).w) x := by
          intro j
          rw [List.map_map]
          rfl
        simp only [hl, hs]
        rw [hw]
        have := symMono_eq μ v a'
        rw [conjOf_inert h] at this
        exact this

end ArtinGaloisProofs.TestSystemExistence
