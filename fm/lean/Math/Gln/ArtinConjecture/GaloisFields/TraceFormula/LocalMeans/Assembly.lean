import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.LocalUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit

section gen
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def LocalMeanValueData (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ)
    (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  ∃ (Ap : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (e : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Ap v c t ≠ 0) ∧ (∀ v c, Continuous (Ap v c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → (∀ v c, Continuous (e i μ v c)) ∧
      (∀ v, (∀ h ω, (g.Qs v h).Test ω ((Ds i μ).Φs v h) → IsUnitaryCharacter₂ ω) ∧ ∀ h ω, (g.Qi v h).Test ω ((Ds i μ).Φi v h) → IsUnitaryCharacter₂ ω) ∧
      (∀ v c t, (∀ h, SplitMeanContinuesTo T g n r M v (Ds i μ) h c t (Ap v c t * e i μ v c t)) ∧
        ∀ h, InertMeanContinuesTo T g n r M v (Ds i μ) h c t (Ap v c t * e i μ v c t)) ∧
      ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P : Finset (places k).V, ∀ t ∈ Kc,
          ‖∏ v ∈ P, e i μ v c t‖ ≤ B) ∧
        ∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc →
          TendstoUniformlyOn (fun (P : Finset (places k).V) t => ∏ v ∈ P, e i μ v c t) (E7 T Tw n gc R M i μ c)
            Filter.atTop Kc

theorem normA_ofMeanValues (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx) (hPG : ParGen)
    (hGP : GamPar) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ)
    (Tw : Tower2 k) (M : ℝ) (r : ℕ) (hr0 : 0 < r) (hrn : 2 * r < 2 * n + 1) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n)
    (hN : LocalMeanValueData T gc g R n Tw M r Ds) :
    LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) Ds := by
  obtain ⟨Ap, e, hAp0, hApc, hF⟩ := hN
  have hφ : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v c t m,
      (∀ h, IsSplitLocalMean T g n r M v (Ds i μ) h c t m ↔ m = Ap v c t * e i μ v c t) ∧
        ∀ h, IsInertLocalMean T g n r M v (Ds i μ) h c t m ↔ m = Ap v c t * e i μ v c t := fun i μ hμ v c t m =>
    ⟨fun h => isSplitLocalMean_iff_eq_of_localValue hLU hLo hLB hLam hPG hGP T g n r hr0 hrn M v _ h (((hF i μ hμ).2.1 v).1 h) c t _
        (((hF i μ hμ).2.2.1 v c t).1 h) m,
     fun h => isInertLocalMean_iff_eq_of_localValue hLU hLo hLB hLam hPG hGP T g n r hr0 hrn M v _ h (((hF i μ hμ).2.1 v).2 h) c t _
        (((hF i μ hμ).2.2.1 v c t).2 h) m⟩
  refine normA_ofD T gc g R n Tw M r Ds (fun i μ hμ v => ⟨fun c t => Ap v c t * e i μ v c t,
    fun c => (hApc v c).mul ((hF i μ hμ).1 v c), fun c t m => hφ i μ hμ v c t m⟩) ⟨Ap, e, hAp0, hApc, fun i μ hμ => ?_⟩
  refine ⟨fun v c t => ?_, (hF i μ hμ).2.2.2⟩
  exact localMean_eq_of_iff T g n r M v _ (fun c t => Ap v c t * e i μ v c t) (fun c t m => hφ i μ hμ v c t m) c t
end gen

def LocalMeanValueSystem : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r =>
  LocalMeanValueData T gc g R n Tw M r (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S)

theorem norm9_ofMeanValues (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx)
    (hPG : ParGen) (hGP : GamPar) (h : LocalMeanValueSystem) : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMeanProductLimit := by
  intro k _ _ k' L K _ _ hS T gc hk g R
  obtain ⟨n0, H⟩ := h k k' L K hS T gc hk g R
  refine ⟨max n0 (R + 1), fun n hn O => ?_⟩
  obtain ⟨M1, H⟩ := H n (le_of_max_le_left hn) O
  refine ⟨M1, fun M0 hM0 => ?_⟩
  obtain ⟨κ0, H⟩ := H M0 hM0
  have hnR : R + 1 ≤ n := le_of_max_le_right hn
  exact ⟨κ0, fun κ hκ Tw hTw S M hSU hM hM' r hr => by
    have hr' := Finset.mem_Icc.mp hr
    exact normA_ofMeanValues hLU hLo hLB hLam hPG hGP T gc g R n Tw M r (by omega) (by omega) _
      (H κ hκ Tw hTw S M hSU hM hM' r hr)⟩

theorem xNorm11_ofMeanValues (hLU : LocUniq') (hLam : LamEx) (hPG : ParGen) (hGP : GamPar) (h : NormalizationHypotheses LocalMeanValueSystem) :
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.MeanLimitOfUnitaryLocalIdentity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.MeanLimitOfUnitaryLocalIdentity
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  exact norm9_ofMeanValues hLU a5 a4 hLam hPG hGP (h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
end ArtinGaloisProofs.a12_l7n_norm7
