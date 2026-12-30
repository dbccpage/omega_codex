import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.Assembly
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part13
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalIdentityProductLimit
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData ArtinGaloisProofs.a12_l7n_norm7

section proofs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem localMeanValueData_of_locIdB_of_prodLimB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (h1 : LocIdB T gc g R n O κ Tw S M r) (h2 : ProdLimB T gc g R n Tw M r) :
    LocalMeanValueData T gc g R n Tw M r (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S) := by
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

theorem localMeanValueSystem_of (h1 : LocId9) (h2 : ProdLim9) : LocalMeanValueSystem := by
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
    localMeanValueData_of_locIdB_of_prodLimB T gc g R n O κ Tw S M r (H1 κ (le_of_max_le_left hκ) Tw hTw S M hSU hM hM' r hr)
      (H2 κ (le_of_max_le_right hκ) Tw hTw S M hSU hM hM' r hr)⟩
end ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
