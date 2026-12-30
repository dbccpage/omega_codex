import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValuesStrip
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.HaarProbability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalValueIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem val_const {U V : Set ℂ} {G : ℂ → ℂ} {c : ℂ} (hU : IsOpen U) (hpc : IsPreconnected U)
    (hG : DifferentiableOn ℂ G U) (hV : IsOpen V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hVU : V ⊆ U)
    (hGV : ∀ u ∈ V, G u = c) {z : ℂ} (hz : z ∈ U) : G z = c := by
  have hA := hG.analyticOnNhd hU
  have hev : G =ᶠ[𝓝 z₀] fun _ => c := Filter.eventually_of_mem (hV.mem_nhds hz₀) hGV
  exact hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpc (hVU hz₀) hev hz

theorem isOpen_strip (ϑ : ℝ) : IsOpen {u : ℂ | |u.re| < ϑ / 8} :=
  isOpen_lt (continuous_abs.comp continuous_re) continuous_const

theorem isOpen_right (ϑ : ℝ) : IsOpen {u : ℂ | -ϑ / 8 < u.re} := isOpen_lt continuous_const continuous_re

theorem isOpen_left (ϑ : ℝ) : IsOpen {u : ℂ | u.re < ϑ / 8} := isOpen_lt continuous_re continuous_const

theorem zero_mem_strip {ϑ : ℝ} (hϑ : 0 < ϑ) : (0 : ℂ) ∈ {u : ℂ | |u.re| < ϑ / 8} := by
  simp only [Set.mem_ofPred_eq, zero_re, abs_zero]; linarith

theorem strip_sub_right (ϑ : ℝ) : {u : ℂ | |u.re| < ϑ / 8} ⊆ {u : ℂ | -ϑ / 8 < u.re} := fun u hu => by
  simp only [Set.mem_ofPred_eq] at *; linarith [neg_abs_le u.re]

theorem glue {I Eps GA GH : ℂ → ℂ} {UA : Set ℂ} {ϑ M : ℝ} (hϑ : 0 < ϑ) (hM : ϑ / 8 ≤ M)
    (hI : DifferentiableOn ℂ I {s : ℂ | s.re < ϑ / 8}) (hEps : Differentiable ℂ Eps)
    (hUA : IsOpen UA) (hpc : IsPreconnected UA) (hMU : (M : ℂ) ∈ UA) (hsub : UA ⊆ {u : ℂ | -ϑ / 8 < u.re})
    (hstrip : {u : ℂ | |u.re| < ϑ / 8} ⊆ UA) (hGA : DifferentiableOn ℂ GA UA)
    (hGH : DifferentiableOn ℂ GH {u : ℂ | -ϑ / 8 < u.re})
    (hid : ∀ u : ℂ, |u.re| < ϑ / 8 → I u = Eps u * GA u * GH u) :
    ContAt I M (Eps M * GA M * GH M) := by
  classical
  let G : ℂ → ℂ := fun s => if s.re < ϑ / 8 then I s else Eps s * GA s * GH s
  have hGe : ∀ s ∈ UA, G s = Eps s * GA s * GH s := by
    intro s hs
    by_cases h : s.re < ϑ / 8
    · have hs' := hsub hs
      simp only [Set.mem_ofPred_eq] at hs'
      simp only [G, if_pos h]
      exact hid s (abs_lt.2 ⟨by linarith, h⟩)
    · simp only [G, if_neg h]
  refine ⟨{s : ℂ | s.re < ϑ / 8} ∪ UA, G, (isOpen_left ϑ).union hUA, ?_, Or.inr hMU, ?_, ?_, ϑ / 8, ?_⟩
  · refine IsPreconnected.union 0 ?_ (hstrip (zero_mem_strip hϑ)) ?_ hpc
    · simp only [Set.mem_ofPred_eq, zero_re]; linarith
    · exact (convex_halfSpace_re_lt (ϑ / 8)).isPreconnected
  · intro s hs
    apply DifferentiableAt.differentiableWithinAt
    by_cases h : s.re < ϑ / 8
    · have hn : {s : ℂ | s.re < ϑ / 8} ∈ 𝓝 s := (isOpen_left ϑ).mem_nhds h
      have heq : G =ᶠ[𝓝 s] I := Filter.eventually_of_mem hn fun z hz => if_pos hz
      exact ((hI s h).differentiableAt hn).congr_of_eventuallyEq heq
    · have hsA : s ∈ UA := hs.resolve_left h
      have hn : UA ∈ 𝓝 s := hUA.mem_nhds hsA
      have heq : G =ᶠ[𝓝 s] fun z => Eps z * GA z * GH z := Filter.eventually_of_mem hn hGe
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      exact ((hEps s).mul ((hGA s hsA).differentiableAt hn)).mul
        ((hGH s (hsub hsA)).differentiableAt ((isOpen_right ϑ).mem_nhds (hsub hsA)))
  · have : ¬ ((M : ℂ).re < ϑ / 8) := by simp only [ofReal_re]; linarith
    simp only [G, if_neg this]
  · intro s hs
    exact ⟨Or.inl hs, (if_pos hs).symm⟩

theorem dz_eq_zero_of_mem_S₂ {B : Base} (W : TowerWithFamilies B) {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form)
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) {v : B.V} (hv : v ∈ W.S) (p : B.P) (hp : pl p = v) :
    ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π ρ z p = 0 := by
  simp [ArtinGalois.AutomorphicHeckeAnalysis.L6.dz, sh, TowerWithFamilies.dat, off, hp, hv, Finset.sum_apply]

theorem localExponentialFactor_eq_one_of_eq_zero {B : Base} (v : B.V) (a : B.P → ℂ) (ha : ∀ p, pl p = v → a p = 0) : LocalExponentialFactor v a = 1 := by
  have h0 : ∀ p : {p : B.P // pl p = v}, a p.1 = 0 := fun p => ha p.1 p.2
  simp [LocalExponentialFactor, h0]

theorem localValue_eq_one_of_eq_zero {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (ha : ∀ p, pl p = v → a p = 0)
    (g : W.K) : ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v a g = 1 := by
  have h0 : ∀ p : {p : B.P // pl p = v}, a p.1 = 0 := fun p => ha p.1 p.2
  simp [ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂, h0]

theorem avC_S {B : Base} (W : TowerWithFamilies B) {ϑ : ℝ} (hϑ : 0 < ϑ) (v : B.V) {m : ℕ} (π : Fin m → B.Form)
    (t : Fin m → ℝ) (M : ℝ) (hv : v ∈ W.S) (hex : ∃ U G, IsStripContinuation W ϑ v π t M U G) : AvC W ϑ v π t M = 1 := by
  unfold AvC
  rw [dif_pos hex]
  obtain ⟨hU, hpc, hM, -, hstrip, hG, hGA⟩ := hex.choose_spec.choose_spec
  refine val_const hU hpc hG (isOpen_strip ϑ) (zero_mem_strip hϑ) hstrip (fun u hu => ?_) hM
  rw [hGA u hu]
  exact localExponentialFactor_eq_one_of_eq_zero v _ fun p hp => dz_eq_zero_of_mem_S₂ W _ _ _ hv p hp

theorem hvC_S {B : Base} (W : TowerWithFamilies B) [IsProbabilityMeasure W.μK] {ϑ : ℝ} (hϑ : 0 < ϑ) (i : W.Fam) (v : B.V)
    (fv : grp W.n (B.split v) → ℂ) (hfv : fv = 1) {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) (M : ℝ)
    (hM : -ϑ / 8 < M) (hv : v ∈ W.S) : HvC W ϑ i v fv π t M = 1 := by
  have hint : ∀ u : ℂ, ∫ g, fv (g v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π (fun a => B.star (π a))
      ((fun a => u + t a * I), (fun a => -(u + t a * I)))) g ∂W.μK = 1 := by
    intro u
    have : ∀ g : W.K, fv (g v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π (fun a => B.star (π a))
        ((fun a => u + t a * I), (fun a => -(u + t a * I)))) g = 1 := by
      intro g
      rw [localValue_eq_one_of_eq_zero W i v _ (fun p hp => dz_eq_zero_of_mem_S₂ W _ _ _ hv p hp) g, hfv]
      simp
    exact (integral_congr_ae (Filter.Eventually.of_forall this)).trans (by simp)
  have hex : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -ϑ / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < ϑ / 8 →
      G u = ∫ g, fv (g v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π (fun a => B.star (π a))
        ((fun a => u + t a * I), (fun a => -(u + t a * I)))) g ∂W.μK :=
    ⟨fun _ => 1, differentiableOn_const _, fun u _ => (hint u).symm⟩
  unfold HvC
  rw [dif_pos hex]
  refine val_const (isOpen_right ϑ) (convex_halfSpace_re_gt _).isPreconnected hex.choose_spec.1 (isOpen_strip ϑ)
    (zero_mem_strip hϑ) (strip_sub_right ϑ) (fun u hu => by rw [hex.choose_spec.2 u hu, hint u]) ?_
  simp only [Set.mem_ofPred_eq, ofReal_re]; exact hM

end ArtinGaloisProofs.LocalValueIdentity
