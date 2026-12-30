import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.LineIdentity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PsiContinuation
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

section uniq
variable {m m' : ℕ}

lemma reg_convex (ϑ σ : ℝ) : Convex ℝ {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have h1 := abs_lt.1 (hx.1 i)
    have h2 := abs_lt.1 (hy.1 i)
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, add_re, Complex.real_smul, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [abs_lt]
    rcases eq_or_lt_of_le ha with h | h
    · subst h; constructor <;> linarith [h2.1, h2.2]
    · have t1 := mul_lt_mul_of_pos_left h1.1 h
      have t2 := mul_lt_mul_of_pos_left h1.2 h
      have t3 := mul_le_mul_of_nonneg_left h2.1.le hb
      have t4 := mul_le_mul_of_nonneg_left h2.2.le hb
      constructor <;> linarith
  · have h1 := hx.2 j
    have h2 := hy.2 j
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, add_re, Complex.real_smul, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with h | h
    · subst h; linarith
    · have t1 := mul_lt_mul_of_pos_left h1 h
      have t3 := mul_le_mul_of_nonneg_left h2.le hb
      linarith

lemma reg_open (ϑ σ : ℝ) : IsOpen {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} := by
  have h1 : IsOpen {z : (Fin m → ℂ) × (Fin m' → ℂ) | ∀ i, |(z.1 i).re - σ| < ϑ / 8} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {z : (Fin m → ℂ) × (Fin m' → ℂ) | ∀ j, -σ - ϑ / 8 < (z.2 j).re} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  exact h1.inter h2

lemma zero_on_convex (D V : Set ((Fin m → ℂ) × (Fin m' → ℂ))) (hD : IsOpen D) (hDc : Convex ℝ D)
    (F : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ) (hF : DifferentiableOn ℂ F D) (hV : IsOpen V) (hVD : V ⊆ D)
    (w : (Fin m → ℂ) × (Fin m' → ℂ)) (hw : w ∈ V) (hFV : ∀ v ∈ V, F v = 0) : ∀ z ∈ D, F z = 0 := by
  intro z hz
  set l : ℂ → (Fin m → ℂ) × (Fin m' → ℂ) := fun t => w + t • (z - w) with hl
  have hlc : Continuous l := by rw [hl]; fun_prop
  have hld : Differentiable ℂ l := by rw [hl]; fun_prop
  set S := l ⁻¹' D with hS
  have hSo : IsOpen S := hD.preimage hlc
  have hSc : Convex ℝ S := by
    intro t1 ht1 t2 ht2 a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have e : l (a • t1 + (1 - a) • t2) = a • l t1 + (1 - a) • l t2 := by
      simp only [hl]
      ext i <;> simp [Complex.real_smul] <;> ring
    show l (a • t1 + (1 - a) • t2) ∈ D
    rw [e]; exact hDc ht1 ht2 ha hb hab
  have h0 : (0 : ℂ) ∈ S := by show l 0 ∈ D; simp [hl]; exact hVD hw
  have h1 : (1 : ℂ) ∈ S := by show l 1 ∈ D; simp [hl]; exact hz
  have hf : AnalyticOnNhd ℂ (F ∘ l) S :=
    (hF.comp hld.differentiableOn (fun t ht => ht)).analyticOnNhd hSo
  have hev : (F ∘ l) =ᶠ[nhds 0] 0 := by
    have : l ⁻¹' V ∈ nhds (0 : ℂ) := (hV.preimage hlc).mem_nhds (by show l 0 ∈ V; simp [hl]; exact hw)
    filter_upwards [this] with t ht using hFV _ ht
  have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0 hev h1
  simpa [hl] using this

lemma reg_inter (ϑ σ σ' : ℝ) (hϑ : 0 < ϑ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (h : |σ - σ'| < ϑ / 4) :
    ((fun _ => (((σ + σ') / 2 : ℝ) : ℂ)), (fun _ => (0 : ℂ))) ∈
      {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} ∩ {z | Reg ϑ σ' z} := by
  have h' := abs_lt.1 h
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, ⟨fun i => ?_, fun j => ?_⟩⟩ <;> simp only [ofReal_re, zero_re]
  · rw [abs_lt]; constructor <;> linarith
  · linarith
  · rw [abs_lt]; constructor <;> linarith
  · linarith

lemma eq_zero_on_reg_of_eq_zero_on_reg_zero (ϑ : ℝ) (hϑ : 0 < ϑ) (F : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z}) (h0 : ∀ z, Reg ϑ 0 z → F z = 0) :
    ∀ σ ≥ (0 : ℝ), ∀ z, Reg ϑ σ z → F z = 0 := by
  have step : ∀ σ σ' : ℝ, 0 ≤ σ → 0 ≤ σ' → |σ - σ'| < ϑ / 4 → (∀ z, Reg ϑ σ z → F z = 0) →
      ∀ z, Reg ϑ σ' z → F z = 0 := by
    intro σ σ' hσ hσ' hd hz
    refine zero_on_convex _ ({z | Reg ϑ σ z} ∩ {z | Reg ϑ σ' z}) (reg_open ϑ σ') (reg_convex ϑ σ') F
      (hF.mono fun z hz => ⟨σ', hσ', hz⟩) ((reg_open ϑ σ).inter (reg_open ϑ σ')) Set.inter_subset_right _
      (reg_inter ϑ σ σ' hϑ hσ hσ' hd) (fun v hv => hz v hv.1)
  have hk : ∀ k : ℕ, ∀ z, Reg ϑ (k * (ϑ / 8)) z → F z = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      refine step _ _ (by positivity) (by positivity) ?_ ih
      rw [abs_lt]; push_cast; constructor <;> nlinarith
  intro σ hσ z hz
  set k := ⌊σ / (ϑ / 8)⌋₊ with hkdef
  have h1 : (k : ℝ) ≤ σ / (ϑ / 8) := Nat.floor_le (by positivity)
  have h2 : σ / (ϑ / 8) < k + 1 := Nat.lt_floor_add_one _
  have hϑ8 : 0 < ϑ / 8 := by positivity
  have e1 : (k : ℝ) * (ϑ / 8) ≤ σ := by rwa [le_div_iff₀ hϑ8] at h1
  have e2 : σ < (k + 1) * (ϑ / 8) := by rwa [div_lt_iff₀ hϑ8] at h2
  refine step _ σ (by positivity) hσ ?_ (hk k) z hz
  rw [abs_lt]; constructor <;> nlinarith
end uniq

lemma one_mem_len {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
  apply Submodule.subset_span
  refine ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]

theorem continuation_mean : CPMean := by
  intro A k _ _ k' L K _ _ hS T gc hk R
  obtain ⟨n₀, hL6⟩ := A.l6 k k' L K hS T gc hk R
  refine ⟨n₀, fun n hn Tw hN σ₀ => ?_⟩
  obtain ⟨O, hO⟩ := hL6 n hn
  obtain ⟨K₁, hK₁⟩ := hO Tw hN σ₀
  refine ⟨K₁ * (W0 T Tw n gc).integralLpNorm 2 1, fun i m m' π ρ hπ hρ => ?_⟩
  have h1m := one_mem_len (W0 T Tw n gc) i
  obtain ⟨g, hg, hgb⟩ := hK₁ i (1 : ℝ) le_rfl _ h1m m m' π ρ hπ hρ
  have hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i 1 π ρ G := ⟨g, hg⟩
  have hMG : ContinuedDifferenceMean T Tw n gc R i 1 π ρ = hex.choose := funext fun z => dif_pos hex
  have hth : 0 < th R := by unfold th; positivity
  have huniq : ∀ σ ≥ (0 : ℝ), ∀ z, Reg (th R) σ z → hex.choose z - g z = 0 :=
    eq_zero_on_reg_of_eq_zero_on_reg_zero (th R) hth (fun z => hex.choose z - g z) (hex.choose_spec.1.sub hg.1)
      (fun z hz => by rw [hex.choose_spec.2 z hz, hg.2 z hz, sub_self])
  rw [hMG]
  refine ⟨hex.choose_spec.1, fun σ z hσ hσ₀ hz => ?_⟩
  rw [sub_eq_zero.1 (huniq σ hσ z hz)]
  refine (hgb σ z hσ hσ₀ hz).trans (le_of_eq ?_)
  rw [Real.one_rpow, mul_one]

end ArtinGaloisProofs.PsiContinuation
