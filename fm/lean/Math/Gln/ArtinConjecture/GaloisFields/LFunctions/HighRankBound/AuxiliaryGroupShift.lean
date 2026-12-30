import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.OneLineBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
  {Y ρ Lk : ℝ} (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk) (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
  (hρ : 2 * x + W.ι i / 2 ≤ ρ)
include H hkc hLk hkb hρ

lemma shifted_group_regularity_and_bound {σ Kν σ₀ σ₁ : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hσ : |σ| ≤ x) (k : ℕ) (hσ0 : 0 < σ₀) (hσ1x : σ₁ ≤ x)
    {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre) (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i)
    (α : ℂ) (hα : 2 * x + W.ι i / 2 ≤ α.re) (hlen : (pre.length + 1 + k) * c.R ≤ P₀) :
    (∀ cf : List (Ptc B), rkL cf ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ₀ ≤ ξ.2.re ∧ ξ.2.re ≤ σ₁) →
      ‖auxAt W c i Y ρ σ k fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ ((α, cf) :: gs))‖ ≤
        BdI Km M P₀ nla nlo * (Kν * Lk) ^ k) ∧
    (∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ContinuousOn (fun s : Fin m → ℂ => auxAt W c i Y ρ σ k fun gs =>
          HighRankIntegrand W c i a₀ la lo u (pre ++ ((α, List.ofFn fun a => (π a, s a)) :: gs)))
        {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁}) ∧
    (∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ∀ t : Fin m → ℝ, DifferentiableOn ℂ (fun w : ℂ => auxAt W c i Y ρ σ k fun gs =>
          HighRankIntegrand W c i a₀ la lo u (pre ++ ((α, List.ofFn fun a => (π a, w + t a * I)) :: gs)))
        {w | σ₀ < w.re ∧ w.re < σ₁}) := by
  have hx := H.hx
  refine ⟨fun cf hr hcf => ?_, fun m π hπ hr => ?_, fun m π hπ hr t => ?_⟩
  · have hm : cf.length ≤ c.R := (length_le_listRank fun ξ _ => X.rk1 ξ.1).trans hr
    have h1 := appended_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k Unit Set.univ Set.univ hpre u hu0 hux
      (π := fun a : Fin cf.length => (cf.get a).1) (fun a => (hcf _ (List.get_mem _ _)).1) hm
      (fun _ => α) continuousOn_const (fun _ _ => hα)
      (fun _ a => (cf.get a).2) (fun a => continuousOn_const) (fun _ _ a => by
        have h := hcf _ (List.get_mem cf a)
        rw [abs_of_pos (by linarith [h.2.1])]; linarith [h.2.2]) hlen
    have h4 := h1.2 ((0 : ℂ), ()) ⟨Set.mem_univ _, Set.mem_univ _⟩
    rw [ofFn_get_eq] at h4
    exact h4
  · have hm := k_le X.rk1 hr
    have h1 := appended_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k (Fin m → ℂ) Set.univ {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁}
      hpre u hu0 hux hπ hm (fun _ => α) continuousOn_const (fun _ _ => hα)
      (fun z a => z.2 a) (fun a => by fun_prop) (fun z hz a => by
        rw [abs_of_pos (by linarith [(hz.2 a).1])]; linarith [(hz.2 a).2]) hlen
    have hf : Continuous fun s : Fin m → ℂ => ((0 : ℂ), s) := by fun_prop
    have h3 := h1.1.comp hf.continuousOn (fun s hs => ⟨Set.mem_univ _, hs⟩)
    simp only [Function.comp_def] at h3
    exact h3
  · have hm := k_le X.rk1 hr
    have hU : IsOpen {w : ℂ | σ₀ < w.re ∧ w.re < σ₁} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have h1 := ext_DP H X hkc hLk hkb hρ hσ k Unit {w : ℂ | σ₀ < w.re ∧ w.re < σ₁} Set.univ hU
      hpre u hu0 hux hπ hm (fun _ => α) continuousOn_const (fun _ _ => hα) (fun _ _ => differentiableOn_const _)
      (fun z a => z.1 + t a * I) (fun a => by fun_prop) (fun a p _ => by fun_prop)
      (fun z hz a => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [abs_of_pos (by linarith [hz.1.1])]; linarith [hz.1.2]) hlen () (Set.mem_univ _)
    exact h1

theorem aux_move {σ₀ σ₁ Kν εM : ℝ} (X₀ : MeasureLineHypotheses W c i σ₀ Kν) (X₁ : MeasureLineHypotheses W c i σ₁ Kν) (hK1 : 1 ≤ Kν)
    (hεM : 0 ≤ εM)
    (hMove : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ₀ ≤ ξ.2.re ∧ ξ.2.re ≤ σ₁) → ‖Φ cf‖ ≤ b) →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a))) {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁} ∧
        ∀ t : Fin k → ℝ, DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I)))
          {w | σ₀ < w.re ∧ w.re < σ₁}) →
      ‖W.nu c i σ₀ Φ - W.nu c i σ₁ Φ‖ ≤ εM * b)
    (hσ0 : 0 < σ₀) (hσ01 : σ₀ ≤ σ₁) (hσ1x : σ₁ ≤ x)
    (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i) (k : ℕ) :
    ∀ pre : List (Grp B), AdmissibleFixedGroups W c i x pre → (pre.length + k) * c.R ≤ P₀ →
      ‖auxAt W c i Y ρ σ₀ k (fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ gs)) -
        auxAt W c i Y ρ σ₁ k (fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ gs))‖ ≤
          εM * BdI Km M P₀ nla nlo * k * (Kν * Lk) ^ k := by
  have hx := H.hx
  have hσ0x : |σ₀| ≤ x := by rw [abs_of_pos hσ0]; linarith
  have hσ1x' : |σ₁| ≤ x := by rw [abs_of_pos (by linarith)]; exact hσ1x
  have hBd := BdI_nonneg H
  have hK0 : 0 ≤ Kν := by linarith
  induction k with
  | zero => intro pre _ _; simp [auxAt]
  | succ k ih =>
    intro pre hpre hlen
    have hlen' : (pre.length + 1 + k) * c.R ≤ P₀ := by
      calc (pre.length + 1 + k) * c.R = (pre.length + (k + 1)) * c.R := by ring
        _ ≤ P₀ := hlen
    set BB := BdI Km M P₀ nla nlo * (Kν * Lk) ^ k with hBB
    have hBB0 : 0 ≤ BB := by positivity
    set Ek := εM * BdI Km M P₀ nla nlo * k * (Kν * Lk) ^ k with hEk
    have hEk0 : 0 ≤ Ek := by positivity
    let A : ℝ → ℝ → List (Ptc B) → ℂ := fun σ θ cf =>
      auxAt W c i Y ρ σ k fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + θ * I, cf) :: gs))
    obtain ⟨hG0c, hG0b⟩ := grp_reg H hkc hLk hkb hρ X₀ hσ0x k hpre u hu0 hux hlen'
    obtain ⟨hG1c, hG1b⟩ := grp_reg H hkc hLk hkb hρ X₁ hσ1x' k hpre u hu0 hux hlen'
    have hint : ∀ {σ : ℝ}, Continuous (fun θ : ℝ => W.nu c i σ (A σ θ)) →
        (∀ θ, ‖W.nu c i σ (A σ θ)‖ ≤ Kν * BB) →
        Integrable (fun θ : ℝ => kY Y ρ θ * W.nu c i σ (A σ θ)) := by
      intro σ hc hb
      refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul Lk).mul_const (Kν * BB))
        (hkc.mul hc).aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
      rw [norm_mul]; exact mul_le_mul (hkb θ) (hb θ) (norm_nonneg _) (by positivity)
    have hα : ∀ θ : ℝ, 2 * x + W.ι i / 2 ≤ ((ρ : ℂ) + θ * I).re := fun θ => by simpa using hρ
    have hpt : ∀ θ : ℝ, ‖W.nu c i σ₀ (A σ₀ θ) - W.nu c i σ₁ (A σ₁ θ)‖ ≤ Kν * Ek + εM * BB := by
      intro θ
      have e : W.nu c i σ₀ (A σ₀ θ) - W.nu c i σ₁ (A σ₁ θ) =
          (W.nu c i σ₀ (A σ₀ θ) - W.nu c i σ₀ (A σ₁ θ)) + (W.nu c i σ₀ (A σ₁ θ) - W.nu c i σ₁ (A σ₁ θ)) := by
        ring
      rw [e]
      obtain ⟨r0b, r0c, -⟩ := shifted_group_regularity_and_bound H hkc hLk hkb hρ X₀ hσ0x k hσ0 le_rfl hpre u hu0 hux _ (hα θ) hlen'
      obtain ⟨r1b, r1c, r1d⟩ := shifted_group_regularity_and_bound H hkc hLk hkb hρ X₁ hσ1x' k hσ0 hσ1x hpre u hu0 hux _ (hα θ) hlen'
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hLC : ∀ {σ Kσ : ℝ} (Xσ : MeasureLineHypotheses W c i σ Kσ), |σ| ≤ x →
            MeanValueSeriesProperties.ContinuousOnLine W c i σ₀ (rankCutClamp W c i σ₀ (A σ θ)) := by
          intro σ Kσ Xσ hσ
          apply continuousOnLine_cut X₀
          intro m π hπ hm
          have h1 := appended_group_continuousOn_and_norm_le H Xσ hkc hLk hkb hρ hσ k (Fin m → ℝ) Set.univ (box W c i m) hpre u hu0 hux hπ hm
            (fun _ => (ρ : ℂ) + θ * I) continuousOn_const (fun _ _ => hα θ)
            (fun z a => (σ₀ : ℂ) + z.2 a * I) (fun a => by fun_prop) (fun z _ a => by simpa using hσ0x) hlen'
          have hf : Continuous fun t : Fin m → ℝ => ((0 : ℂ), t) := by fun_prop
          have h3 := h1.1.comp hf.continuousOn (fun t ht => ⟨Set.mem_univ _, ht⟩)
          simp only [Function.comp_def] at h3
          simp only [lineConfiguration]
          exact h3
        rw [nu_cut X₀.hH σ₀ (A σ₀ θ), nu_cut X₀.hH σ₀ (A σ₁ θ), ← nu_sub X₀ _ _ (hLC X₀ hσ0x) (hLC X₁ hσ1x')]
        apply nu_le X₀ _ _ hEk0
        intro m π hπ hm t ht
        by_cases hr : ∑ a, B.rank (π a) ≤ c.R
        · rw [rankCutClamp_lineConfiguration hr ht, rankCutClamp_lineConfiguration hr ht]
          have h := ih (pre ++ [((ρ : ℂ) + θ * I, lineConfiguration σ₀ π t)])
            (pre_snoc H hpre (hα θ) (by simpa [lineConfiguration] using hm) (pool_and_abs_re_le_of_mem_lineConfiguration H hσ0x hπ t)) (by simpa using hlen')
          have e2 : (fun gs => HighRankIntegrand W c i a₀ la lo u ((pre ++ [((ρ : ℂ) + θ * I, lineConfiguration σ₀ π t)]) ++ gs)) =
              fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + θ * I, lineConfiguration σ₀ π t) :: gs)) := by
            funext gs; simp
          rw [e2] at h
          exact h
        · have hr' : ¬ rkL (lineConfiguration σ₀ π t) ≤ c.R := by rw [rank_lineConfiguration]; exact hr
          rw [cut_zero hr', cut_zero hr', sub_zero, norm_zero]; exact hEk0
      · exact move_step hMove (A σ₁ θ) BB hBB0 r1b r1c r1d
    simp only [auxAt]
    rw [← mul_sub, ← integral_sub (hint hG0c hG0b) (hint hG1c hG1b), norm_mul]
    have h1 : ‖∫ t : ℝ, (kY Y ρ t * W.nu c i σ₀ (A σ₀ t) - kY Y ρ t * W.nu c i σ₁ (A σ₁ t))‖ ≤
        ∫ θ : ℝ, Lk * (1 + θ ^ 2)⁻¹ * (Kν * Ek + εM * BB) := by
      apply norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul Lk).mul_const _)
      refine Eventually.of_forall fun θ => ?_
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hkb θ) (hpt θ) (norm_nonneg _) (by positivity)
    rw [integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq] at h1
    have h3 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv]; norm_cast; rw [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    rw [h3]
    have hp := Real.pi_pos
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (Lk * Real.pi * (Kν * Ek + εM * BB)) := by gcongr
      _ = Lk * (Kν * Ek + εM * BB) / 2 := by field_simp
      _ ≤ εM * BdI Km M P₀ nla nlo * ↑(k + 1) * (Kν * Lk) ^ (k + 1) := by
          rw [hEk, hBB, pow_succ]
          push_cast
          have hq : 0 ≤ εM * BdI Km M P₀ nla nlo * (Kν * Lk) ^ k * Lk := by positivity
          have : Lk * (Kν * (εM * BdI Km M P₀ nla nlo * k * (Kν * Lk) ^ k) +
              εM * (BdI Km M P₀ nla nlo * (Kν * Lk) ^ k)) / 2 =
              εM * BdI Km M P₀ nla nlo * (Kν * Lk) ^ k * Lk * ((Kν * k + 1) / 2) := by ring
          rw [this]
          have : εM * BdI Km M P₀ nla nlo * (↑k + 1) * ((Kν * Lk) ^ k * (Kν * Lk)) =
              εM * BdI Km M P₀ nla nlo * (Kν * Lk) ^ k * Lk * (Kν * (k + 1)) := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_left _ hq
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith

end

end ArtinGaloisProofs.A6High
