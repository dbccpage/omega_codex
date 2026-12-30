import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.PrincipalGroupRegularity
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem term_bound {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x₀ M₀ Km₀ Mb₀ x₁ M₁ Km₁ Mb₁ : ℝ} {P₀ nla nlo : ℕ}
    (H₀ : IntegrandHolomorphyHypotheses W c i a₀ la lo x₀ M₀ Km₀ Mb₀ P₀ nla nlo) (H₁ : IntegrandHolomorphyHypotheses W c i a₀ la lo x₁ M₁ Km₁ Mb₁ P₀ nla nlo)
    {σ₀ σ₁ Kν εM KM Xp : ℝ} (X₀ : MeasureLineHypotheses W c i σ₀ Kν) (X₁ : MeasureLineHypotheses W c i σ₁ Kν) (hK1 : 1 ≤ Kν) (hεM : 0 ≤ εM)
    (hMove : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ₀ ≤ ξ.2.re ∧ ξ.2.re ≤ σ₁) → ‖Φ cf‖ ≤ b) →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a))) {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁} ∧
        ∀ t : Fin k → ℝ, DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I)))
          {w | σ₀ < w.re ∧ w.re < σ₁}) →
      ‖W.nu c i σ₀ Φ - W.nu c i σ₁ Φ‖ ≤ εM * b)
    (hXp : 1 ≤ Xp) (hKM : 0 ≤ KM)
    (hJetProductMassStatement : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ₁ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) → ‖W.nu c i σ₁ Φ‖ ≤ KM * Xp ^ (-(r : ℝ) * σ₁) * b)
    (hcut : LabelledConfigurationBounds.CutInt) {Y a₁ b₁ δ Lk : ℝ} (hY : 1 ≤ Y) (hδ : 0 < δ)
    (ha : 2 * x₀ + W.ι i / 2 ≤ a₁ - δ) (hab : a₁ ≤ b₁) (hb1 : b₁ + δ ≤ 1)
    (hkc : Continuous (kY Y b₁)) (hLk : 0 ≤ Lk) (hkb : ∀ θ, ‖kY Y b₁ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
    (hb₁ : 2 * x₁ + W.ι i / 2 ≤ b₁)
    (hσ0 : 0 < σ₀) (hσ0x : σ₀ ≤ x₀) (hσ01 : σ₀ ≤ σ₁) (hσ1x : σ₁ ≤ x₁) (hx01 : x₀ ≤ x₁)
    (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x₁ ≤ u.re + 2 * W.ι i) (k : ℕ) (hlen : (1 + k) * c.R ≤ P₀) :
    ‖W.nu c i σ₀ fun cf => auxAt W c i Y a₁ σ₀ k fun gs => HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs)‖ ≤
      Kν * (εM * BdI Km₁ M₁ P₀ nla nlo * k * (Kν * Lk) ^ k) + εM * (BdI Km₁ M₁ P₀ nla nlo * (Kν * Lk) ^ k) +
        (c.R + 1) * (KM * (BdI Km₁ M₁ P₀ nla nlo * (((c.R : ℝ) + 1) * KM * Lk) ^ k) *
          Xp ^ (-((c.R + 1 : ℕ) : ℝ) * σ₁)) := by
  have hσ0x' : |σ₀| ≤ x₀ := by rw [abs_of_pos hσ0]; exact hσ0x
  have hσ0x1 : |σ₀| ≤ x₁ := by rw [abs_of_pos hσ0]; linarith
  have hσ1x' : |σ₁| ≤ x₁ := by rw [abs_of_pos (by linarith)]; exact hσ1x
  have hBd := BdI_nonneg H₁
  have hK0 : 0 ≤ Kν := by linarith
  have ea : (W.nu c i σ₀ fun cf => auxAt W c i Y a₁ σ₀ k fun gs => HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs)) =
      W.nu c i σ₀ fun cf => auxAt W c i Y b₁ σ₀ k fun gs => HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs) := by
    apply nu_congr
    intro m π hπ hr t ht
    have hm := k_le X₀.rk1 hr
    exact aux_shift H₀ X₀ hcut hY hδ ha hab hb1 hσ0x' u hu0 (by linarith) k [((0 : ℂ), lineConfiguration σ₀ π t)]
      (admissibleFixedGroups_true (by simpa [lineConfiguration] using hm) (pool_and_abs_re_le_of_mem_lineConfiguration H₀ hσ0x' hπ t)) (by simpa using hlen)
  rw [ea]
  set F : ℝ → List (Ptc B) → ℂ := fun σ cf => auxAt W c i Y b₁ σ k fun gs =>
    HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs) with hF
  have e3 : W.nu c i σ₀ (F σ₀) = (W.nu c i σ₀ (F σ₀) - W.nu c i σ₀ (F σ₁)) +
      (W.nu c i σ₀ (F σ₁) - W.nu c i σ₁ (F σ₁)) + W.nu c i σ₁ (F σ₁) := by ring
  show ‖W.nu c i σ₀ (F σ₀)‖ ≤ _
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · have hLC : ∀ {σ Kσ : ℝ} (Xσ : MeasureLineHypotheses W c i σ Kσ), |σ| ≤ x₁ → MeanValueSeriesProperties.ContinuousOnLine W c i σ₀ (rankCutClamp W c i σ₀ (F σ)) := by
      intro σ Kσ Xσ hσ
      exact continuousOnLine_cut X₀ _ fun m π hπ hm =>
        (true_cont H₁ hkc hLk hkb hb₁ Xσ hσ σ₀ hσ0x1 k u hu0 hux hlen m π hπ hm).1
    rw [nu_cut X₀.hH σ₀ (F σ₀), nu_cut X₀.hH σ₀ (F σ₁), ← nu_sub X₀ _ _ (hLC X₀ hσ0x1) (hLC X₁ hσ1x')]
    apply nu_le X₀ _ _ (by positivity)
    intro m π hπ hm t ht
    by_cases hr : ∑ a, B.rank (π a) ≤ c.R
    · rw [rankCutClamp_lineConfiguration hr ht, rankCutClamp_lineConfiguration hr ht]
      exact aux_move H₁ hkc hLk hkb hb₁ X₀ X₁ hK1 hεM hMove hσ0 hσ01 hσ1x u hu0 hux k
        [((0 : ℂ), lineConfiguration σ₀ π t)] (admissibleFixedGroups_true (by simpa [lineConfiguration] using hm) (pool_and_abs_re_le_of_mem_lineConfiguration H₁ hσ0x1 hπ t))
        (by simpa using hlen)
    · have hr' : ¬ rkL (lineConfiguration σ₀ π t) ≤ c.R := by rw [rank_lineConfiguration]; exact hr
      rw [cut_zero hr', cut_zero hr', sub_zero, norm_zero]; positivity
  · obtain ⟨r1b, r1c, r1d⟩ := true_reg H₁ hkc hLk hkb hb₁ X₁ hσ1x' k hσ0 hσ1x u hu0 hux hlen
    exact move_step hMove (F σ₁) _ (by positivity) r1b r1c r1d
  · exact mass_true H₁ hkc hLk hkb hb₁ X₁ hXp (by linarith) hσ1x' hKM hJetProductMassStatement u hu0 hux k hlen

end ArtinGaloisProofs.A6High
