import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.PrincipalGroupHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma listRank_ofFn {k : ℕ} (π : Fin k → B.Form) (s : Fin k → ℂ) :
    rkL (List.ofFn fun a => (π a, s a)) = ∑ a, B.rank (π a) := by
  simp [rkL, List.map_ofFn, List.sum_ofFn, Function.comp_def]

lemma move_step {σ₀ σ₁ εM : ℝ}
    (hMove : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ₀ ≤ ξ.2.re ∧ ξ.2.re ≤ σ₁) → ‖Φ cf‖ ≤ b) →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a))) {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁} ∧
        ∀ t : Fin k → ℝ, DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I)))
          {w | σ₀ < w.re ∧ w.re < σ₁}) →
      ‖W.nu c i σ₀ Φ - W.nu c i σ₁ Φ‖ ≤ εM * b)
    (Φ : List (Ptc B) → ℂ) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ cf : List (Ptc B), rkL cf ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ₀ ≤ ξ.2.re ∧ ξ.2.re ≤ σ₁) → ‖Φ cf‖ ≤ b)
    (hc : ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a))) {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁})
    (hd : ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ∀ t : Fin k → ℝ, DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I)))
        {w | σ₀ < w.re ∧ w.re < σ₁}) :
    ‖W.nu c i σ₀ Φ - W.nu c i σ₁ Φ‖ ≤ εM * b := by
  set Φ' : List (Ptc B) → ℂ := fun cf => if rkL cf ≤ c.R then Φ cf else 0 with hΦ'
  have hc' : ∀ σ, W.nu c i σ Φ = W.nu c i σ Φ' := fun σ => by
    apply nu_congr
    intro k π _ hr t _
    simp only [hΦ', rank_lineConfiguration, hr, if_true]
  rw [hc' σ₀, hc' σ₁]
  apply hMove Φ' b
  · intro cf hcf
    simp only [hΦ']
    split_ifs with h
    · exact hb cf h hcf
    · simpa using hb0
  · intro k π hπ
    by_cases hr : ∑ a, B.rank (π a) ≤ c.R
    · have e1 : (fun s : Fin k → ℂ => Φ' (List.ofFn fun a => (π a, s a))) =
          fun s => Φ (List.ofFn fun a => (π a, s a)) := by
        funext s; simp only [hΦ', listRank_ofFn, hr, if_true]
      have e2 : ∀ t : Fin k → ℝ, (fun w : ℂ => Φ' (List.ofFn fun a => (π a, w + t a * I))) =
          fun w => Φ (List.ofFn fun a => (π a, w + t a * I)) := by
        intro t; funext w; simp only [hΦ', listRank_ofFn, hr, if_true]
      refine ⟨by rw [e1]; exact hc k π hπ hr, fun t => by rw [e2]; exact hd k π hπ hr t⟩
    · have e1 : (fun s : Fin k → ℂ => Φ' (List.ofFn fun a => (π a, s a))) = fun _ => 0 := by
        funext s; simp only [hΦ', listRank_ofFn, hr, if_false]
      have e2 : ∀ t : Fin k → ℝ, (fun w : ℂ => Φ' (List.ofFn fun a => (π a, w + t a * I))) = fun _ => 0 := by
        intro t; funext w; simp only [hΦ', listRank_ofFn, hr, if_false]
      exact ⟨by rw [e1]; exact continuousOn_const, fun t => by rw [e2]; exact differentiableOn_const _⟩

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
  {Y ρ Lk : ℝ} (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk) (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
  (hρ : 2 * x + W.ι i / 2 ≤ ρ)
include H hkc hLk hkb hρ

lemma grp_reg {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hσ : |σ| ≤ x) (k : ℕ)
    {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre) (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i)
    (hlen : (pre.length + 1 + k) * c.R ≤ P₀) :
    Continuous (fun θ : ℝ => W.nu c i σ fun cf => auxAt W c i Y ρ σ k fun gs =>
      HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + θ * I, cf) :: gs))) ∧
    ∀ θ : ℝ, ‖W.nu c i σ fun cf => auxAt W c i Y ρ σ k fun gs =>
      HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + θ * I, cf) :: gs))‖ ≤ Kν * (BdI Km M P₀ nla nlo * (Kν * Lk) ^ k) := by
  have hx := H.hx; have hι := H.hι
  have hext : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
      ContinuousOn (fun q : ℝ × (Fin m → ℝ) => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + q.1 * I, List.ofFn fun a => (π a, (σ : ℂ) + q.2 a * I)) :: gs)))
        (Set.univ ×ˢ box W c i m) ∧
      ∀ q ∈ (Set.univ : Set ℝ) ×ˢ box W c i m, ‖auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + q.1 * I, List.ofFn fun a => (π a, (σ : ℂ) + q.2 a * I)) :: gs))‖ ≤
          BdI Km M P₀ nla nlo * (Kν * Lk) ^ k := by
    intro m π hπ hm
    have h1 := appended_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k (ℝ × (Fin m → ℝ)) Set.univ (Set.univ ×ˢ box W c i m) hpre u hu0 hux
      hπ hm (fun z => (ρ : ℂ) + z.2.1 * I) (by fun_prop) (fun z _ => by simpa using hρ)
      (fun z a => (σ : ℂ) + z.2.2 a * I) (fun a => by fun_prop) (fun z _ a => by simpa using hσ) hlen
    have hf : Continuous fun q : ℝ × (Fin m → ℝ) => ((0 : ℂ), q) := by fun_prop
    have hmp : Set.MapsTo (fun q : ℝ × (Fin m → ℝ) => ((0 : ℂ), q)) (Set.univ ×ˢ box W c i m)
        (Set.univ ×ˢ (Set.univ ×ˢ box W c i m)) := fun q hq => ⟨Set.mem_univ _, hq⟩
    have h3 := h1.1.comp hf.continuousOn hmp
    simp only [Function.comp_def] at h3
    refine ⟨h3, fun q hq => ?_⟩
    have h4 := h1.2 ((0 : ℂ), q) (hmp hq)
    dsimp only at h4
    exact h4
  refine ⟨?_, fun θ => ?_⟩
  · rw [← continuousOn_univ]
    exact nu_cont X _ _ fun m π hπ hm => by simp only [lineConfiguration]; exact (hext m π hπ hm).1
  · have := X.Kn
    apply nu_le X _ _ (by have := BdI_nonneg H; positivity)
    intro m π hπ hm t ht
    simp only [lineConfiguration]; exact (hext m π hπ hm).2 (θ, t) ⟨Set.mem_univ _, ht⟩

end

end ArtinGaloisProofs.A6High
