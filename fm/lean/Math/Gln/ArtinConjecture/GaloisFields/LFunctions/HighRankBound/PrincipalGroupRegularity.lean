import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.PrincipalGroupMass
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

lemma true_reg {σ Kν σ₀ σ₁ : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hσ : |σ| ≤ x) (k : ℕ) (hσ0 : 0 < σ₀) (hσ1x : σ₁ ≤ x)
    (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i) (hlen : (1 + k) * c.R ≤ P₀) :
    (∀ cf : List (Ptc B), rkL cf ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ₀ ≤ ξ.2.re ∧ ξ.2.re ≤ σ₁) →
      ‖auxAt W c i Y ρ σ k fun gs => HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs)‖ ≤
        BdI Km M P₀ nla nlo * (Kν * Lk) ^ k) ∧
    (∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ContinuousOn (fun s : Fin m → ℂ => auxAt W c i Y ρ σ k fun gs =>
          HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), List.ofFn fun a => (π a, s a)) :: gs))
        {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁}) ∧
    (∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ∀ t : Fin m → ℝ, DifferentiableOn ℂ (fun w : ℂ => auxAt W c i Y ρ σ k fun gs =>
          HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), List.ofFn fun a => (π a, w + t a * I)) :: gs))
        {w | σ₀ < w.re ∧ w.re < σ₁}) := by
  refine ⟨fun cf hr hcf => ?_, fun m π hπ hr => ?_, fun m π hπ hr t => ?_⟩
  · have hm : cf.length ≤ c.R := (length_le_listRank fun ξ _ => X.rk1 ξ.1).trans hr
    have h1 := principal_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k Unit Set.univ Set.univ (fun _ => u) continuousOn_const
      (fun _ _ => ⟨hu0, hux⟩) (π := fun a : Fin cf.length => (cf.get a).1) (fun a => (hcf _ (List.get_mem _ _)).1) hm
      (fun _ a => (cf.get a).2) (fun a => continuousOn_const) (fun _ _ a => by
        have h := hcf _ (List.get_mem cf a)
        rw [abs_of_pos (by linarith [h.2.1])]; linarith [h.2.2]) hlen
    have h4 := h1.2 ((0 : ℂ), ()) ⟨Set.mem_univ _, Set.mem_univ _⟩
    rw [ofFn_get_eq] at h4
    exact h4
  · have hm := k_le X.rk1 hr
    have h1 := principal_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k (Fin m → ℂ) Set.univ {s | ∀ a, σ₀ ≤ (s a).re ∧ (s a).re ≤ σ₁}
      (fun _ => u) continuousOn_const (fun _ _ => ⟨hu0, hux⟩) hπ hm
      (fun z a => z.2 a) (fun a => by fun_prop) (fun z hz a => by
        rw [abs_of_pos (by linarith [(hz.2 a).1])]; linarith [(hz.2 a).2]) hlen
    have hf : Continuous fun s : Fin m → ℂ => ((0 : ℂ), s) := by fun_prop
    have h3 := h1.1.comp hf.continuousOn (fun s hs => ⟨Set.mem_univ _, hs⟩)
    simp only [Function.comp_def] at h3
    exact h3
  · have hm := k_le X.rk1 hr
    have hU : IsOpen {w : ℂ | σ₀ < w.re ∧ w.re < σ₁} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    exact true_DP H X hkc hLk hkb hρ hσ k Unit {w : ℂ | σ₀ < w.re ∧ w.re < σ₁} Set.univ hU
      (fun _ => u) continuousOn_const (fun _ _ => differentiableOn_const _) (fun _ _ => ⟨hu0, hux⟩) hπ hm
      (fun z a => z.1 + t a * I) (fun a => by fun_prop) (fun a p _ => by fun_prop)
      (fun z hz a => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [abs_of_pos (by linarith [hz.1.1])]; linarith [hz.1.2]) hlen () (Set.mem_univ _)

end

end ArtinGaloisProofs.A6High
