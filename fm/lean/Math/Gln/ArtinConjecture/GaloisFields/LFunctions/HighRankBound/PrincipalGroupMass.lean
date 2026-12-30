import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.MassByGroups
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma admissibleFixedGroups_true {x : ℝ} {cf : List (Ptc B)} (hl : cf.length ≤ c.R)
    (hcf : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x) : AdmissibleFixedGroups W c i x [((0 : ℂ), cf)] := by
  refine ⟨⟨cf, [], rfl⟩, fun g hg => ?_, by simp⟩
  simp only [List.mem_singleton] at hg; subst hg
  exact ⟨hl, by simp, hcf⟩

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
  {Y ρ Lk : ℝ} (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk) (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
  (hρ : 2 * x + W.ι i / 2 ≤ ρ)
include H hkc hLk hkb hρ

lemma true_cont {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hσ : |σ| ≤ x) (σ' : ℝ) (hσ' : |σ'| ≤ x) (k : ℕ)
    (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i) (hlen : (1 + k) * c.R ≤ P₀)
    (m : ℕ) (π : Fin m → B.Form) (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R) :
    ContinuousOn (fun t : Fin m → ℝ => auxAt W c i Y ρ σ k fun gs =>
      HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), lineConfiguration σ' π t) :: gs)) (box W c i m) ∧
    ∀ t ∈ box W c i m, ‖auxAt W c i Y ρ σ k fun gs =>
      HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), lineConfiguration σ' π t) :: gs)‖ ≤ BdI Km M P₀ nla nlo * (Kν * Lk) ^ k := by
  have h1 := principal_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k (Fin m → ℝ) Set.univ (box W c i m) (fun _ => u) continuousOn_const
    (fun _ _ => ⟨hu0, hux⟩) hπ hm (fun z a => (σ' : ℂ) + z.2 a * I) (fun a => by fun_prop)
    (fun z _ a => by simpa using hσ') hlen
  have hf : Continuous fun t : Fin m → ℝ => ((0 : ℂ), t) := by fun_prop
  have h3 := h1.1.comp hf.continuousOn (fun t ht => ⟨Set.mem_univ _, ht⟩)
  simp only [Function.comp_def] at h3
  refine ⟨by simp only [lineConfiguration]; exact h3, fun t ht => ?_⟩
  have h4 := h1.2 ((0 : ℂ), t) ⟨Set.mem_univ _, ht⟩
  simp only [lineConfiguration]
  exact h4

theorem mass_true {σ Kν KM Xp : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hXp : 1 ≤ Xp) (hσ0 : 0 ≤ σ) (hσ : |σ| ≤ x)
    (hKM : 0 ≤ KM)
    (hJetProductMassStatement : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) → ‖W.nu c i σ Φ‖ ≤ KM * Xp ^ (-(r : ℝ) * σ) * b)
    (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i) (k : ℕ) (hlen : (1 + k) * c.R ≤ P₀) :
    ‖W.nu c i σ fun cf => auxAt W c i Y ρ σ k fun gs => HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs)‖ ≤
      (c.R + 1) * (KM * (BdI Km M P₀ nla nlo * (((c.R : ℝ) + 1) * KM * Lk) ^ k) *
        Xp ^ (-((c.R + 1 : ℕ) : ℝ) * σ)) := by
  have hBd := BdI_nonneg H
  refine shell_bound X hXp hσ0 hKM hJetProductMassStatement _ (fun m π hπ hm => (true_cont H hkc hLk hkb hρ X hσ σ hσ k u hu0 hux
    hlen m π hπ hm).1) (c.R + 1) (by positivity) ?_
  intro m π hπ hr t ht
  have hm := k_le X.rk1 hr
  have h := mass_aux H hkc hLk hkb hρ X hXp hσ0 hσ hKM hJetProductMassStatement u hu0 hux k [((0 : ℂ), lineConfiguration σ π t)]
    (admissibleFixedGroups_true (by simpa [lineConfiguration] using hm) (pool_and_abs_re_le_of_mem_lineConfiguration H hσ hπ t)) (by simpa using hlen)
  have e : rkG [((0 : ℂ), lineConfiguration σ π t)] = ∑ a, B.rank (π a) := by
    simp [rkG, rank_lineConfiguration]
  rw [e] at h
  exact h

end

end ArtinGaloisProofs.A6High
