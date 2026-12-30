import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.MassByShells
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma groupRank_append_singleton (pre : List (Grp B)) (g : Grp B) : rkG (pre ++ [g]) = rkG pre + rkL g.2 := by
  simp [rkG, List.map_append, List.sum_append]

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
  {Y ρ Lk : ℝ} (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk) (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
  (hρ : 2 * x + W.ι i / 2 ≤ ρ)
  {σ Kν KM Xp : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hXp : 1 ≤ Xp) (hσ0 : 0 ≤ σ) (hσ : |σ| ≤ x) (hKM : 0 ≤ KM)
  (hJetProductMassStatement : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) → ‖W.nu c i σ Φ‖ ≤ KM * Xp ^ (-(r : ℝ) * σ) * b)
  (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i)
include H hkc hLk hkb hρ X hXp hσ0 hσ hKM hJetProductMassStatement hu0 hux

theorem mass_aux (k : ℕ) :
    ∀ pre : List (Grp B), AdmissibleFixedGroups W c i x pre → (pre.length + k) * c.R ≤ P₀ →
      ‖auxAt W c i Y ρ σ k (fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ gs))‖ ≤
        BdI Km M P₀ nla nlo * (((c.R : ℝ) + 1) * KM * Lk) ^ k *
          Xp ^ (-(((c.R + 1) - rkG pre : ℕ) : ℝ) * σ) := by
  have hBd := BdI_nonneg H
  have hX0 : 0 < Xp := by linarith
  induction k with
  | zero =>
    intro pre hpre hlen
    simp only [auxAt, List.append_nil, pow_zero, mul_one]
    by_cases h : c.R < rkG pre
    · have e : (c.R + 1) - rkG pre = 0 := by omega
      rw [e]; simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      have hA := adm_const hpre (S := (Set.univ : Set Unit)) (u := fun _ => u) (fun _ _ => ⟨hu0, hux⟩)
      have := base_bound H hA (by simpa using hlen) () (Set.mem_univ _)
      rw [map_constGroupFamily_ev] at this
      exact this
    · simp only [HighRankIntegrand, h, if_false, norm_zero]; positivity
  | succ k ih =>
    intro pre hpre hlen
    have hlen' : (pre.length + 1 + k) * c.R ≤ P₀ := by
      calc (pre.length + 1 + k) * c.R = (pre.length + (k + 1)) * c.R := by ring
        _ ≤ P₀ := hlen
    set q := (c.R + 1) - rkG pre with hq
    set B₀ := BdI Km M P₀ nla nlo * (((c.R : ℝ) + 1) * KM * Lk) ^ k with hB₀
    have hB₀0 : 0 ≤ B₀ := by positivity
    have hα : ∀ θ : ℝ, 2 * x + W.ι i / 2 ≤ ((ρ : ℂ) + θ * I).re := fun θ => by simpa using hρ
    have hθ : ∀ θ : ℝ, ‖W.nu c i σ fun cf => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + θ * I, cf) :: gs))‖ ≤
          (c.R + 1) * (KM * B₀ * Xp ^ (-(q : ℝ) * σ)) := by
      intro θ
      refine shell_bound X hXp hσ0 hKM hJetProductMassStatement _ ?_ q hB₀0 ?_
      · intro m π hπ hm
        have h1 := appended_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k (Fin m → ℝ) Set.univ (box W c i m) hpre u hu0 hux hπ hm
          (fun _ => (ρ : ℂ) + θ * I) continuousOn_const (fun _ _ => hα θ)
          (fun z a => (σ : ℂ) + z.2 a * I) (fun a => by fun_prop) (fun z _ a => by simpa using hσ) hlen'
        have hf : Continuous fun t : Fin m → ℝ => ((0 : ℂ), t) := by fun_prop
        have h3 := h1.1.comp hf.continuousOn (fun t ht => ⟨Set.mem_univ _, ht⟩)
        simp only [Function.comp_def] at h3
        simp only [lineConfiguration]
        exact h3
      · intro m π hπ hr t ht
        have hm := k_le X.rk1 hr
        have h := ih (pre ++ [((ρ : ℂ) + θ * I, lineConfiguration σ π t)])
          (pre_snoc H hpre (hα θ) (by simpa [lineConfiguration] using hm) (pool_and_abs_re_le_of_mem_lineConfiguration H hσ hπ t)) (by simpa using hlen')
        have e2 : (fun gs => HighRankIntegrand W c i a₀ la lo u ((pre ++ [((ρ : ℂ) + θ * I, lineConfiguration σ π t)]) ++ gs)) =
            fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + θ * I, lineConfiguration σ π t) :: gs)) := by
          funext gs; simp
        rw [e2, groupRank_append_singleton, rank_lineConfiguration] at h
        have e3 : (c.R + 1) - (rkG pre + ∑ a, B.rank (π a)) = q - ∑ a, B.rank (π a) := by
          rw [hq]; omega
        rw [e3] at h
        exact h
    simp only [auxAt]
    rw [norm_mul]
    have h1 : ‖∫ t : ℝ, kY Y ρ t * (W.nu c i σ fun cf => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((ρ : ℂ) + t * I, cf) :: gs)))‖ ≤
        ∫ θ : ℝ, Lk * (1 + θ ^ 2)⁻¹ * ((c.R + 1) * (KM * B₀ * Xp ^ (-(q : ℝ) * σ))) := by
      apply norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul Lk).mul_const _)
      refine Eventually.of_forall fun θ => ?_
      rw [norm_mul]
      exact mul_le_mul (hkb θ) (hθ θ) (norm_nonneg _) (by positivity)
    rw [integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq] at h1
    have h3 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv]; norm_cast; rw [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    rw [h3]
    have hp := Real.pi_pos
    have hXq : 0 ≤ Xp ^ (-(q : ℝ) * σ) := by positivity
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (Lk * Real.pi * ((c.R + 1) * (KM * B₀ * Xp ^ (-(q : ℝ) * σ)))) := by
          gcongr
      _ = B₀ * (((c.R : ℝ) + 1) * KM * Lk) * Xp ^ (-(q : ℝ) * σ) / 2 := by field_simp
      _ ≤ B₀ * (((c.R : ℝ) + 1) * KM * Lk) * Xp ^ (-(q : ℝ) * σ) := by
          have : 0 ≤ B₀ * (((c.R : ℝ) + 1) * KM * Lk) * Xp ^ (-(q : ℝ) * σ) := by positivity
          linarith
      _ = _ := by rw [hB₀, pow_succ]; ring

end

end ArtinGaloisProofs.A6High
