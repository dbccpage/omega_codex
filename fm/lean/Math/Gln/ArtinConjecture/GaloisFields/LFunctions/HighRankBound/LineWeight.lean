import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.MeasureHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def kY (Y ρ : ℝ) (θ : ℝ) : ℂ := ((Y : ℝ) : ℂ) ^ ((ρ : ℂ) + θ * I) * kk ((ρ : ℂ) + θ * I)

def auxAt (Y ρ σ : ℝ) : ℕ → (List (Grp B) → ℂ) → ℂ
  | 0, Φ => Φ []
  | k + 1, Φ => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kY Y ρ t *
      W.nu c i σ fun cf => auxAt Y ρ σ k fun gs => Φ (((ρ : ℂ) + t * I, cf) :: gs)

lemma aux_eq (e₂ : ℝ) (k : ℕ) (Φ : List (Grp B) → ℂ) :
    aux W c i e₂ k Φ = auxAt W c i (W.T i ^ e₂) (4 * W.ι i) (W.ι i) k Φ := by
  induction k generalizing Φ with
  | zero => rfl
  | succ k ih =>
    simp only [aux, auxAt, kY, ih]

lemma differentiableOn_kk_and_norm_le (hcut : LabelledConfigurationBounds.CutInt) : DifferentiableOn ℂ kk {α | 0 < α.re} ∧
    ∃ K, 0 ≤ K ∧ ∀ α : ℂ, 0 < α.re → α.re ≤ 1 → ‖kk α‖ ≤ K / α.re * (1 + α.im ^ 2)⁻¹ := by
  obtain ⟨G, hGd, -, hkk, hGb⟩ := hcut.2
  refine ⟨?_, ?_⟩
  · have : DifferentiableOn ℂ (fun α => G α / α) {α : ℂ | 0 < α.re} :=
      hGd.differentiableOn.div differentiableOn_id fun α hα h => by
        simp only [Set.mem_ofPred_eq] at hα; rw [h] at hα; simp at hα
    exact this.congr fun α hα => hkk α hα
  · obtain ⟨K, hK⟩ := hGb 2 1
    have hK0 : 0 ≤ K := by
      have := hK 0 (by simp)
      exact le_trans (norm_nonneg _) (this.trans (by simp))
    refine ⟨K, hK0, fun α h0 h1 => ?_⟩
    rw [hkk α h0, norm_div]
    have hre : α.re ≤ ‖α‖ := Complex.re_le_norm α
    have him : |α.im| ≤ ‖α‖ := Complex.abs_im_le_norm α
    have hG := hK α (by rw [abs_of_pos h0]; exact h1)
    have hn : 0 < ‖α‖ := lt_of_lt_of_le h0 hre
    have e : (1 + ‖α‖) ^ (-((2 : ℕ) : ℝ)) = ((1 + ‖α‖) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [e] at hG
    have h3 : 1 + α.im ^ 2 ≤ (1 + ‖α‖) ^ 2 := by
      have : α.im ^ 2 ≤ ‖α‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith [norm_nonneg α]
    calc ‖G α‖ / ‖α‖ ≤ K * ((1 + ‖α‖) ^ 2)⁻¹ / α.re := by
          apply div_le_div₀ (by positivity) hG h0 hre
      _ ≤ K * (1 + α.im ^ 2)⁻¹ / α.re := by
          gcongr
      _ = K / α.re * (1 + α.im ^ 2)⁻¹ := by ring

lemma continuous_kY_and_norm_le (hcut : LabelledConfigurationBounds.CutInt) {Y ρ : ℝ} (hY : 0 < Y) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Continuous (kY Y ρ) ∧ ∃ K, 0 ≤ K ∧ ∀ θ, ‖kY Y ρ θ‖ ≤ K * (1 + θ ^ 2)⁻¹ := by
  obtain ⟨hd, K, hK0, hK⟩ := differentiableOn_kk_and_norm_le hcut
  have hline : Continuous fun θ : ℝ => (ρ : ℂ) + θ * I := by fun_prop
  have hre : ∀ θ : ℝ, ((ρ : ℂ) + θ * I).re = ρ := fun θ => by simp
  have him : ∀ θ : ℝ, ((ρ : ℂ) + θ * I).im = θ := fun θ => by simp
  refine ⟨?_, Y ^ ρ * (K / ρ), by positivity, fun θ => ?_⟩
  · unfold kY
    refine Continuous.mul ?_ ?_
    · exact continuous_const.cpow hline fun θ => Or.inl (by exact_mod_cast hY)
    · exact hd.continuousOn.comp_continuous hline fun θ => by simp [hρ]
  · unfold kY
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
    have := hK ((ρ : ℂ) + θ * I) (by rw [hre]; exact hρ) (by rw [hre]; exact hρ1)
    rw [hre, him] at this
    calc Y ^ ρ * ‖kk (↑ρ + ↑θ * I)‖ ≤ Y ^ ρ * (K / ρ * (1 + θ ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

lemma integrable_inv_sq : Integrable fun θ : ℝ => (1 + θ ^ 2)⁻¹ := integrable_inv_one_add_sq

end ArtinGaloisProofs.A6High
