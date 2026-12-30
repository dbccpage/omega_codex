import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.SeriesProduct
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem conv_sum (S : Finset (B.P →₀ ℕ)) (hS : ∀ μ μ' : B.P →₀ ℕ, μ + μ' ∈ S → μ ∈ S ∧ μ' ∈ S)
    (g A C : (B.P →₀ ℕ) → ℂ) (hg : ∀ κ, κ ∉ S → g κ = 0) :
    ∑ μ ∈ S, ∑ μ' ∈ S, g (μ + μ') * (A μ * C μ') =
      ∑ κ ∈ S, g κ * ∑ p ∈ antidiagonal κ, A p.1 * C p.2 := by
  have hanti : ∀ κ ∈ S, antidiagonal κ = (S ×ˢ S).filter (fun q => q.1 + q.2 = κ) := by
    intro κ hκ
    ext q
    simp only [mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h; rw [← h] at hκ; exact ⟨hS _ _ hκ, h⟩
    · exact fun h => h.2
  have h1 : ∀ κ ∈ S, g κ * ∑ p ∈ antidiagonal κ, A p.1 * C p.2 =
      ∑ q ∈ S ×ˢ S, if q.1 + q.2 = κ then g (q.1 + q.2) * (A q.1 * C q.2) else 0 := by
    intro κ hκ
    rw [hanti κ hκ, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_congr rfl h1]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_product' (f := fun μ μ' => g (μ + μ') * (A μ * C μ'))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hg _ h, zero_mul]

theorem act_mul (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (η : ℝ → ℂ) (Λ : ℝ)
    (hη : ∀ ν, Λ < ν → η ν = 0) (S : Finset (B.P →₀ ℕ)) (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ Real.exp Λ)
    (Φ Ψ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) (z : W.Pt i) :
    ArtinGalois.A9.act W i η (Φ * Ψ) u z = ∑ μ ∈ S, ∑ μ' ∈ S, η (Real.log (len μ) + Real.log (len μ')) *
      ((mono W.φ μ * exp (-(Real.log (len μ) * u)) * MvPowerSeries.coeff μ Φ z) *
       (mono W.φ μ' * exp (-(Real.log (len μ') * u)) * MvPowerSeries.coeff μ' Ψ z)) := by
  obtain ⟨-, -, -, hlen, -, -⟩ := hM _ hB
  have hl1 : ∀ μ : B.P →₀ ℕ, (1 : ℝ) ≤ len μ := fun μ => by exact_mod_cast (hlen μ 0).2.1
  have hlog : ∀ μ μ' : B.P →₀ ℕ, Real.log (len (μ + μ')) = Real.log (len μ) + Real.log (len μ') := by
    intro μ μ'
    rw [(hlen μ μ').1]; push_cast
    exact Real.log_mul (by linarith [hl1 μ]) (by linarith [hl1 μ'])
  rw [act_eq_sum W i hM hB η Λ hη S (fun μ h => (hS μ).2 h)]
  have hdown : ∀ μ μ' : B.P →₀ ℕ, μ + μ' ∈ S → μ ∈ S ∧ μ' ∈ S := by
    intro μ μ' h
    rw [hS] at h
    rw [hS, hS]
    have e := (hlen μ μ').1
    have h' : ((len μ : ℕ) : ℝ) * (len μ' : ℕ) ≤ Real.exp Λ := by
      have : ((len (μ + μ') : ℕ) : ℝ) = ((len μ : ℕ) : ℝ) * (len μ' : ℕ) := by rw [e]; push_cast; ring
      rw [← this]; exact h
    constructor
    · nlinarith [hl1 μ, hl1 μ']
    · nlinarith [hl1 μ, hl1 μ']
  set g : (B.P →₀ ℕ) → ℂ := fun κ => η (Real.log (len κ)) * mono W.φ κ * exp (-(Real.log (len κ) * u)) with hgdef
  have hg : ∀ κ, κ ∉ S → g κ = 0 := by
    intro κ hκ
    rw [hS, not_le] at hκ
    have hpos : (0 : ℝ) < len κ := lt_trans (Real.exp_pos Λ) hκ
    have : Λ < Real.log (len κ) := by rw [Real.lt_log_iff_exp_lt hpos]; exact hκ
    simp [hgdef, hη _ this]
  have e1 := conv_sum S hdown g (fun μ => MvPowerSeries.coeff μ Φ z) (fun μ => MvPowerSeries.coeff μ Ψ z) hg
  have e2 : ∀ μ μ' : B.P →₀ ℕ, g (μ + μ') = η (Real.log (len μ) + Real.log (len μ')) *
      ((mono W.φ μ * exp (-(Real.log (len μ) * u))) * (mono W.φ μ' * exp (-(Real.log (len μ') * u)))) := by
    intro μ μ'
    simp only [hgdef]
    rw [hlog, (hlen μ μ').2.2]
    push_cast
    rw [add_mul, neg_add, exp_add]; ring
  have e3 : ∀ κ ∈ S, η (Real.log (len κ)) * mono W.φ κ * exp (-(Real.log (len κ) * u)) *
      MvPowerSeries.coeff κ (Φ * Ψ) z = g κ * ∑ p ∈ antidiagonal κ,
        MvPowerSeries.coeff p.1 Φ z * MvPowerSeries.coeff p.2 Ψ z := by
    intro κ _
    rw [MvPowerSeries.coeff_mul, Finset.sum_apply]
    simp only [hgdef, Pi.mul_apply]
  rw [Finset.sum_congr rfl e3, ← e1]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
  rw [e2]; ring

end ArtinGaloisProofs.FirstCutoffEquation
