import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.EpsilonGammaSymmetry
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW

theorem norm_gammaC (z : ℂ) : ‖ComplexGammaFactor z‖ = 2 * (2 * Real.pi) ^ (-z.re) * ‖Complex.Gamma z‖ := by
  unfold ComplexGammaFactor
  have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_mul, e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  norm_num

theorem pair_ratio (A C : ℝ) (hC0 : 0 < C)
    (hC : ∀ (z : ℂ) (d : ℝ), |d| ≤ A → A⁻¹ ≤ z.re → A⁻¹ ≤ z.re + d →
      C⁻¹ * (1 + ‖z‖) ^ d * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + d)‖)
    (m : ℤ) (s u : ℂ) (hd : |2 * s.re| ≤ A)
    (h1 : A⁻¹ ≤ (1 / 2 - s - u + (m : ℂ) / 2).re) (h2 : A⁻¹ ≤ (1 / 2 - s - u + (m : ℂ) / 2).re + 2 * s.re) :
    ‖ComplexGammaFactor (1 / 2 - s - u + (m : ℂ) / 2)‖ ≤ C * (2 * Real.pi) ^ (2 * s.re) *
      (1 + ‖1 / 2 - s - u + (m : ℂ) / 2‖) ^ (-(2 * s.re)) * ‖ComplexGammaFactor (1 / 2 + s + -star u + (m : ℂ) / 2)‖ := by
  set z : ℂ := 1 / 2 - s - u + (m : ℂ) / 2 with hz
  set σ : ℝ := s.re with hσ
  have hw : (1 / 2 + s + -star u + (m : ℂ) / 2) = conj (z + ((2 * σ : ℝ) : ℂ)) := by
    rw [hz]
    apply Complex.ext <;> simp [hσ, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
  have hΓ : ‖Complex.Gamma (1 / 2 + s + -star u + (m : ℂ) / 2)‖ = ‖Complex.Gamma (z + ((2 * σ : ℝ) : ℂ))‖ := by
    rw [hw, Complex.Gamma_conj, Complex.norm_conj]
  have hre : (1 / 2 + s + -star u + (m : ℂ) / 2).re = z.re + 2 * σ := by
    rw [hw, conj_re, add_re, ofReal_re]
  have hst := hC z (2 * σ) hd h1 h2
  have hp : 0 < (1 + ‖z‖) ^ (2 * σ) := Real.rpow_pos_of_pos (by positivity) _
  have hΓz : ‖Complex.Gamma z‖ ≤ C * (1 + ‖z‖) ^ (-(2 * σ)) * ‖Complex.Gamma (z + ((2 * σ : ℝ) : ℂ))‖ := by
    rw [Real.rpow_neg (by positivity)]
    have := hst
    rw [show C⁻¹ * (1 + ‖z‖) ^ (2 * σ) * ‖Complex.Gamma z‖ = ((1 + ‖z‖) ^ (2 * σ) / C) * ‖Complex.Gamma z‖ by
      field_simp] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hC0] at this
    calc ‖Complex.Gamma z‖ = ((1 + ‖z‖) ^ (2 * σ))⁻¹ * ((1 + ‖z‖) ^ (2 * σ) * ‖Complex.Gamma z‖) := by
          field_simp
      _ ≤ ((1 + ‖z‖) ^ (2 * σ))⁻¹ * (‖Complex.Gamma (z + ((2 * σ : ℝ) : ℂ))‖ * C) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rw [norm_gammaC, norm_gammaC, hΓ, hre]
  have e2 : (2 * Real.pi) ^ (-z.re) = (2 * Real.pi) ^ (2 * σ) * (2 * Real.pi) ^ (-(z.re + 2 * σ)) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  rw [e2]
  have hq : 0 ≤ (2 * Real.pi) ^ (2 * σ) * (2 * Real.pi) ^ (-(z.re + 2 * σ)) := by positivity
  calc 2 * ((2 * Real.pi) ^ (2 * σ) * (2 * Real.pi) ^ (-(z.re + 2 * σ))) * ‖Complex.Gamma z‖
      ≤ 2 * ((2 * Real.pi) ^ (2 * σ) * (2 * Real.pi) ^ (-(z.re + 2 * σ))) *
          (C * (1 + ‖z‖) ^ (-(2 * σ)) * ‖Complex.Gamma (z + ((2 * σ : ℝ) : ℂ))‖) :=
        mul_le_mul_of_nonneg_left hΓz (by positivity)
    _ = _ := by ring

theorem prod_pair {β : Type} (M : Multiset β) (ι : β → β) (hM : M.map ι = M) (num den : β → ℂ) (B : β → ℝ)
    (hden : ∀ x ∈ M, den x ≠ 0) (hB : ∀ x ∈ M, ‖num x‖ ≤ B x * ‖den (ι x)‖) :
    (M.map fun x => ‖num x‖ / ‖den x‖).prod ≤ (M.map B).prod := by
  have e1 : (M.map fun x => ‖den x‖).prod = (M.map fun x => ‖den (ι x)‖).prod := by
    conv_lhs => rw [← hM]
    rw [Multiset.map_map]; rfl
  rw [Multiset.prod_map_div, e1, ← Multiset.prod_map_div]
  apply Multiset.prod_map_le_prod_map₀
  · intro x _; positivity
  · intro x hx
    have hιx : ι x ∈ M := by rw [← hM]; exact Multiset.mem_map_of_mem _ hx
    have hpos : 0 < ‖den (ι x)‖ := norm_pos_iff.mpr (hden _ hιx)
    rw [div_le_iff₀ hpos]; exact hB x hx

theorem map_product_snd {α γ : Type} (L : Multiset α) (P : Multiset γ) (j : γ → γ) :
    (L ×ˢ P).map (fun x => (x.1, j x.2)) = L ×ˢ (P.map j) := by
  simp [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]

theorem norm_mprod {β : Type} (M : Multiset β) (g : β → ℂ) : ‖(M.map g).prod‖ = (M.map fun x => ‖g x‖).prod := by
  have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (M.map g)
  rw [Multiset.map_map] at this
  simpa using this
end ArtinGaloisProofs.a12_wt
