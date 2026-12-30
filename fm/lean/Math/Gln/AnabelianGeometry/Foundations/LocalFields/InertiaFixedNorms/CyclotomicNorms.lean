import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.RootOfUnityOrbit
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section IV
variable {l : ℕ} [Fact l.Prime]

theorem exists_norm_aeval_rootOfUnity_eq (hAx : AxLemma₄) (k : FinitePadicSubfield l) {N : ℕ} (hN : 0 < N) (hlN : ¬ l ∣ N) {ζ : ℂ_[l]} (hζ : ζ ^ N = 1)
    (p : k.1[X]) : ∃ a ∈ k.1, ‖aeval ζ p‖ = ‖a‖ := by
  obtain ⟨O, hζO, hO, Q, hQm, hQd, hQ0⟩ := exists_rootOfUnity_orbit_monic_aeval_eq_zero hAx k hN hζ
  set n := O.card with hn
  have hn0 : 0 < n := Finset.card_pos.2 ⟨ζ, hζO⟩
  set r := p %ₘ Q with hr
  have hpr : aeval ζ p = aeval ζ r := by
    conv_lhs => rw [← modByMonic_add_div p Q]
    rw [map_add, map_mul, hQ0, zero_mul, add_zero]
  have hrnd : r.natDegree < n := by
    by_cases h0 : r = 0
    · rw [h0, natDegree_zero]; exact hn0
    · exact (natDegree_lt_iff_degree_lt h0).2 (hQd ▸ degree_modByMonic_lt p hQm)
  set c : Fin n → ℂ_[l] := fun i => ((r.coeff i : k.1) : ℂ_[l]) with hc
  have hev : ∀ z : ℂ_[l], aeval z r = ∑ i : Fin n, c i * z ^ (i : ℕ) := by
    intro z
    rw [aeval_eq_sum_range' hrnd, ← Fin.sum_univ_eq_sum_range (fun i => r.coeff i • z ^ i)]
    rfl
  set x := aeval ζ r with hx
  let v : Fin n → ℂ_[l] := fun j => (O.equivFin.symm j).1
  have hv : Function.Injective v := fun a b h => O.equivFin.symm.injective (Subtype.ext h)
  have hvO : ∀ j, v j ∈ O := fun j => (O.equivFin.symm j).2
  have hv1 : ∀ j, v j ^ N = 1 := fun j => (hO _ (hvO j)).1
  have hw : ∀ j, ‖(Matrix.vandermonde v *ᵥ c) j‖ = ‖x‖ := by
    intro j
    obtain ⟨σ, hσ, hσj⟩ := (hO _ (hvO j)).2
    have e : (Matrix.vandermonde v *ᵥ c) j = aeval (v j) r := by
      rw [hev]; simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e, ← hσj, ← isometricAut_map_aeval k σ hσ, hσ.1]
  set V := Matrix.vandermonde v with hV
  have hdet : ‖V.det‖ = 1 := norm_det_vandermonde_rootsOfUnity_eq_one hN hlN v hv hv1
  have hdu : IsUnit V.det := isUnit_iff_ne_zero.2 fun h => by rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  have hVe : ∀ i j, ‖V i j‖ ≤ 1 := fun i j => by
    rw [hV, Matrix.vandermonde_apply, norm_pow, padicComplex_norm_eq_one_of_pow_eq_one₂ hN (hv1 i), one_pow]
  have hci : ∀ i, ‖c i‖ ≤ ‖x‖ := by
    intro i
    have ec : c = V⁻¹ *ᵥ (V *ᵥ c) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdu, Matrix.one_mulVec]
    rw [ec, Matrix.mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
    rw [norm_mul, hw j]
    have hinv : ‖V⁻¹ i j‖ ≤ 1 := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hdet,
        inv_one, one_mul]
      exact norm_adjugate_le_one_of_norm_entry_le_one V hVe i j
    exact mul_le_of_le_one_left (norm_nonneg _) hinv
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨i0, -, hi0⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (Fin n))
    (fun i => c i * ζ ^ (i : ℕ))
  rw [← hev, norm_mul, norm_pow, padicComplex_norm_eq_one_of_pow_eq_one₂ hN hζ, one_pow, mul_one] at hi0
  exact ⟨c i0, (r.coeff i0).2, by rw [hpr]; exact le_antisymm hi0 (hci i0)⟩
end IV
end PadicSections.G.LocalCurveModels
