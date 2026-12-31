import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.GaussianIntegrable
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem summable_inv_primeNorm_sq {B : Places} (hax : HasBoundedNormMultiplicity B) : Summable (fun p : B.P => ((nm p : ℝ) ^ 2)⁻¹) := by
  obtain ⟨Mx, hMx⟩ := hax.2
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    have := Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)
    simpa [one_div] using this
  refine summable_of_sum_le (c := Mx * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) (fun p => by positivity) fun s => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := nm) (t := s.image nm) (fun x hx => Finset.mem_image_of_mem _ hx)]
  calc ∑ y ∈ s.image nm, ∑ x ∈ s with nm x = y, ((nm x : ℝ) ^ 2)⁻¹
      = ∑ y ∈ s.image nm, ((s.filter fun x => nm x = y).card : ℝ) * ((y : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ s.image nm, (Mx : ℝ) * ((y : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : ((s.filter fun x => nm x = y) : Set B.P) ⊆ {p | nm p = y} := fun x hx => by
          simpa using (Finset.mem_filter.1 hx).2
        have h2 := Set.ncard_le_ncard h1 (hMx y).1
        rw [Set.ncard_coe_finset] at h2
        exact_mod_cast h2.trans (hMx y).2
    _ = Mx * ∑ y ∈ s.image nm, ((y : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Mx * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) (by positivity)

theorem asaiProduct_continuous_and_bounded {B : Base} {τ : Type} [TopologicalSpace τ] (A : τ → B.P → ℂ) (Mj : B.P → ℝ) (Mx : ℝ)
    (hA : ∀ p, Continuous fun t => A t p) (hM : Summable Mj) (h0 : ∀ p, 0 ≤ Mj p)
    (hb : ∀ t p, ‖A t p‖ ≤ Mj p) (hMx : ∀ p, Mj p ≤ Mx) (c : ℤˣ) :
    Continuous (fun t => Apm c (A t)) ∧ ∃ C, ∀ t, ‖Apm c (A t)‖ ≤ C := by
  have t1 : ∀ t p, ‖mu p * A t p / (Real.sqrt (deg p) : ℂ)‖ ≤ Mj p := by
    intro t p
    have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
      rw [Real.one_le_sqrt]; exact_mod_cast (p.1.2.2.pos : 1 ≤ deg p)
    have hmu : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    calc ‖mu p‖ * ‖A t p‖ ≤ 1 * Mj p := mul_le_mul hmu (hb t p) (norm_nonneg _) zero_le_one
      _ ≤ Mj p * Real.sqrt (deg p) := by nlinarith [h0 p]
  have t2 : ∀ t p, ‖A t p * A t (bar p)‖ ≤ Mx * Mj p := by
    intro t p
    rw [norm_mul]
    calc ‖A t p‖ * ‖A t (bar p)‖ ≤ Mj p * Mx := mul_le_mul (hb t p) ((hb t _).trans (hMx _)) (norm_nonneg _) (h0 p)
      _ = Mx * Mj p := mul_comm _ _
  have hM2 : Summable fun p => Mx * Mj p := hM.mul_left Mx
  have c1 : Continuous fun t => ∑' p, mu p * A t p / (Real.sqrt (deg p) : ℂ) :=
    continuous_tsum (fun p => by fun_prop) hM fun p t => t1 t p
  have c2 : Continuous fun t => ∑' p, A t p * A t (bar p) :=
    continuous_tsum (fun p => (hA p).mul (hA _)) hM2 fun p t => t2 t p
  refine ⟨?_, ⟨Real.exp (‖(((c : ℤ) : ℂ))‖ * ∑' p, Mj p + (∑' p, Mx * Mj p) / 2), fun t => ?_⟩⟩
  · unfold Apm pr
    fun_prop
  · unfold Apm pr
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact tsum_of_norm_bounded hM.hasSum fun p => t1 t p
    · calc ‖(∑' p, A t p * A t (bar p)) / 2‖ = ‖∑' p, A t p * A t (bar p)‖ / 2 := by rw [norm_div]; norm_num
        _ ≤ (∑' p, Mx * Mj p) / 2 := by gcongr; exact tsum_of_norm_bounded hM2.hasSum fun p => t2 t p

end ArtinGaloisProofs.a12_s12
