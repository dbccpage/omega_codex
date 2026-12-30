import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ConfigurationDensityBound
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AsaiFamilyMasses

theorem int_one_add (D : ℝ) (hD : 1 < D) : Integrable fun t : ℝ => (1 + |t|) ^ (-D) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := D) (by simp; linarith)
  simpa [Real.norm_eq_abs] using h

set_option maxHeartbeats 800000 in
theorem tsum_configuration_lintegral_le {B : Base} (r' R : ℕ) (hr'R : r' ≤ R) (hrk1 : ∀ ρ, 1 ≤ B.rank ρ) (hc1 : ∀ ρ, 1 ≤ B.cond ρ)
    (C K : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ Q ≥ (1 : ℝ), {ρ | B.rank ρ ≤ R ∧ B.cond ρ ≤ Q}.Finite ∧
      ({ρ | B.rank ρ ≤ R ∧ B.cond ρ ≤ Q}.ncard : ℝ) ≤ K * Q ^ C)
    (D : ℝ) (hD1 : 1 < D) (hDC : C < D) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (Z : ℝ) (G : (c : Cf B r') → (Fin c.1 → ℝ) → ℝ), 0 ≤ Z →
      (∀ c t, G c t ≤ Z * ∏ a, (B.cond (c.2.1 a) * (1 + |t a|)) ^ (-D)) →
      ∑' c : Cf B r', ∫⁻ t, ENNReal.ofReal (G c t) ≤ ENNReal.ofReal (K₁ * Z) := by
  set I_D : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-D)
  have hI : 0 ≤ I_D := integral_nonneg fun t => by positivity
  have hsum := count_summable B.rank B.cond hc1 R C K hC hcount D hDC
  set S : ℝ := I_D * ∑' ρ, (if B.rank ρ ≤ R then B.cond ρ ^ (-D) else 0)
  have hS : 0 ≤ S := mul_nonneg hI (tsum_nonneg fun ρ => by
    split
    · exact Real.rpow_nonneg (by linarith [hc1 ρ]) _
    · exact le_refl 0)
  refine ⟨∑ m ∈ Finset.range (r' + 1), S ^ m, Finset.sum_nonneg fun m _ => pow_nonneg hS _, fun Z G hZ hG => ?_⟩
  set w : B.Form → ℝ≥0∞ := fun ρ => ENNReal.ofReal (I_D * (if B.rank ρ ≤ R then B.cond ρ ^ (-D) else 0))
  have hw : ∑' ρ, w ρ = ENNReal.ofReal S := by
    simp only [w, S]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ρ => mul_nonneg hI (by
      split
      · exact Real.rpow_nonneg (by linarith [hc1 ρ]) _
      · exact le_refl 0)) (hsum.mul_left I_D), tsum_mul_left]
  have hone : ∀ c : Cf B r', ∫⁻ t, ENNReal.ofReal (G c t) ≤ ENNReal.ofReal Z * ∏ a, w (c.2.1 a) := by
    intro c
    have hrk : ∀ a, B.rank (c.2.1 a) ≤ R := by
      intro a
      have : B.rank (c.2.1 a) ≤ r' :=
        calc B.rank (c.2.1 a) ≤ ∑ b, B.rank (c.2.1 b) :=
              Finset.single_le_sum (f := fun b => B.rank (c.2.1 b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          _ = r' := c.2.2
      omega
    set g : Fin c.1 → ℝ → ℝ := fun a t => B.cond (c.2.1 a) ^ (-D) * (1 + |t|) ^ (-D)
    have hgi : ∀ a, Integrable (g a) := fun a => (int_one_add D hD1).const_mul _
    have hge : ∀ a t, (B.cond (c.2.1 a) * (1 + |t|)) ^ (-D) = g a t := fun a t =>
      Real.mul_rpow (by linarith [hc1 (c.2.1 a)]) (by positivity)
    have hprod0 : Integrable (fun t : Fin c.1 → ℝ => ∏ a, g a (t a)) (Measure.pi fun _ => volume) :=
      Integrable.fintype_prod hgi
    have hprod : Integrable (fun t : Fin c.1 → ℝ => ∏ a, g a (t a)) := by rw [volume_pi]; exact hprod0
    have hnn : ∀ t : Fin c.1 → ℝ, 0 ≤ Z * ∏ a, g a (t a) := fun t =>
      mul_nonneg hZ (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (by linarith [hc1 (c.2.1 a)]) _) (by positivity))
    calc ∫⁻ t, ENNReal.ofReal (G c t) ≤ ∫⁻ t : Fin c.1 → ℝ, ENNReal.ofReal (Z * ∏ a, g a (t a)) := by
          refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
          refine le_trans (hG c t) (le_of_eq ?_)
          congr 1
          exact Finset.prod_congr rfl fun a _ => hge a (t a)
      _ = ENNReal.ofReal (∫ t : Fin c.1 → ℝ, Z * ∏ a, g a (t a)) := by
          have hi : Integrable (fun t : Fin c.1 → ℝ => Z * ∏ a, g a (t a)) := hprod.const_mul Z
          have hn : (0 : (Fin c.1 → ℝ) → ℝ) ≤ᵐ[volume] fun t : Fin c.1 → ℝ => Z * ∏ a, g a (t a) :=
            Eventually.of_forall hnn
          rw [ofReal_integral_eq_lintegral_ofReal hi hn]
      _ = ENNReal.ofReal Z * ∏ a, w (c.2.1 a) := by
          rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_mul hZ,
            ENNReal.ofReal_prod_of_nonneg (fun a _ => integral_nonneg fun t => mul_nonneg
              (Real.rpow_nonneg (by linarith [hc1 (c.2.1 a)]) _) (by positivity))]
          congr 1
          refine Finset.prod_congr rfl fun a _ => ?_
          simp only [w, g, if_pos (hrk a)]
          rw [integral_const_mul, mul_comm]
  calc ∑' c : Cf B r', ∫⁻ t, ENNReal.ofReal (G c t) ≤ ∑' c : Cf B r', ENNReal.ofReal Z * ∏ a, w (c.2.1 a) :=
        ENNReal.tsum_le_tsum hone
    _ = ∑' (m : Fin (r' + 1)), ∑' π : {π : Fin m → B.Form // ∑ a, B.rank (π a) = r'}, ENNReal.ofReal Z * ∏ a, w (π.1 a) :=
        ENNReal.tsum_sigma' _
    _ ≤ ∑' (m : Fin (r' + 1)), ∑' π : Fin m → B.Form, ENNReal.ofReal Z * ∏ a, w (π a) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun π : Fin m → B.Form => ENNReal.ofReal Z * ∏ a, w (π a))
    _ = ∑' (m : Fin (r' + 1)), ENNReal.ofReal Z * (ENNReal.ofReal S) ^ (m : ℕ) := by
        refine tsum_congr fun m => ?_
        rw [ENNReal.tsum_mul_left, tsum_pi_prod, hw]
    _ = ENNReal.ofReal ((∑ m ∈ Finset.range (r' + 1), S ^ m) * Z) := by
        rw [tsum_fintype, ← Finset.mul_sum, mul_comm, ENNReal.ofReal_mul (Finset.sum_nonneg fun m _ => pow_nonneg hS _)]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => pow_nonneg hS _)]
        rw [Fin.sum_univ_eq_sum_range (fun m => ENNReal.ofReal S ^ m)]
        exact Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_pow hS m).symm

end ArtinGaloisProofs.a12_s4
