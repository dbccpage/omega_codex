import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.OrthogonalIntegralContinuity
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem dom (hN : 0 < N) {κ : ℕ} (hκ : N * N < κ) {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {C : ℝ}
    (hC : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) :
    ∃ D : StrictUpperRealCoordinates N → ℝ, Integrable D ∧ ∀ (k : UnitaryMatrixGroup N) (b : StrictUpperRealCoordinates N),
      ‖Φ ((k : Matrix (Fin N) (Fin N) ℂ)⁻¹ * ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) *
        (k : Matrix (Fin N) (Fin N) ℂ).map conj)‖ ≤ D b := by
  have hmap : ∀ A B : Matrix (Fin N) (Fin N) ℂ, (A * B).map conj = A.map conj * B.map conj :=
    fun A B => Matrix.map_mul
  have hone : (1 : Matrix (Fin N) (Fin N) ℂ).map conj = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hcc : ∀ A : Matrix (Fin N) (Fin N) ℂ, (A.map conj).map conj = A := fun A => by ext i j; simp
  let K : ℝ := ((N : ℝ) * N) * ((N : ℝ) * N)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  let C₀ := max C 0 * (2 * K) ^ (κ : ℝ)
  refine ⟨fun b => C₀ * (1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates (N := N) b‖) ^ (-(κ : ℝ)), ?_, fun k b => ?_⟩
  · refine Integrable.const_mul ?_ _
    refine ArtinGaloisProofs.a5_l2i.triangularCoords_pres.integrable_comp_of_integrable (integrable_one_add_norm ?_)
    rw [Module.finrank_fintype_fun_eq_card]
    have : Fintype.card (ArtinGaloisProofs.a5_l2i.Idx N) ≤ N * N :=
      (Fintype.card_subtype_le _).trans (le_of_eq (by simp))
    exact_mod_cast lt_of_le_of_lt this hκ
  · set a := (k : Matrix (Fin N) (Fin N) ℂ) with ha'
    have ha : IsUnit a.det := ArtinGaloisProofs.UnitaryAverageTestFunction.u_det k
    have ha1 : a.map conj * a⁻¹.map conj = 1 := by rw [← hmap, mul_nonsing_inv _ ha, hone]
    set u := ArtinGalois.EllipticWhittakerLocal.uB b with hu'
    have huu : IsUnit u.det := ArtinGaloisProofs.a5_l2i.isUnit_det_unipotent b
    set s := a⁻¹ * (u⁻¹ * u.map conj) * a.map conj with hs
    have hss : s * s.map conj = 1 := by
      rw [hs]; simp only [hmap, hcc, mul_assoc]
      rw [← mul_assoc (a.map conj), ha1, one_mul, ← mul_assoc (u.map conj), ← hmap,
        mul_nonsing_inv _ huu, hone, one_mul, ← mul_assoc u⁻¹, nonsing_inv_mul _ huu, one_mul,
        nonsing_inv_mul _ ha]
    refine (hC s hss).trans ?_
    have hrec : u⁻¹ * u.map conj = a * s * a⁻¹.map conj := by
      simp only [hs, mul_assoc, ha1, mul_one]
      rw [← mul_assoc, mul_nonsing_inv _ ha, one_mul]
    have hK1 : ArtinGalois.KA.entrywiseNorm a ≤ (N : ℝ) * N :=
      mnorm_le_of_entries fun i j => entry_norm_bound_of_unitary k.2 i j
    have hK2 : ArtinGalois.KA.entrywiseNorm (a⁻¹.map conj) ≤ (N : ℝ) * N := mnorm_le_of_entries fun i j => inv_map_entry k i j
    have hle : 1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates b‖ ≤ 2 * K * ArtinGalois.KA.entrywiseNorm s := by
      refine (ArtinGaloisProofs.a5_l2i.low hN b).trans ?_
      rw [hrec, mul_assoc 2 K]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      calc _ ≤ ArtinGalois.KA.entrywiseNorm (a * s) * ArtinGalois.KA.entrywiseNorm (a⁻¹.map conj) := ArtinGaloisProofs.a5_l2i.mnorm_mul _ _
        _ ≤ ArtinGalois.KA.entrywiseNorm a * ArtinGalois.KA.entrywiseNorm s * ArtinGalois.KA.entrywiseNorm (a⁻¹.map conj) :=
            mul_le_mul_of_nonneg_right (ArtinGaloisProofs.a5_l2i.mnorm_mul _ _) (ArtinGaloisProofs.a5_l2i.mnorm_nonneg _)
        _ ≤ ((N : ℝ) * N) * ArtinGalois.KA.entrywiseNorm s * ((N : ℝ) * N) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hK1 (ArtinGaloisProofs.a5_l2i.mnorm_nonneg s)) hK2
              (ArtinGaloisProofs.a5_l2i.mnorm_nonneg _) (mul_nonneg (by positivity) (ArtinGaloisProofs.a5_l2i.mnorm_nonneg s))
        _ = K * ArtinGalois.KA.entrywiseNorm s := by ring
    have ht : 0 < 1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates b‖ := by positivity
    have hs0 : 0 < ArtinGalois.KA.entrywiseNorm s := by
      rcases (ArtinGaloisProofs.a5_l2i.mnorm_nonneg s).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hle; linarith
    have hK : 0 < 2 * K := by positivity
    have h3 : (2 * K * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) ≤ (1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates b‖) ^ (-(κ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht hle (neg_nonpos.2 (Nat.cast_nonneg κ))
    calc C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) ≤ max C 0 * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs0.le _)
      _ = C₀ * (2 * K * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) := by
          simp only [C₀, Real.mul_rpow hK.le hs0.le]
          rw [mul_assoc, ← mul_assoc ((2 * K) ^ (κ : ℝ)), ← Real.rpow_add hK, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hK.le _))

end ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
