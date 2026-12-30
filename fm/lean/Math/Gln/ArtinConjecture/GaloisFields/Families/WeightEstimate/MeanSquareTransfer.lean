import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.CoefficientSum
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem two_Y_le (X : ℝ) (hX : 4 ≤ X) (A A' : ℕ) (hA : A + 1 ≤ A') :
    2 * X ^ ((A : ℝ) / 2) ≤ X ^ ((A' : ℝ) / 2) := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hAA : ((A + 1 : ℕ) : ℝ) ≤ A' := by exact_mod_cast hA
  have h1 : X ^ (((A + 1 : ℕ) : ℝ) / 2) ≤ X ^ ((A' : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h2 : X ^ (((A + 1 : ℕ) : ℝ) / 2) = X ^ ((A : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hX0]; congr 1; push_cast; ring
  have h3 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := this.symm
      _ ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h4 : 0 ≤ X ^ ((A : ℝ) / 2) := Real.rpow_nonneg hX0.le _
  rw [h2] at h1
  nlinarith

set_option maxHeartbeats 800000 in
theorem meanSquare_of_primeSumMeanSquareBound (hAx : ArtinGaloisProofs.TraceWeightEstimate.AxT) (hW : ArtinGaloisProofs.TraceWeightEstimate.PrimeSumMeanSquareBound) : ArtinGaloisProofs.TraceWeightEstimate.WeightEstimateFirstStep := by
  intro hWU hWS hMSh hPl hA3 hA4 hSubgroupTreeOfCharts k _ _ hS T hb Δ ϑ β A hβ hϑ hBd hSum hA A₀
  obtain ⟨A₀x, hAx'⟩ := hAx hMSh hPl hA3 hA4 k hS T hb
  refine ⟨max (max A₀ A₀x) (A + 1), le_max_of_le_left (le_max_left _ _), le_max_of_le_right (by omega), ?_⟩
  obtain ⟨Cm, hAx''⟩ := hAx' _ (le_max_of_le_left (le_max_right _ _))
  refine ⟨Cm, fun C₁ C hC₁ hCm hC1 => ?_⟩
  obtain ⟨N₁, hAx3⟩ := hAx'' C₁ C hC₁ hCm
  obtain ⟨N₂, hMW⟩ := hW hWU hWS ⟨max (max A₀ A₀x) (A + 1), C₁, C⟩ β hβ
  refine ⟨max N₁ N₂, fun n hn => ⟨0, fun Tw gc D hN _ hgc hgd hA5 => ?_⟩⟩
  have hAxW := hAx3 Tw n gc D hN (by omega) hgc hA5
  obtain ⟨K, T₀, hK, hT⟩ := hMW (base T) (worldOfWeightMass T Tw n gc D) (by show N₂ ≤ 2 * n + 1; omega) hAxW
  obtain ⟨e₀, he₀⟩ := T_large Tw (max T₀ 4)
  refine ⟨K * ∑' p, ‖term Δ Δ (-(8 * β : ℝ)) p‖, e₀, fun i hi u hu => ?_⟩
  have hTi : max T₀ 4 ≤ Tw.T i.1 := he₀ i.1 hi
  have hXW : (worldOfWeightMass T Tw n gc D).X i = Tw.X i.1 := by
    show Tw.T i.1 ^ (2 * n + 1) = Tw.T i.1 ^ Tw.N
    rw [hN]
  have hX4 : 4 ≤ Tw.X i.1 := by
    show 4 ≤ Tw.T i.1 ^ Tw.N
    have h1 : 1 ≤ Tw.T i.1 := by linarith [le_max_right T₀ 4]
    calc (4 : ℝ) ≤ Tw.T i.1 := le_trans (le_max_right _ _) hTi
      _ = Tw.T i.1 ^ 1 := (pow_one _).symm
      _ ≤ Tw.T i.1 ^ Tw.N := pow_le_pow_right₀ h1 (by omega)
  have hbound := hT i (show T₀ ≤ Tw.T i.1 from le_trans (le_max_left _ _) hTi)
    (truncatedCoefficient Tw Δ (Tw.X i.1 ^ ((A : ℝ) / 2)) u) (truncatedCoefficient_supp hPl Tw Δ _ u) (by
      intro p hp
      have ha : truncatedCoefficient Tw Δ (Tw.X i.1 ^ ((A : ℝ) / 2)) u p ≠ 0 := hp
      unfold truncatedCoefficient at ha
      split_ifs at ha with hc
      · refine ⟨fun h => hc.1 ((ArtinGaloisProofs.g1true.wOf_mem_iff Tw p).1 h), ?_⟩
        rw [hXW]
        exact (mul_le_mul_of_nonneg_left hc.2 (by norm_num)).trans
          (two_Y_le _ hX4 A _ (le_max_right _ _))
      · exact absurd rfl ha)
  let _ : Fintype (Mem Tw i) := (worldOfWeightMass T Tw n gc D).fin i
  rw [finsum_eq_sum_of_fintype]
  refine le_trans (le_of_eq ?_) (hbound.trans (mul_le_mul_of_nonneg_left
    (truncatedCoefficient_sum hPl Tw Δ _ u β β hu (by linarith) hSum) hK.le))
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hp_eq hPl hMSh hb T Tw n gc D hN i τ Δ _ u]
  rfl

end ArtinGaloisProofs.TraceWeightEstimate
