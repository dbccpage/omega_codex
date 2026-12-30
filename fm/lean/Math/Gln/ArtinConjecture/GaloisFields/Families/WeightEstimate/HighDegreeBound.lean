import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.LowDegreeBound
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem high_bound {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (θ : ℝ) (F : Finset B.P)
    (a : B.P → ℂ) (Z K1 : ℝ) (hZ : ∑ p ∈ F, ((nm p : ℕ) : ℝ) ^ (-θ) ≤ Z) (hK1 : ∑ τ, W.mass i τ ≤ K1) :
    ∑ τ, W.mass i τ * ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2 ≤
      K1 * ((W.N + 1) ^ 2 * Z) * ∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  have hxb : ∀ p g, ‖W.x i p g‖ ≤ W.N + 1 := fun p g => ((hP.2 i).2.2.1 p g).2
  have hmass : ∀ τ, 0 ≤ W.mass i τ := fun τ => hW.a5.pos i τ
  have hnm : ∀ p : B.P, 0 < ((nm p : ℕ) : ℝ) := fun p => by
    have := (((ArtinGalois.MeanValueTheory.basicEstimates_holds).1.1 B.toPlaces hW.pl).1 p).2.2.2
    exact_mod_cast (by omega : 0 < nm p)
  have hcs : (∑ p ∈ F, ‖a p‖) ^ 2 ≤ (∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) * Z := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun p => ‖a p‖ * ((nm p : ℕ) : ℝ) ^ (θ / 2))
      (fun p => ((nm p : ℕ) : ℝ) ^ (-(θ / 2)))
    have e1 : ∀ p ∈ F, ‖a p‖ * ((nm p : ℕ) : ℝ) ^ (θ / 2) * ((nm p : ℕ) : ℝ) ^ (-(θ / 2)) = ‖a p‖ := fun p _ => by
      rw [mul_assoc, ← Real.rpow_add (hnm p), add_neg_cancel, Real.rpow_zero, mul_one]
    have e2 : ∀ p ∈ F, (‖a p‖ * ((nm p : ℕ) : ℝ) ^ (θ / 2)) ^ 2 = ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ := fun p _ => by
      rw [mul_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (hnm p).le]; norm_num
    have e3 : ∀ p ∈ F, (((nm p : ℕ) : ℝ) ^ (-(θ / 2))) ^ 2 = ((nm p : ℕ) : ℝ) ^ (-θ) := fun p _ => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hnm p).le]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    exact h.trans (mul_le_mul_of_nonneg_left hZ (Finset.sum_nonneg fun p _ => by positivity))
  have hpt : ∀ g, ‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 ≤ (W.N + 1) ^ 2 * ((∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) * Z) := by
    intro g
    have h1 : ‖∑ p ∈ F, a p * W.x i p g‖ ≤ (W.N + 1) * ∑ p ∈ F, ‖a p‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hxb p g) (norm_nonneg _)
    have h0 : 0 ≤ ‖∑ p ∈ F, a p * W.x i p g‖ := norm_nonneg _
    calc ‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 ≤ ((W.N + 1) * ∑ p ∈ F, ‖a p‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (W.N + 1) ^ 2 * (∑ p ∈ F, ‖a p‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (by positivity)
  have hSZ : 0 ≤ (W.N + 1 : ℝ) ^ 2 * ((∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) * Z) := by
    have : 0 ≤ Z := le_trans (Finset.sum_nonneg fun p _ => by positivity) hZ
    have : 0 ≤ ∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ := Finset.sum_nonneg fun p _ => by positivity
    positivity
  calc ∑ τ, W.mass i τ * ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2
      ≤ ∑ τ, W.mass i τ * ((W.N + 1) ^ 2 * ((∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) * Z)) :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hpt _) (hmass τ)
    _ = (∑ τ, W.mass i τ) * ((W.N + 1) ^ 2 * ((∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) * Z)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ K1 * ((W.N + 1) ^ 2 * ((∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) * Z)) :=
        mul_le_mul_of_nonneg_right hK1 hSZ
    _ = _ := by ring

end ArtinGaloisProofs.TraceWeightEstimate
