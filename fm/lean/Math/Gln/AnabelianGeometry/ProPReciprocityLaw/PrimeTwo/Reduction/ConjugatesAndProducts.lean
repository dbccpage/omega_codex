import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionCriterion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Products

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix Family Family.Varieties Real
open Reduction.Fock (toReal toReal_apply)

variable {K : Type} [NormedField K] (ι : ℂ →+* K) {g g' : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {σ : ℂ ≃+* ℂ}

variable {ι} in
theorem GoodReduction.prod {Ω' : Matrix (Fin g') (Fin g') ℂ} (good : GoodReduction ι Ω)
    (good' : GoodReduction ι Ω') (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω') :
    GoodReduction ι (Varieties.prod Ω Ω') := by
  intro x y
  obtain ⟨m, hm⟩ := good (x ∘ prodIndex g g' ∘ .inl) (y ∘ prodIndex g g' ∘ .inl)
  obtain ⟨m', hm'⟩ := good' (x ∘ prodIndex g g' ∘ .inr) (y ∘ prodIndex g g' ∘ .inr)
  obtain ⟨n, rfl, rfl⟩ := exists_components m m'
  refine ⟨n, ?_⟩
  simp only [thetaAbs, theta_prod hΩ hΩ', ι.map_mul, norm_mul]
  exact mul_le_mul hm hm' (norm_nonneg _) (norm_nonneg _)

namespace Tropical
variable (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω') (hσ : ∀ z, ‖ι (σ z)‖ = ‖ι z‖)
  (k : IsConjugate σ Ω Ω')
include hΩ hΩ' hσ k

theorem exists_thetaAbs_eq_mul : ∃ c ≥ 0, (∀ β, ‖ι (null Ω β)‖ = c * ‖ι (null Ω' β)‖) ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : Matrix (Fin (g + g)) (Fin (g + g)) ℤ,
      ∀ (x : Fin (g + g) → ℚ) (m : Fin (g + g) → ℤ), N • x = Int.cast ∘ m →
        Carries σ Ω Ω' (toReal x) (toReal (U.map Int.cast *ᵥ x)) ∧
          thetaAbs ι Ω x = c * thetaAbs ι Ω' (U.map Int.cast *ᵥ x) := by
  obtain ⟨c, H⟩ := exists_matrix_level hΩ hΩ' k
  refine ⟨‖ι c‖, norm_nonneg _, fun β => ?_, fun N hN => (H N hN).imp fun U hU x m hm => ?_⟩
  · obtain ⟨U, hU, -⟩ := H 1 one_ne_zero
    have : σ (null Ω β) = c * null Ω' β := by simpa [null, ← Pi.zero_def] using congrFun (hU 0) β
    rw [← hσ, this, ι.map_mul, norm_mul]
  · obtain rfl : x = fun i => (m i / N : ℚ) := funext fun i =>
      eq_div_of_mul_eq (by positivity) (by simpa [mul_comm] using congrFun hm i)
    have : σ ∘ coord Ω (toReal fun i => m i / N) = c • coord Ω' (toReal (U.map Int.cast *ᵥ fun i => m i / N)) := by
      refine .trans (congrArg (σ ∘ coord Ω ·) ?_) ((hU.1 m).trans (congrArg (c • coord Ω' ·) ?_)) <;> ext <;>
        simp [toReal_apply, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    exact ⟨⟨c, this⟩, by simpa [thetaAbs, Profinite.coord_apply_zero, hσ] using congrArg (‖ι <| · 0‖) this⟩

variable [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ = 1)
include h₃

theorem mul_thetaSup_le {c : ℝ} (H : ∀ β, ‖ι (null Ω β)‖ = c * ‖ι (null Ω' β)‖) :
    c * thetaSup ι Ω' ≤ thetaSup ι Ω := by
  obtain ⟨c', -, H', law⟩ := exists_thetaAbs_eq_mul ι hΩ' hΩ (σ := σ⁻¹) (fun z => by rw [← hσ]; simp)
    (isConjugate_inv hΩ k)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (null_ne_zero hΩ)
  have one : c * c' = 1 := (mul_eq_right₀ (b := ‖ι (null Ω β)‖) (by simpa using hβ)).1
    (by rw [mul_assoc, ← H', ← H])
  obtain ⟨N, hN, m, hm⟩ := Reduction.exists_nsmul_eq_intCast (peak ι Ω')
  obtain ⟨U, hU⟩ := law N hN
  rw [← thetaAbs_peak ι h₃ hΩ', (hU _ m hm).2, ← mul_assoc, one, one_mul]
  exact thetaAbs_le_thetaSup ι h₃ hΩ _

theorem exists_carries_distSq_le (x : Fin (g + g) → ℚ) :
    ∃ x', Carries σ Ω Ω' (toReal x) (toReal x') ∧ distSq ι Ω' x' ≤ distSq ι Ω x := by
  obtain ⟨c, hc, H, law⟩ := exists_thetaAbs_eq_mul ι hΩ hΩ' hσ k
  obtain ⟨N, hN, m, hm⟩ := Reduction.exists_nsmul_eq_intCast x
  replace hm (i) : (m i : ℚ) = N * x i := by simpa using (congrFun hm i).symm
  obtain ⟨U, hU⟩ := law (6 * N) (by positivity)
  have le (y : Fin (g + g) → ℚ) (l : Fin (g + g) → ℤ) (hl : ∀ i, l i = 2 * N * y i) :
      tropicalTheta ι Ω' (U.map Int.cast *ᵥ y) ≤ tropicalTheta ι Ω y := by
    have : divisionMax 3 (thetaAbs ι Ω) y ≤ c * divisionMax 3 (thetaAbs ι Ω') (U.map Int.cast *ᵥ y) := ciSup_le fun n => by
      rw [(hU _ (fun i => l i + 2 * N * n i) (by ext; simp [hl]; ring)).2, mulVec_smul, mulVec_add,
        show U.map Int.cast *ᵥ (Int.cast ∘ n : _ → ℚ) = Int.cast ∘ (U *ᵥ n) from
          (funext ((Int.castRingHom ℚ).map_mulVec U n)).symm]
      exact mul_le_mul_of_nonneg_left ((isPeriodic_thetaAbs ι Ω').apply_division_le_divisionMax 3 _ _) hc
    grw [divisionMax_three ι h₃ hΩ, divisionMax_three ι h₃ hΩ', ← mul_assoc, mul_thetaSup_le ι hΩ hΩ' hσ k h₃ H] at this
    rw [mul_le_mul_iff_right₀ (thetaSup_pos ι h₃ hΩ), exp_le_exp] at this
    linarith
  obtain ⟨n, zero⟩ := exists_tropicalTheta_eq_zero ι h₃ hΩ
  have zero' := le_antisymm ((le _ (N • n) fun i => by simp; ring).trans_eq zero)
    ((isTriadic_tropicalTheta ι h₃ hΩ').nonneg _)
  refine ⟨_, (hU x (6 • m) (by ext; simp [hm]; ring)).1, ?_⟩
  rw [← tropicalTheta_add_of_eq_zero ι h₃ hΩ zero, ← tropicalTheta_add_of_eq_zero ι h₃ hΩ' zero', ← mulVec_add]
  exact le _ (2 • m + N • n) fun i => by simp [hm]; ring

theorem distSq_le_of_carries {x x' : Fin (g + g) → ℚ} (h : Carries σ Ω Ω' (toReal x) (toReal x')) :
    distSq ι Ω' x' ≤ distSq ι Ω x := by
  obtain ⟨y, hy, le⟩ := exists_carries_distSq_le ι hΩ hΩ' hσ k h₃ x
  obtain ⟨m, hm⟩ := (coord_eq_smul_iff hΩ' _ _).1 (Profinite.proportional_of_carries hΩ h hy)
  simp only [toReal_apply, sub_eq_iff_eq_add'] at hm
  exact ((isTriadic_distSq ι h₃ hΩ').periodic.eq (4 * m ·) fun i => mod_cast hm i).trans_le le

theorem distSq_eq_of_carries {x x' : Fin (g + g) → ℚ} (h : Carries σ Ω Ω' (toReal x) (toReal x')) :
    distSq ι Ω' x' = distSq ι Ω x :=
  le_antisymm (distSq_le_of_carries ι hΩ hΩ' hσ k h₃ h) <|
    distSq_le_of_carries ι hΩ' hΩ (σ := σ⁻¹) (fun z => by rw [← hσ]; simp) (isConjugate_inv hΩ k) h₃
      (proportional_inv (coord_ne_zero hΩ _) h)

theorem goodReduction_of_isConjugate (good : GoodReduction ι Ω') : GoodReduction ι Ω :=
  (goodReduction_iff_distSq ι h₃ hΩ).2 fun x => (exists_carries_distSq_le ι hΩ hΩ' hσ k h₃ x).elim fun _ h =>
    (distSq_eq_of_carries ι hΩ hΩ' hσ k h₃ h.1).symm.trans ((goodReduction_iff_distSq ι h₃ hΩ').1 good _)

end Tropical

theorem goodReductionOfConjugate [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ = 1) : GoodReductionOfConjugate ι :=
  fun _ _ _ σ hΩ hΩ' hσ k =>
    ⟨Tropical.goodReduction_of_isConjugate ι hΩ' hΩ (σ := σ⁻¹) (fun z => by rw [← hσ]; simp)
      (isConjugate_inv hΩ k) h₃, Tropical.goodReduction_of_isConjugate ι hΩ hΩ' hσ k h₃⟩

end MainClauses.AnabelianReciprocity.ProP.Two
