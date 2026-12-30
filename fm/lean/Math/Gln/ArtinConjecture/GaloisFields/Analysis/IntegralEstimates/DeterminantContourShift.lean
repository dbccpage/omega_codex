import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.MultivariableStripBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Polynomial
noncomputable section
namespace ArtinGaloisProofs.DeterminantLineShift
open ArtinGalois.AW

def ex (d : ℕ) {h : ℕ} (c : Fin h) : ℕ := if (c : ℕ) < d then c else c - d

theorem det_expand {h d : ℕ} (hvdm : ArtinGalois.A9.Vdm) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = d)
    (z : Fin h → ℂ) :
    (Matrix.vandermonde fun k => exp (z k)).det = ∑ σ : Equiv.Perm (Fin h),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((∏ k, exp ((ex d (σ.symm k) : ℂ) * z k)) *
        ∏ k ∈ Finset.univ.filter (fun k => d ≤ (σ.symm k : ℕ)), p.eval (exp (z k))) := by
  rw [hvdm h p (fun k => exp (z k)) hp, Matrix.det_apply', hd]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Fintype.prod_equiv σ _ _ fun k => ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, ex, Complex.exp_nat_mul]
  by_cases hk : (k : ℕ) < d
  · simp [hk]
  · simp [hk, not_lt.mp hk]

theorem card_moved (h d : ℕ) (σ : Equiv.Perm (Fin h)) :
    h ≤ (Finset.univ.filter (fun k : Fin h => d ≤ (σ.symm k : ℕ))).card + d := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin h))) (fun k : Fin h => d ≤ (σ.symm k : ℕ))
  have h2 : (Finset.univ.filter (fun k : Fin h => ¬ d ≤ (σ.symm k : ℕ))).card ≤ d := by
    refine (Finset.card_le_card_of_injOn (fun k => (σ.symm k : ℕ)) (fun k hk => ?_)
      fun x _ y _ hxy => σ.symm.injective (Fin.ext hxy)).trans (Finset.card_range d).le
    simpa using hk
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

end ArtinGaloisProofs.DeterminantLineShift

namespace ArtinGalois.MeanValueTheory
open ArtinGaloisProofs.DeterminantLineShift ArtinGalois.AW

theorem zMove_holds : LineShiftReduction := by
  intro _ hvdm h d r C hC0 hC
  refine ⟨(h.factorial : ℝ) * K1 h r, ?_⟩
  intro vdm a b Bd j p η F G hvd ha hab hb1 hj hp hdeg hη hG
  have hK : 0 ≤ K1 h r := mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_Kd h r)) _)
    (pow_nonneg Real.pi_pos.le _)
  have hBd : 0 ≤ Bd := by
    have h0 := ((hG ∅).2.1) (fun _ => (b : ℂ)) (fun k => by simp)
    have hp0 : 0 < ∏ _k : Fin h, (1 + ‖(b : ℂ)‖) ^ C := Finset.prod_pos fun _ _ => by positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) hp0
  have T : ∀ (A : Finset (Fin h)), h ≤ A.card + d → ∀ e : Fin h → ℕ, (∀ k, e k ≤ h) → _ :=
    fun A hA e he => term_bound hC ha hab hb1 hj hBd η hη A hA (G A) (hG A).1 (hG A).2.1
      (hG A).2.2.1 e he
  have hline : ∀ (A : Finset (Fin h)) (t : Fin h → ℝ), G A (L (fun _ => b) t) =
      F (L (fun _ => b) t) * ∏ k ∈ A, p.eval (exp (L (fun _ => b) t k)) :=
    fun A t => (hG A).2.2.2 _ fun k => by simp [L]
  cases vdm with
  | false =>
    have hd0 := hvd rfl
    have h1 := (T Finset.univ (by simp) (fun _ => 0) (fun _ => Nat.zero_le h)).2
    have hp1 : p = 1 := hp.natDegree_eq_zero.mp (hdeg.trans hd0)
    refine (le_of_eq ?_).trans (h1.trans ?_)
    · congr 2
      funext t
      simp only [hline, hp1, eval_one, Finset.prod_const_one, mul_one, A9.kz,
        Bool.false_eq_true, if_false, phi, Nat.cast_zero, Int.cast_zero, zero_mul,
        Complex.exp_zero, one_mul, Finset.prod_mul_distrib]
      rfl
    · gcongr
      exact le_mul_of_one_le_left hK (by exact_mod_cast h.factorial_pos)
  | true =>
    have he : ∀ (σ : Equiv.Perm (Fin h)) k, ex d (σ.symm k) ≤ h := fun σ k => by
      unfold ex; have := (σ.symm k).isLt; split_ifs <;> omega
    calc _ = ‖∫ t, ∑ σ : Equiv.Perm (Fin h), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ k, phi η (fun k => ex d (σ.symm k)) j k (L (fun _ => b) t k)) *
            G (Finset.univ.filter fun k => d ≤ (σ.symm k : ℕ)) (L (fun _ => b) t))‖ := by
          congr 2
          funext t
          simp only [A9.kz, if_true, det_expand hvdm p hp hdeg, hline, phi,
            Finset.prod_mul_distrib, Int.cast_zero, zero_mul, Complex.exp_zero,
            mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          unfold L
          ring
      _ ≤ ∑ _σ : Equiv.Perm (Fin h), K1 h r * Bd * Real.exp (a * j * h + (b - a) * j * d) := by
          rw [integral_finsetSum _ fun σ _ => ((T _ (card_moved h d σ) _ (he σ)).1).const_mul _]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
          rw [integral_const_mul, norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (T _ (card_moved h d σ) _ (he σ)).2
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
      _ = _ := by simp [Fintype.card_perm]; ring

end ArtinGalois.MeanValueTheory
