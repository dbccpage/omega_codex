import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.NonEigenvectorLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.AdaptedRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.MatrixPowers

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.S
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra Matrix
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def fv {h : ℕ} (a : Fin h → ℤ_[p]) : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p] where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a x y
  map_smul' c x := by simp [dotProduct_smul]

lemma linear_form_apply_eq_dotProduct {h : ℕ} (a x : Fin h → ℤ_[p]) : fv a x = a ⬝ᵥ x := rfl

lemma dot_bound {h : ℕ} (a R : Fin h → ℤ_[p]) (B : ℝ) (hB : 0 ≤ B) (hR : ∀ i, ‖R i‖ ≤ B) :
    ‖a ⬝ᵥ R‖ ≤ B := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hR i)

lemma pow_near_one (k t : ℕ) (b : ℤ_[p]) (hb : ‖b - 1‖ ≤ (p : ℝ) ^ (-((k : ℤ) + 2))) :
    ‖b ^ t - 1‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 2)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hb' : ‖b - 1‖ ≤ (p : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by push_cast; exact hb
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hb')
  have hbe : b = 1 + (p : ℤ_[p]) ^ (k + 2) * β := by rw [mul_comm, hβ]; ring
  have h3 := mat3 p 1 (β • (1 : Module.End ℤ_[p] (Lat p (Fin 1)))) k t (fun _ => 1) 0
  have hOne : One p (k + 2) (β • (1 : Module.End ℤ_[p] (Lat p (Fin 1)))) = b • 1 := by
    rw [AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One, hbe, smul_smul, add_smul, one_smul, mul_comm]
  rw [hOne, smul_pow, one_pow] at h3
  simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h3
  have e : b ^ t - 1 = (b ^ t - 1 - (t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2) * β) +
      (t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2) * β := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h3.trans ?_) ?_)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply zpow_le_zpow_right₀ hp1; omega
  · rw [norm_mul, norm_mul, PadicInt.norm_p_pow]
    calc ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) * ‖β‖
        ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ = _ := by rw [mul_one]; push_cast; ring_nf

lemma iter_P {h h' : ℕ} (P : Lat p (Fin h') →ₗ[ℤ_[p]] Lat p (Fin h))
    (ΦY : Module.End ℤ_[p] (Lat p (Fin h'))) (N : Module.End ℤ_[p] (Lat p (Fin h))) (b : ℤ_[p])
    (hP : ∀ y, P (ΦY y) = N (P y)) (t : ℕ) (x : Lat p (Fin h')) :
    P (((b • ΦY) ^ t) x) = b ^ t • (N ^ t) (P x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ' (b • ΦY), Module.End.mul_apply, LinearMap.smul_apply, map_smul, hP, ih, map_smul,
      smul_smul, pow_succ' b, pow_succ' N, Module.End.mul_apply]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.S
