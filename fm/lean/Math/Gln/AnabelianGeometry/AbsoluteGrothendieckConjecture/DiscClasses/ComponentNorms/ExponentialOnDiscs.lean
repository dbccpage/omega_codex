import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.PadicAbsoluteValue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ}

theorem normLe_exp_and_exp_sub_one (np : ‖(p : CC)‖ = (p : ℝ)⁻¹) {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (y : Fin (m + 1) → CC) (κ : ℝ) (h0 : 0 ≤ κ) (h1 : κ < 1) (hy : ∀ i, r i * ‖y i‖ ≤ κ * expConvergenceRadius p) :
    HasGaussNormLe r (ex y) 1 ∧ HasGaussNormLe r (ex y - 1) κ := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  refine ⟨gaussLe_expSeries_one (extendsPadicNorm_of_norm_prime_eq_inv np) hr fun i => (hy i).trans_lt ?_, Le_ex_sub_one (extendsPadicNorm_of_norm_prime_eq_inv np) hr h0 h1 hy⟩
  nlinarith

theorem mul_norm_sub_lt_expConvergenceRadius_trans {R : ℝ} (hR : 0 ≤ R) {x y z : CC} (h1 : R * ‖x - y‖ < expConvergenceRadius p)
    (h2 : R * ‖y - z‖ < expConvergenceRadius p) : R * ‖x - z‖ < expConvergenceRadius p := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rw [sub_add_sub_cancel] at this
  calc R * ‖x - z‖ ≤ R * max ‖x - y‖ ‖y - z‖ := mul_le_mul_of_nonneg_left this hR
    _ = max (R * ‖x - y‖) (R * ‖y - z‖) := mul_max_of_nonneg _ _ hR
    _ < expConvergenceRadius p := max_lt h1 h2

theorem mul_norm_sub_lt_expConvergenceRadius_symm {R : ℝ} {x y : CC} (h1 : R * ‖x - y‖ < expConvergenceRadius p) : R * ‖y - x‖ < expConvergenceRadius p := by
  rwa [norm_sub_rev]

theorem additive_map_p_pow_smul {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) (k : ℕ)
    (a : Fin h → ℤ_[p]) : β ((p : ℤ_[p]) ^ k • a) = ((p ^ k : ℕ) : CC) * β a := by
  let F : (Fin h → ℤ_[p]) →+ CC := AddMonoidHom.mk' β hβ
  have e : (p : ℤ_[p]) ^ k • a = (p ^ k) • a := by
    funext l
    simp [nsmul_eq_mul]
  rw [e]
  change F ((p ^ k) • a) = _
  rw [map_nsmul, nsmul_eq_mul]
  rfl

theorem exists_p_pow_norm_lt_expConvergenceRadius {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} (hR : Rg β r) :
    ∃ k : ℕ, ∀ i a, r i * ‖β i ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨C, hC⟩ := hR.bdd
  have hr : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le
  set R : ℝ := ∑ i, r i
  have hRi : ∀ i, r i ≤ R := fun i =>
    Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ i)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => hr j
  set C' := max C 0
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hD : 0 < R * C' + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hom hD) hq1
  refine ⟨k, fun i a => ?_⟩
  rw [additive_map_p_pow_smul (hR.add i) k a, norm_mul, Nat.cast_pow, norm_pow, hR.np]
  have hb : ‖β i a‖ ≤ C' := (hC i a).trans (le_max_left _ _)
  have hpk : 0 ≤ (p : ℝ)⁻¹ ^ k := pow_nonneg hq0 k
  have e1 : r i * ((p : ℝ)⁻¹ ^ k * ‖β i a‖) ≤ (R * C') * (p : ℝ)⁻¹ ^ k := by
    have := mul_le_mul (hRi i) hb (norm_nonneg _) hR0
    nlinarith
  have e2 : (R * C' + 1) * (p : ℝ)⁻¹ ^ k < expConvergenceRadius p := by
    rw [lt_div_iff₀ hD] at hk
    linarith
  nlinarith
