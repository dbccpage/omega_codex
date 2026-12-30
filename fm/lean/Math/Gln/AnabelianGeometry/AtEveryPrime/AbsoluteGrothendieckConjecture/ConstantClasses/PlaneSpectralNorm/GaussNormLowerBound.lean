import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.GaussNormLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.GaussNormUpperBound

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem norm_scalarMonomialBasePart_mul_atEveryPrime (d : Fin s.S.g →₀ ℕ) (i0 : ℕ) :
    ‖scalarMonomialBasePartAtEveryPrime s n d‖ * ((p : ℝ) ^ n * ‖s.S.vr‖) ^ d 0 * ((p : ℝ) ^ n) ^ (i0 + ∑ l : Fin s.S.e, d l.succ) =
      d.prod (s.S.rad · ^ ·) * ((p : ℝ) ^ n) ^ i0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : ((p : ℝ) ^ n) ≠ 0 := by positivity
  have hn : ‖(p : s.G.CC) ^ n‖ = ((p : ℝ) ^ n)⁻¹ := by rw [norm_pow, s.G.norm_p, inv_pow]
  have ht : ‖firstGaussVariable₂AtEveryPrime s‖ = 1 := norm_gaussVariable_eq_one₃_atEveryPrime s _
  rw [Finsupp.prod_pow, Fin.prod_univ_succ, scalarMonomialBasePartAtEveryPrime, norm_mul, norm_pow, norm_mul, hn, ht, norm_prod, pow_add,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [norm_pow ((p : s.G.CC) ^ n * _), norm_mul, hn, W4Base.rad, Fin.cons_zero, Fin.cons_succ]
  generalize (p : ℝ) ^ n = q at hq
  have e1 : (q⁻¹ * 1) ^ d 0 * (q * ‖s.S.vr‖) ^ d 0 = ‖s.S.vr‖ ^ d 0 := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : (∏ l : Fin s.S.e, (q⁻¹ * ‖s.S.vr' l‖) ^ d l.succ) * ∏ l : Fin s.S.e, q ^ d l.succ =
      ∏ l : Fin s.S.e, ‖s.S.vr' l‖ ^ d l.succ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]; congr 1; field_simp
  rw [← e1, ← e2]
  ring
variable (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H)

theorem le_levelGaussNorm_planeYPowerSum_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i, f i ∈ s.S.PolydiscTateAlgebra (baseGaussFieldAtEveryPrime s)) {i0 : ℕ} (hi0 : i0 < N) :
    s.S.gauss (f i0) * (s.pb H bp).ρ n ^ i0 ≤ (s.pb H bp).ga n (planeYPowerSumAtEveryPrime s n N f) := by
  have hT := convergent_planeYPowerSum_atEveryPrime s n H bp N f fun i => ⟨(hf i).1, fun _ => Subfield.mem_top _⟩
  have hρ := (s.pb H bp).ρ_pos n
  rw [W4Base.gauss, MvPowerSeries.gaussNorm, Real.iSup_mul_of_nonneg (pow_nonneg hρ.le _)]
  refine Real.iSup_le (fun d => ?_) (ga_nonneg_atEveryPrime _ _ _)
  refine le_trans ?_ (g2_le ((s.pb H bp).r_pos n) hρ hT (d 0) (i0 + ∑ l : Fin s.S.e, d l.succ))
  have h1 : ‖MvPowerSeries.coeff d (f i0)‖ * ‖scalarMonomialBasePartAtEveryPrime s n d‖ ≤
      ‖co (planeYPowerSumAtEveryPrime s n N f) (d 0) (i0 + ∑ l : Fin s.S.e, d l.succ)‖ := by
    rw [← eval_planeCoeffPolynomial₂_atEveryPrime, ← norm_mul, ← coeff_planeCoeffPolynomial_tail₂_atEveryPrime s n N f hi0 d]
    exact (norm_coeff_le_mvGaussNorm _ _).trans
      (norm_eval_transverse_eq_mvGaussNorm_atEveryPrime s _ (coeff_planeCoeffPolynomial_mem_baseGaussField_atEveryPrime s n N f (fun i d => (hf i).2 d) _ _)).ge
  have h2 := norm_scalarMonomialBasePart_mul_atEveryPrime s n d i0
  show _ * ((p : ℝ) ^ n) ^ i0 ≤ ‖co (planeYPowerSumAtEveryPrime s n N f) (d 0) (i0 + ∑ l : Fin s.S.e, d l.succ)‖ *
    ((p : ℝ) ^ n * ‖s.S.vr‖) ^ d 0 * ((p : ℝ) ^ n) ^ (i0 + ∑ l : Fin s.S.e, d l.succ)
  rw [mul_assoc, ← h2, ← mul_assoc, ← mul_assoc]
  gcongr

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
