import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.GaussNormLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.NormalForms

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem norm_monomialConstantPart_mul_atEveryPrime (d : Fin s.S.g →₀ ℕ) (i0 : ℕ) :
    ‖monomialConstantPartAtEveryPrime s n d‖ * ((p : ℝ) ^ n * ‖s.S.vr‖) ^ d 0 * ((p : ℝ) ^ n) ^ (i0 + ∑ l : Fin s.S.e, d l.succ) =
      d.prod (s.S.rad · ^ ·) * ((p : ℝ) ^ n) ^ i0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : ((p : ℝ) ^ n) ≠ 0 := by positivity
  have hn : ‖(p : s.G.CC) ^ n‖ = ((p : ℝ) ^ n)⁻¹ := by rw [norm_pow, s.G.norm_p, inv_pow]
  have ht : ‖firstGaussVariableAtEveryPrime s‖ = 1 := norm_gaussVariable_eq_one₂_atEveryPrime s _
  rw [Finsupp.prod_pow, Fin.prod_univ_succ, monomialConstantPartAtEveryPrime, norm_mul, norm_pow, norm_mul, hn, ht, norm_prod, pow_add,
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
variable (H : Subgroup s.Γ) (bp : s.IsPlaneBase H)

theorem le_gaussNorm_planePowerSum₂_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i, f i ∈ s.S.PolydiscTateAlgebra (thetaBaseField₂AtEveryPrime s)) {i0 : ℕ} (hi0 : i0 < N) :
    s.S.gauss (f i0) * (s.pb H bp).ρ n ^ i0 ≤ (s.pb H bp).ga n (planePowerSum₂AtEveryPrime s n N f) := by
  have hT := planePowerSum_convergent_atEveryPrime s n H bp N f fun i => ⟨(hf i).1, fun _ => Subfield.mem_top _⟩
  have hρ := (s.pb H bp).ρ_pos n
  rw [W4Base.gauss, MvPowerSeries.gaussNorm, Real.iSup_mul_of_nonneg (pow_nonneg hρ.le _)]
  refine Real.iSup_le (fun d => ?_) (ga_nonneg_atEveryPrime _ _ _)
  refine le_trans ?_ (g2_le ((s.pb H bp).r_pos n) hρ hT (d 0) (i0 + ∑ l : Fin s.S.e, d l.succ))
  have h1 : ‖MvPowerSeries.coeff d (f i0)‖ * ‖monomialConstantPartAtEveryPrime s n d‖ ≤
      ‖co (planePowerSum₂AtEveryPrime s n N f) (d 0) (i0 + ∑ l : Fin s.S.e, d l.succ)‖ := by
    rw [← eval_upsilonCoeffPolynomial_atEveryPrime, ← norm_mul, ← coeff_tail_upsilonCoeffPolynomial_atEveryPrime s n N f hi0 d]
    exact (norm_coeff_le_mvGaussNorm _ _).trans
      (norm_eval_upsilon_eq_mvGaussNorm₂_atEveryPrime s _ (coeff_upsilonCoeffPolynomial_mem_thetaBaseField_atEveryPrime s n N f (fun i d => (hf i).2 d) _ _)).ge
  have h2 := norm_monomialConstantPart_mul_atEveryPrime s n d i0
  show _ * ((p : ℝ) ^ n) ^ i0 ≤ ‖co (planePowerSum₂AtEveryPrime s n N f) (d 0) (i0 + ∑ l : Fin s.S.e, d l.succ)‖ *
    ((p : ℝ) ^ n * ‖s.S.vr‖) ^ d 0 * ((p : ℝ) ^ n) ^ (i0 + ∑ l : Fin s.S.e, d l.succ)
  rw [mul_assoc, ← h2, ← mul_assoc, ← mul_assoc]
  gcongr

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem supNorm_add_le_max_thetaBaseField₂_atEveryPrime (x y : s.S.A n (thetaBaseField₂AtEveryPrime s)) :
    s.S.snorm ((x + y : s.S.A n (thetaBaseField₂AtEveryPrime s)) : s.S.Ainf) ≤ max (s.S.snorm x) (s.S.snorm y) :=
  snorm_add s.S (s.S.levelAlgebra_mono_subfield n le_top x.2) (s.S.levelAlgebra_mono_subfield n le_top y.2)

def supNormAbsoluteValueAtEveryPrime (hT : s.S.T ⊆ (s.S.lat n : Set (padicRationalSpace p s.S.h))) : AbsoluteValue (s.S.A n (thetaBaseField₂AtEveryPrime s)) ℝ where
  toFun x := s.S.snorm x
  map_mul' x y := (KummerSupNorm.supNormMultiplicative_holds s.S s.hN s.S.F' s.S.F'_closed le_rfl n hT).1
    _ (s.S.levelAlgebra_mono_subfield n (thetaBaseField_le_base_field_atEveryPrime s) x.2) _ (s.S.levelAlgebra_mono_subfield n (thetaBaseField_le_base_field_atEveryPrime s) y.2)
  nonneg' x := snorm_nonneg₂ s.S _
  eq_zero' x := ⟨fun h => Subtype.ext ((KummerSupNorm.supNormMultiplicative_holds s.S s.hN s.S.F' s.S.F'_closed le_rfl n hT).2.2
    _ (s.S.levelAlgebra_mono_subfield n (thetaBaseField_le_base_field_atEveryPrime s) x.2) h), fun h => by rw [h]; exact snorm_zero s.S⟩
  add_le' x y := (supNorm_add_le_max_thetaBaseField₂_atEveryPrime s n x y).trans (max_le (le_add_of_nonneg_right (snorm_nonneg₂ s.S _))
    (le_add_of_nonneg_left (snorm_nonneg₂ s.S _)))

def polynomialToPlaneHomAtEveryPrime : Polynomial (s.S.A n (thetaBaseField₂AtEveryPrime s)) →+* IteratedPowerSeries s.G.CC :=
  Polynomial.eval₂RingHom ((rhoAtEveryPrime s n).comp (s.S.A n (thetaBaseField₂AtEveryPrime s)).subtype) (planeY _)
variable (H : Subgroup s.Γ) (bp : s.IsPlaneBase H)

open Classical in
theorem polynomialToPlaneHom_components_representatives_atEveryPrime {Ξ : Finset M.B} (hΞ : (s.pb H bp).IsLevelTransversal n Ξ) (P : Polynomial (s.S.A n (thetaBaseField₂AtEveryPrime s))) :
    (∀ a ∈ Ξ.image (scaledLatticeVector₃AtEveryPrime s n), ∀ b ∈ Ξ.image (scaledLatticeVector₃AtEveryPrime s n), a - b ∈ AddSubgroup.closure s.S.T → a = b) ∧
    ∃ u : ℕ → padicRationalSpace p s.S.h → s.S.PS, (∀ i a, u i a ∈ s.S.PolydiscTateAlgebra (thetaBaseField₂AtEveryPrime s)) ∧
      (∀ i, (P.coeff i : s.S.Ainf) = ∑ a ∈ Ξ.image (scaledLatticeVector₃AtEveryPrime s n), s.S.mono a (u i a)) ∧
      (s.pb H bp).IsLevelDecomposition₂ n ⊤ (polynomialToPlaneHomAtEveryPrime s n P) Ξ fun ξ => planePowerSum₂AtEveryPrime s n (P.natDegree + 1) fun i => u i (scaledLatticeVector₃AtEveryPrime s n ξ) := by
  have hsep : ∀ a ∈ Ξ, ∀ b ∈ Ξ, scaledLatticeVector₃AtEveryPrime s n a - scaledLatticeVector₃AtEveryPrime s n b ∈ s.S.T → a = b := by
    intro a ha b hb hab
    rw [← scaledLatticeVector_sub₂_atEveryPrime, scaledLatticeVector_mem_iff_atEveryPrime s n H bp] at hab
    exact (s.pb H bp).Xi_sep hΞ a ha b hb hab
  have hinj : ∀ a ∈ Ξ, ∀ b ∈ Ξ, scaledLatticeVector₃AtEveryPrime s n a = scaledLatticeVector₃AtEveryPrime s n b → a = b := fun a ha b hb h =>
    hsep a ha b hb (by rw [h, sub_self]; exact zero_mem_small s.S)
  have hZ : ∀ a ∈ s.S.lat n, ∃ c ∈ Ξ.image (scaledLatticeVector₃AtEveryPrime s n), a - c ∈ s.S.T := by
    intro a ha
    obtain ⟨b, rfl⟩ := exists_eq_scaledLatticeVector_of_mem_lattice_atEveryPrime s ha
    obtain ⟨ξ, ⟨h1, h2⟩, -⟩ := hΞ.2 b
    exact ⟨_, Finset.mem_image_of_mem _ h1, by rw [← scaledLatticeVector_sub₂_atEveryPrime, scaledLatticeVector_mem_iff_atEveryPrime s n H bp]; exact h2⟩
  choose u hu hx using fun i => exists_normalForm_of_mem_levelRing s.S (thetaBaseField₂AtEveryPrime s) (linear_coeff_mem_thetaBaseField_atEveryPrime s) n _ hZ (P.coeff i).2
  refine ⟨?_, u, hu, hx, ?_, fun ξ _ => ⟨planePowerSum_convergent_atEveryPrime s n H bp _ _ fun i =>
    ⟨(hu i _).1, fun _ => Subfield.mem_top _⟩, fun _ _ => Subfield.mem_top _⟩⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [hsep a' ha' b' hb' ((mem_closure_T s.S).1 hab)]
  · show polynomialToPlaneHomAtEveryPrime s n P = ∑ ξ ∈ Ξ, ex (s.β ξ) (s.γ ξ) * planePowerSum₂AtEveryPrime s n (P.natDegree + 1) fun i => u i (scaledLatticeVector₃AtEveryPrime s n ξ)
    rw [polynomialToPlaneHomAtEveryPrime, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    simp only [planePowerSum₂AtEveryPrime, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.comp_apply, Subring.subtype_apply, hx i, Finset.sum_image hinj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [restriction_monomial_scaledLatticeVector_atEveryPrime]
    ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end
