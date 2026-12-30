import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.NormalForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.PolynomialCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.PlaneRestrictionNorms

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem linear_coeff_mem_thetaBaseField_atEveryPrime (t : padicRationalSpace p s.S.h) (i : Fin s.S.g) : s.S.lin t i ∈ thetaBaseField₂AtEveryPrime s := by
  refine Fin.cases ?_ (fun l => base_constants_mem_thetaBaseField_atEveryPrime s (s.S.up_mem l t)) i
  show s.S.be t ∈ thetaBaseField₂AtEveryPrime s
  exact sum_mem fun j _ => mul_mem (base_constants_mem_thetaBaseField_atEveryPrime s (s.S.c_mem j t)) (base_tau_mem_thetaBaseField_atEveryPrime s j)

theorem scaledLatticeVector_sub₂_atEveryPrime (a b : M.B) : scaledLatticeVector₃AtEveryPrime s n (a - b) = scaledLatticeVector₃AtEveryPrime s n a - scaledLatticeVector₃AtEveryPrime s n b := by
  ext i
  simp [scaledLatticeVector₃AtEveryPrime, toV, mul_sub]

theorem scaledLatticeVector_mem_lattice₂_atEveryPrime (b : M.B) : scaledLatticeVector₃AtEveryPrime s n b ∈ s.S.lat n := by
  intro i
  show ‖((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((b (Fin.cast s.O.hh i) : ℤ_[p]) : ℚ_[p])‖ ≤ _
  rw [norm_mul, norm_inv, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem scaledLatticeVector_mem_iff_atEveryPrime (H : Subgroup s.Γ) (bp : s.IsPlaneBase H) (b : M.B) :
    scaledLatticeVector₃AtEveryPrime s n b ∈ s.S.T ↔ (s.pb H bp).InLevelSublattice n b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have ht : ‖firstGaussVariableAtEveryPrime s‖ = 1 := norm_gaussVariable_eq_one₂_atEveryPrime s _
  show s.S.gnorm _ < _ ↔ (p : ℝ) ^ n * ‖s.S.vr‖ * ‖s.β b‖ < _
  rw [gnorm_eq_norm_mul_norm s.S s.hD, beta_eq_scaledLatticeVector_atEveryPrime s n, norm_mul, norm_mul, norm_pow, s.G.norm_p, ht]
  have : (p : ℝ) ^ n * ‖s.S.vr‖ * ((p : ℝ)⁻¹ ^ n * 1 * ‖s.S.be (scaledLatticeVector₃AtEveryPrime s n b)‖) =
      ‖s.S.vr‖ * ‖s.S.be (scaledLatticeVector₃AtEveryPrime s n b)‖ := by
    rw [inv_pow]; field_simp
  rw [this]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)
  (H : Subgroup s.Γ) (bp : s.IsPlaneBase H)

theorem planePowerSum_convergent_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i, f i ∈ s.S.PolydiscTateAlgebra ⊤) :
    T2 ((s.pb H bp).r n) ((s.pb H bp).ρ n) (planePowerSum₂AtEveryPrime s n N f) :=
  T2_sum_atEveryPrime (s.pb H bp) _ _ fun i _ =>
    levelConvergent_mul_atEveryPrime (s.pb H bp) (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).1 (seriesToPlaneHom_convergent_contractive_atEveryPrime s H bp n (hf i)).1

theorem gaussNorm_planePowerSum_le₂_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i, f i ∈ s.S.PolydiscTateAlgebra ⊤) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < N, s.S.gauss (f i) * (s.pb H bp).ρ n ^ i ≤ c) : (s.pb H bp).ga n (planePowerSum₂AtEveryPrime s n N f) ≤ c := by
  refine ga_sum_le_atEveryPrime (s.pb H bp) _ _ (fun i _ =>
    levelConvergent_mul_atEveryPrime (s.pb H bp) (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).1 (seriesToPlaneHom_convergent_contractive_atEveryPrime s H bp n (hf i)).1) hc fun i hi => ?_
  refine (ga_mul_eq_atEveryPrime (s.pb H bp) (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).1 (seriesToPlaneHom_convergent_contractive_atEveryPrime s H bp n (hf i)).1).le.trans ?_
  rw [(convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).2, mul_comm]
  exact (mul_le_mul_of_nonneg_right (seriesToPlaneHom_convergent_contractive_atEveryPrime s H bp n (hf i)).2.1
    (pow_nonneg ((s.pb H bp).ρ_pos n).le _)).trans (h i (Finset.mem_range.1 hi))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem X_and_theta_closure_mem_fractions_atEveryPrime (R : Subring (IteratedPowerSeries s.G.CC)) (hy : planeY _ ∈ R)
    (hR : ∀ f ∈ s.S.PolydiscTateAlgebra (thetaBaseField₂AtEveryPrime s), seriesToPlaneHomAtEveryPrime s n f ∈ R) : (PowerSeries.X : IteratedPowerSeries s.G.CC) ∈ planeFractionSubring R ∧
    ∀ c ∈ Subfield.closure ((s.G.C' : Set s.G.CC) ∪ Set.range s.G.θ), kC c ∈ planeFractionSubring R := by
  have hC : ∀ c ∈ thetaBaseField₂AtEveryPrime s, kC c ∈ R := fun c hc => by
    rw [← leafSeriesToPlane_C_eq_const s.S (substitutionScalars₂AtEveryPrime s n)]
    exact hR _ (mon_OP s.S _ 0 hc)
  have hX : ∀ i, kC (substitutionScalars₂AtEveryPrime s n i) * (if i = 0 then PowerSeries.X else planeY s.G.CC) ∈ R := fun i => by
    rw [← leafSeriesToPlane_X s.S (substitutionScalars₂AtEveryPrime s n)]
    exact hR _ (mon_OP s.S _ _ (one_mem _))
  have hp : (p : s.G.CC) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hpF : (p : s.G.CC) ^ n ∈ thetaBaseField₂AtEveryPrime s := pow_mem (natCast_mem_thetaBaseField₂_atEveryPrime s p) n
  have ht : firstGaussVariableAtEveryPrime s ≠ 0 := norm_ne_zero_iff.1 (by rw [firstGaussVariableAtEveryPrime, norm_gaussVariable_eq_one₂_atEveryPrime]; exact one_ne_zero)
  refine ⟨⟨kC ((p : s.G.CC) ^ n * firstGaussVariableAtEveryPrime s), hC _ (mul_mem hpF (theta_mem_thetaBaseField₂_atEveryPrime s 0)), kC_ne_zero (mul_ne_zero hp ht), ?_⟩,
    fun c hc => mem_FrK.1 ((Subfield.closure_le (t := constantFractionSubfield R)).2 ?_ hc)⟩
  · simpa [substitutionScalars₂AtEveryPrime] using hX 0
  · rintro a (ha | ⟨i, rfl⟩)
    · exact le_Fr (hC a (constants_mem_thetaBaseField₂_atEveryPrime s ha))
    · refine Fin.addCases (fun j => le_Fr (hC _ (theta_mem_thetaBaseField₂_atEveryPrime s j))) (fun l => ?_) i
      have hy0 : planeY s.G.CC ≠ 0 := fun h => PowerSeries.X_ne_zero
        (PowerSeries.C_injective (h.trans (map_zero _).symm))
      refine ⟨kC ((p : s.G.CC) ^ n * s.S.vr' (Fin.cast s.O.he.symm l)) * planeY _,
        mul_mem (hC _ (mul_mem hpF (radius_scalar_mem_thetaBaseField_atEveryPrime s _))) hy,
        mul_ne_zero (kC_ne_zero (mul_ne_zero hp (s.S.vr'_ne _))) hy0, ?_⟩
      have := hX (Fin.cast s.O.he.symm l).succ
      rw [if_neg (Fin.succ_ne_zero _), substitutionScalars₂AtEveryPrime, Fin.cons_succ, map_mul, mul_right_comm] at this
      exact this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end
