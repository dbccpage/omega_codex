import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.SurfaceRelator

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TransportRankOne.Res Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig shift onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R f : ℕ}

theorem mem_convergent_of_X_mul_mem (i : Fin h) {g : padicComplexPowerSeries p h} (hg : MvPowerSeries.X i * g ∈ openDiscConvergentSubring p h) : g ∈ openDiscConvergentSubring p h := fun r hr => by
  have hr0 := rs_pos hr
  have h1 : Filter.Tendsto (fun t : Fin h →₀ ℕ => Finsupp.single i 1 + t) Filter.cofinite Filter.cofinite :=
    (add_right_injective _).tendsto_cofinite
  have h2 := ((hg r hr : MvPowerSeries.IsRestricted _ _).comp h1).mul_const r⁻¹
  rw [zero_mul] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp, MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index (h := fun _ => HPow.hPow r) (pow_zero _)]
  show _ = _ * t.prod fun _ => HPow.hPow r
  field_simp

def convergentVariable (i : Fin h) : openDiscConvergentSubring p h := ⟨MvPowerSeries.X i, X_mem_openDiscConvergentSubring i⟩
def convergentLogOneAddVariable (i : Fin h) : openDiscConvergentSubring p h := ⟨logOneAddX₂ p i, log_mem_openDiscConvergentSubring i⟩
def convergentConstantHom : ℂ_[p] →+* openDiscConvergentSubring p h := (MvPowerSeries.C : ℂ_[p] →+* padicComplexPowerSeries p h).codRestrict _ C_mem_openDiscConvergentSubring
def pjZ : padicIntMvPowerSeries p h →+* openDiscConvergentSubring p h := (zA p).codRestrict _ zA_mem_H
def pjE {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : openDiscConvergentSubring p h →+* ℂ_[p] := MvPowerSeries.constantCoeff.comp (openDiscShiftRingHom hζ)
theorem torsionEval_apply {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (g : openDiscConvergentSubring p h) :
    pjE hζ g = MvPowerSeries.constantCoeff (shift p ζ g) := rfl

theorem exists_logOneAdd_div_variable (i : Fin h) : ∃ l k : openDiscConvergentSubring p h, convergentVariable i * l = convergentLogOneAddVariable i ∧ 1 - l = convergentVariable i * k := by
  classical
  obtain ⟨l, hl⟩ : (MvPowerSeries.X i : padicComplexPowerSeries p h) ∣ logOneAddX₂ p i := MvPowerSeries.X_dvd_iff.2 fun m hm => by
    show logOneAddX₂ p i m = 0
    simp [logOneAddX₂, hm]
  obtain ⟨k, hk⟩ : (MvPowerSeries.X i : padicComplexPowerSeries p h) ∣ 1 - l := MvPowerSeries.X_dvd_iff.2 fun m hm => by
    have e : MvPowerSeries.coeff m l = logOneAddX₂ p i (Finsupp.single i 1 + m) := by
      show _ = MvPowerSeries.coeff _ (logOneAddX₂ p i)
      rw [hl, MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul]
    rw [map_sub, e, MvPowerSeries.coeff_one]
    simp [logOneAddX₂, hm]
  have h1 : l ∈ openDiscConvergentSubring p h := mem_convergent_of_X_mul_mem i (hl ▸ log_mem_openDiscConvergentSubring i)
  exact ⟨⟨l, h1⟩, ⟨k, mem_convergent_of_X_mul_mem i (hk ▸ sub_mem (one_mem _) h1)⟩, Subtype.ext hl.symm, Subtype.ext hk⟩

theorem constantCoeff_groupLike_eq_one (a : Fin h → ℤ_[p]) : MvPowerSeries.constantCoeff (th p a) = 1 := ((DeterminantFactorization.w64_GR p h).2.2.1 a).1
theorem cc_log (i : Fin h) : MvPowerSeries.constantCoeff (logOneAddX₂ p i) = 0 := by
  show logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]
theorem torsionEval_convergentLogOneAddVariable {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin h) : pjE hζ (convergentLogOneAddVariable i) = 0 := by
  rw [torsionEval_apply, convergentLogOneAddVariable, shift_log hζ, cc_log]
theorem torsionEval_convergentVariable {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin h) : pjE hζ (convergentVariable i) = ζ i - 1 := by
  rw [torsionEval_apply, convergentVariable, torsionShift_X hζ]; simp
theorem torsionEval_convergentConstantHom {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (a : ℂ_[p]) : pjE hζ (convergentConstantHom a) = a := by
  rw [torsionEval_apply]; show MvPowerSeries.constantCoeff (shift p ζ (MvPowerSeries.C a)) = a
  rw [torsionShift_C₃]; simp

theorem exists_generalized_inverse_matrix {F : Type} [Field F] (W : Matrix (Fin R) (Fin f) F) : ∃ L : Matrix (Fin f) (Fin R) F, W * L * W = W := by
  obtain ⟨g, hg⟩ := (Matrix.toLin' W).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := LinearMap.exists_extend g
  refine ⟨LinearMap.toMatrix' G, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have h1 := LinearMap.congr_fun hG ((Matrix.toLin' W).rangeRestrict v)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ((Matrix.toLin' W).rangeRestrict v))
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg (Matrix.toLin' W) h1).trans h2

def boundaryRowMatrix (δ : Fin R → Fin h → ℤ_[p]) : Matrix Unit (Fin R) (openDiscConvergentSubring p h) := Matrix.of fun _ r => pjZ (th p (δ r) - 1)
def cuspVectorMatrix (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) : Matrix (Fin R) (Fin f) (openDiscConvergentSubring p h) := Matrix.of fun r k => pjZ (ρ k r)

theorem exists_cusp_generalized_inverse_at_torsion {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h}
    (hsp : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ r, c r • δ r)
    (hu : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → padicIntMvPowerSeries p h, ∀ l,
      ∑ i, u i * ρ l i = if l = k then th p (δ r) - 1 else 0) (i0 : Fin h) :
    ∃ (u : openDiscConvergentSubring p h) (y y0 : Matrix (Fin R) Unit (openDiscConvergentSubring p h)) (Λ Λ2 : Matrix (Fin f) (Fin R) (openDiscConvergentSubring p h)),
      boundaryRowMatrix δ * y = (1 - u) • 1 ∧ boundaryRowMatrix δ * y0 = (convergentLogOneAddVariable i0 : openDiscConvergentSubring p h) • 1 ∧ Λ2 * cuspVectorMatrix ρ = (convergentLogOneAddVariable i0 : openDiscConvergentSubring p h) • 1 ∧
      ∀ (ζ : Fin h → ℂ_[p]) (hζ : IsPrimePowerTorsionPoint p ζ), (u • boundaryRowMatrix δ).map (pjE hζ) = 0 ∧
        (cuspVectorMatrix ρ - cuspVectorMatrix ρ * Λ * cuspVectorMatrix ρ).map (pjE hζ) = 0 := by
  classical
  choose l k hl hk using exists_logOneAdd_div_variable (p := p) (h := h)
  choose v hv using hu
  set J : Ideal (openDiscConvergentSubring p h) := Ideal.span (Set.range fun r => pjZ (th p (δ r) - 1)) with hJ
  have hX : ∀ i, convergentVariable i ∈ J := fun i => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (SurfaceGroupFreeCover.ac_X_mem δ hsp i)
    have : convergentVariable i = pjZ (MvPowerSeries.X i : padicIntMvPowerSeries p h) := Subtype.ext (MvPowerSeries.map_X _ _).symm
    rw [this, ← hc, map_sum]
    exact sum_mem fun r _ => by rw [map_mul]; exact J.mul_mem_left _ (Ideal.subset_span ⟨r, rfl⟩)
  have key : ∀ g ∈ J, ∃ (y : Matrix (Fin R) Unit (openDiscConvergentSubring p h)) (Λ : Matrix (Fin f) (Fin R) (openDiscConvergentSubring p h)),
      boundaryRowMatrix δ * y = g • 1 ∧ Λ * cuspVectorMatrix ρ = g • 1 := fun g hg => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
    refine ⟨Matrix.of fun r _ => c r, Matrix.of fun a i => ∑ r, c r * pjZ (v r a i), ?_, ?_⟩
    · ext1 a b
      simp [Matrix.mul_apply, boundaryRowMatrix, ← hc, mul_comm]
    · ext1 a b
      simp only [Matrix.mul_apply, cuspVectorMatrix, Matrix.of_apply, Finset.sum_mul, mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← map_sum, hv, Matrix.smul_apply, Matrix.one_apply, ← hc]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
  have hG : 1 - ∏ i, l i ∈ J := by
    rw [← Ideal.Quotient.eq, map_one, map_prod]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [← map_one (Ideal.Quotient.mk J), eq_comm, Ideal.Quotient.eq, hk]
    exact J.mul_mem_right _ (hX i)
  obtain ⟨y, ΛG, hy, hΛG⟩ := key _ hG
  obtain ⟨y0, Λ2, hy0, hΛ2⟩ := key (convergentLogOneAddVariable i0) (hl i0 ▸ J.mul_mem_right _ (hX i0))
  obtain ⟨L0, hL0⟩ := exists_generalized_inverse_matrix ((cuspVectorMatrix ρ).map (pjE (p := p) torsion_exists_one_pow_prime_pow_eq_one))
  obtain ⟨M0, hM0⟩ : ∃ M0 : Matrix (Fin f) (Fin R) (openDiscConvergentSubring p h), M0 = L0.map convergentConstantHom := ⟨_, rfl⟩
  refine ⟨∏ i, l i, y, y0, ΛG + (∏ i, l i) • M0, Λ2, hy, hy0, hΛ2, fun ζ hζ => ?_⟩
  have e : cuspVectorMatrix ρ - cuspVectorMatrix ρ * (ΛG + (∏ i, l i) • M0) * cuspVectorMatrix ρ =
      (∏ i, l i) • (cuspVectorMatrix ρ - cuspVectorMatrix ρ * M0 * cuspVectorMatrix ρ) := by
    generalize cuspVectorMatrix ρ = W at hΛG ⊢
    rw [Matrix.mul_add W, Matrix.add_mul _ _ W, Matrix.mul_assoc W ΛG W, hΛG, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, sub_smul, one_smul, smul_sub]
    abel
  have ms : ∀ {α β : Type} (u : openDiscConvergentSubring p h) (M : Matrix α β (openDiscConvergentSubring p h)),
      (u • M).map (pjE hζ) = pjE hζ u • M.map (pjE hζ) := fun u M => Matrix.ext fun i j => map_mul (pjE hζ) u (M i j)
  rw [e, ms, ms]
  by_cases h1 : ζ = 1
  · subst h1
    constructor
    · ext a r
      have : pjE hζ (pjZ (th p (δ r) - 1)) = 0 := by
        rw [torsionEval_apply, shift_one_eq_id]
        show MvPowerSeries.constantCoeff (zA p (th p (δ r) - 1)) = 0
        rw [MvPowerSeries.constantCoeff_map, map_sub, constantCoeff_groupLike_eq_one, map_one, sub_self, map_zero]
      simp only [boundaryRowMatrix, this, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_zero, Matrix.zero_apply]
    · have : M0.map (pjE hζ) = L0 := hM0 ▸ Matrix.ext fun _ _ => torsionEval_convergentConstantHom hζ _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, this, hL0, sub_self, smul_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    have h2 := congrArg (pjE hζ) (hl i)
    rw [map_mul, torsionEval_convergentVariable, torsionEval_convergentLogOneAddVariable] at h2
    have h3 : pjE hζ (∏ i, l i) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hi))
    simp [h3]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
