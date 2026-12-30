import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_derivation_apply_eq_one₂ {K E : Type} [Field K] [Field E] [Algebra K E] [CharZero K] {t : E} (ht : Transcendental K t) (h : Algebra.IsAlgebraic K⟮t⟯ E) :
    ∃ D : Derivation K E E, D t = 1 := by
  let : Algebra (Polynomial K) K⟮t⟯ := (Polynomial.aeval (AdjoinSimple.gen K t)).toRingHom.toAlgebra
  let : Algebra (Polynomial K) E := (Polynomial.aeval t).toRingHom.toAlgebra
  have e : ∀ q : Polynomial K, algebraMap (Polynomial K) E q = algebraMap K⟮t⟯ E (algebraMap (Polynomial K) K⟮t⟯ q) := fun q =>
    Polynomial.aeval_algebraMap_apply E (AdjoinSimple.gen K t) q
  have : IsScalarTower (Polynomial K) K⟮t⟯ E := .of_algebraMap_eq e
  have : IsScalarTower K (Polynomial K) E := .of_algebraMap_eq fun a => ((Polynomial.aeval t).commutes a).symm
  have : FaithfulSMul (Polynomial K) K⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b q =>
    (transcendental_iff_injective.1 ht) ((e a).trans (q ▸ (e b).symm))
  have : IsFractionRing (Polynomial K) K⟮t⟯ := .of_field _ _ fun z => by
    obtain ⟨a, b, q⟩ := (mem_adjoin_simple_iff K z.1).1 z.2
    exact ⟨a, b, (algebraMap K⟮t⟯ E).injective (by rw [map_div₀, ← e, ← e]; exact q)⟩
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := K⟮t⟯) (nonZeroDivisors (Polynomial K))
  have := Algebra.FormallyEtale.of_isSeparable K⟮t⟯ E
  have := Algebra.FormallyEtale.comp (Polynomial K) K⟮t⟯ E
  let φ := (LinearMap.liftBaseChange E ((Algebra.linearMap (Polynomial K) E) ∘ₗ (KaehlerDifferential.polynomialEquiv K).toLinearMap)) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial K) E).symm.toLinearMap
  refine ⟨φ.compDer (KaehlerDifferential.D K E), ?_⟩
  have q : t = algebraMap (Polynomial K) E Polynomial.X := (Polynomial.aeval_X t).symm
  have := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K (Polynomial K) E Polynomial.X
  rw [← q] at this
  show φ (KaehlerDifferential.D K E t) = 1
  simp [φ, this]
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_derivation_parameter_eq_one (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) : ∃ D : Derivation (Qb p) X.Ω X.Ω, D t = 1 :=
  exists_derivation_apply_eq_one₂ ht (isAlgebraic_intermediateField_of_mem ev hp ht (F := (Qb p)⟮t⟯.restrictScalars ℚ_[p]) (mem_adjoin_simple_self (Qb p) t))
theorem chart_domain_eq_unit_circle (c : AnnulusChart X) (h : c.g = Polynomial.X) : c.Z = {z | ‖z‖ = 1} := by
  ext z
  simp only [AnnulusChart.Z, h, Polynomial.aeval_X, Set.mem_ofPred_eq]
  exact ⟨fun k => k.2.2, fun k => ⟨(bas_norm_ϖ c).trans k.ge, k.le, k⟩⟩
theorem chart_Y0_eq_Y_of_g_eq_X (c : AnnulusChart X) (h : c.g = Polynomial.X) : c.Y0 = c.Y := by
  rw [AnnulusChart.Y0, AnnulusChart.Y, chart_domain_eq_unit_circle c h, Set.sdiff_singleton_eq_self (by simp)]
end
theorem circle_charts_with_derivation_of_base : W0 → CircleChartsWithDerivation := by
  intro w p _ X hp t ht
  have ev : PlaceValuesAndConjugacy := w.2.2.2.2.2.2.1
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev hp ht
  refine ⟨⟨D, hD⟩, fun z r h => ?_, fun c z r g e => ?_⟩
  · obtain ⟨τ, t0, rt⟩ := exists_compatible_prime_pow_roots p ((t - X.c z) / X.c r)
    have e : t = X.c z + X.c r * τ 0 := by rw [t0, mul_div_cancel₀ _ ((map_ne_zero _).2 h), add_sub_cancel]
    refine ⟨⟨τ, fun a => ht ?_, rt, 1, le_rfl, 0, .inl rfl, Polynomial.X, ⟨1, ?_⟩, fun k => (k rfl).elim⟩, rfl, e⟩
    · obtain ⟨b, hb⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
      exact isAlgebraic_Qb_iff_mem_Cs.2 ⟨z + r * b, by rw [e, ← hb, map_add, map_mul]⟩
    · simpa using fun h => (Fact.out : p.Prime).ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)
  have r0 : r ≠ 0 := fun k => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, by rw [e, k, map_zero, zero_mul, add_zero]⟩)
  have r1 : X.c r ≠ 0 := (map_ne_zero _).2 r0
  have v : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → c.τ 0 ∈ V → t ∈ V ∧ X.ev V t - z = r * X.ev V (c.τ 0) := fun V a m => by
    have m' := mul_mem (c_mem_valuationSubring a r) m
    exact ⟨e ▸ add_mem (c_mem_valuationSubring a z) m', by rw [e, place_ev_add a (c_mem_valuationSubring a z) m', placeValue_const a, place_ev_c_mul a r m, add_sub_cancel_left]⟩
  have n0 := norm_ne_zero_iff.2 r0
  refine ⟨r0, chart_Y0_eq_Y_of_g_eq_X c g, ?_, ((fixer_insert_eq_of_affine_or_inverse_parameter ht c ⟨z, r, .inl e⟩).trans (Fx_insert_eq_inf _ _)).symm, ?_⟩
  · rw [AnnulusChart.Y, chart_domain_eq_unit_circle c g]
    ext V
    refine ⟨fun ⟨a, m, k⟩ => ⟨a, (v V a m).1, ?_⟩, fun ⟨a, m, k⟩ => ?_⟩
    · rw [Set.mem_ofPred_eq] at k ⊢
      rw [(v V a m).2, norm_mul, k, mul_one]
    · have m' : c.τ 0 ∈ V := by
        have : c.τ 0 = X.c r⁻¹ * (t - X.c z) := by rw [e, add_sub_cancel_left, map_inv₀, inv_mul_cancel_left₀ r1]
        exact this ▸ mul_mem (c_mem_valuationSubring a _) (sub_mem m (c_mem_valuationSubring a z))
      refine ⟨a, m', ?_⟩
      rw [Set.mem_ofPred_eq, (v V a m').2, norm_mul] at k
      exact mul_left_cancel₀ n0 (k.trans (mul_one _).symm)
  rintro M n ρ W θ ⟨S, d, η, f, dt, q, k⟩
  have y : W.1 ∈ c.Y0 := (chart_Y0_eq_Y_of_g_eq_X c g).ge W.2
  refine ⟨c, M, W, S, d, η, D, rfl, y, f, hD, ⟨z, r, .inl e⟩, dt, ?_, k⟩
  have d1 : D (c.τ 0) = X.c r⁻¹ := by
    have : D t = X.c r * D (c.τ 0) := by
      rw [e, map_add, c_eq_algebraMap₂, c_eq_algebraMap₂, D.map_algebraMap, zero_add, ← Algebra.smul_def, D.map_smul, Algebra.smul_def]
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right (this.symm.trans hD)
  have n1 : X.ev W (c.τ 0) ≠ 0 := y.2.2.2
  rw [d1, (div_mem_and_ev_div y.1 (c_mem_valuationSubring y.1 _) y.2.1 n1).2, placeValue_const y.1, ← q, (v _ y.1 y.2.1).2, smul_mul_assoc, smul_smul]
  have : ((r⁻¹ / X.ev W (c.τ 0) : Qb p) : ℂ_[p]) * ((r * X.ev W (c.τ 0) : Qb p) : ℂ_[p]) = 1 := by
    rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_mul, show r⁻¹ / X.ev W (c.τ 0) * (r * X.ev W (c.τ 0)) = 1 by field_simp, map_one]
  rw [this, one_smul]
end ProPGrothendieck.PadicSimpsonCocycles
