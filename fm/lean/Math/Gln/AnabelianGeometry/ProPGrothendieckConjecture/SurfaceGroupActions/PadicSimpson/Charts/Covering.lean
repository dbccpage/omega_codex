import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.PlaneCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology Polynomial
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_chart_of_isChartDomain {T : X.Ω} (h : T ∉ X.ConstantField₃) {Z : Set (Qb p)} (m : isChartDomain {ϖ | ∃ a, 1 ≤ a ∧ (ϖ = 0 ∨ ϖ = X.ζ a - 1)} Z) : ∃ c : AnnulusChart X, c.τ 0 = T ∧ c.Y0 = X.PP T Z := by
  obtain ⟨τ, rfl, ht⟩ := exists_compatible_prime_pow_roots p T
  have p1 : ¬ (p : ℤ) ∣ 1 := fun h => (Fact.out : p.Prime).ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)
  obtain ⟨N, n, ⟨ϖ, ⟨a, a1, m⟩, rfl⟩ | rfl⟩ := m
  · have n1 : ¬ (p : ℤ) ∣ (Polynomial.X ^ N - 1 : ℤ[X]).coeff 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simpa [n.ne'] using p1
    refine ⟨⟨τ, fun k => h (isAlgebraic_Qb_iff_mem_Cs.1 k), ht, a, a1, ϖ, m, Polynomial.X ^ N - 1, ⟨0, n1⟩, fun _ => n1⟩, rfl, congrArg (X.PP _) ?_⟩
    ext z; simp [AnnulusChart.Z, annulusMinusRootClasses]; tauto
  · have n1 : ∃ i, ¬ (p : ℤ) ∣ ((Polynomial.X - 1) ^ N - 1 : ℤ[X]).coeff i := by
      by_contra k
      push Not at k
      have := Polynomial.eval_dvd (x := 1) ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 k)
      simp only [Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_pow n.ne', zero_sub, dvd_neg] at this
      exact p1 this
    refine ⟨⟨τ, fun k => h (isAlgebraic_Qb_iff_mem_Cs.1 k), ht, 1, le_rfl, 0, .inl rfl, (Polynomial.X - 1) ^ N - 1, n1, fun q => (q rfl).elim⟩, rfl, congrArg (X.PP _) ?_⟩
    ext z; simp [AnnulusChart.Z, discMinusResidueClasses]; tauto
theorem exists_chart_isNearestPoint {t : X.Ω} (h : Transcendental (Qb p) t) {B U : Set (Qb p)} (u : isNearestPointChartImage {ϖ | ∃ a, 1 ≤ a ∧ (ϖ = 0 ∨ ϖ = X.ζ a - 1)} B U) :
    ∃ c : AnnulusChart X, (∃ a, IsNearestPoint t B c a) ∧ c.Y0 = X.PP t U := by
  obtain ⟨e, eB, vo, c, Z, c0, m, u⟩ := u
  have z0 : ∀ z ∈ Z, z ≠ 0 := by
    obtain ⟨N, -, ⟨ϖ, -, rfl⟩ | rfl⟩ := m <;> exact fun z u => u.1
  suffices k : ∃ d : AnnulusChart X, (t = X.c e + X.c c * d.τ 0 ∨ t = X.c e + X.c c / d.τ 0) ∧ d.Y0 = X.PP t U by
    obtain ⟨d, q, r⟩ := k
    exact ⟨d, ⟨e, eB, ⟨c, q⟩, fun V v => (vo (r ▸ v : V ∈ X.PP t U).2.2).2⟩, r⟩
  have c1 : X.c c ≠ 0 := (map_ne_zero _).2 c0
  obtain ⟨T, hT⟩ : ∃ T, t = X.c e + X.c c * T := ⟨(t - X.c e) / X.c c, by field_simp; ring⟩
  have T1 : T ∉ X.ConstantField₃ := fun ⟨y, q⟩ => h (isAlgebraic_Qb_iff_mem_Cs.2 ⟨e + c * y, by rw [map_add, map_mul, q, hT]⟩)
  have key : ∀ Z : Set (Qb p), X.PP T Z = X.PP t {x | (x - e) / c ∈ Z} := fun Z => Set.ext fun V => and_congr_right fun v => by
    have i : T ∈ V ↔ t ∈ V := ⟨fun k => hT ▸ add_mem (c_mem_valuationSubring v e) (mul_mem (c_mem_valuationSubring v c) k), fun k => by
      have : T = X.c c⁻¹ * (t - X.c e) := by rw [hT, map_inv₀]; field_simp; ring
      exact this ▸ mul_mem (c_mem_valuationSubring v _) (sub_mem k (c_mem_valuationSubring v e))⟩
    rw [← i]
    refine and_congr_right fun k => ?_
    rw [hT, place_ev_add v (c_mem_valuationSubring v e) (mul_mem (c_mem_valuationSubring v c) k), placeValue_const v, place_ev_c_mul v c k]
    show _ ↔ _ / _ ∈ Z
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ c0]
  rcases u with rfl | rfl
  · obtain ⟨d, q, r⟩ := exists_chart_of_isChartDomain T1 m
    exact ⟨d, .inl (q ▸ hT), r.trans (key _)⟩
  · obtain ⟨d, q, r⟩ := exists_chart_of_isChartDomain (T := T⁻¹) (fun ⟨y, q⟩ => T1 ⟨y⁻¹, by rw [map_inv₀, q, inv_inv]⟩) m
    refine ⟨d, .inr (by rwa [q, div_inv_eq_mul]), r.trans (.trans ?_ ((key {z | z⁻¹ ∈ Z}).trans (by simp)))⟩
    refine Set.ext fun V => and_congr_right fun v => ⟨fun ⟨k, z⟩ => ?_, fun ⟨k, z⟩ => ?_⟩
    · obtain ⟨a, b⟩ := inv_mem_and_ev_inv v k (z0 _ z)
      rw [inv_inv] at a b
      exact ⟨a, by rw [b]; simpa using z⟩
    · obtain ⟨a, b⟩ := inv_mem_and_ev_inv v k fun q => z0 _ z (by rw [q, inv_zero])
      exact ⟨a, b ▸ z⟩
end
theorem chartCovering_main (cy : CyclotomicTowerNorms) : ChartReductionStatement := by
  intro p _ X p2 t B ht f ne
  have p1 : 1 < p := (Fact.out : p.Prime).one_lt
  have q1 : (1 : ℝ) < p := by exact_mod_cast p1
  obtain ⟨n, U, u, v, M, hM⟩ := exists_finite_chart_cover_compl (P := {ϖ | ∃ a, 1 ≤ a ∧ (ϖ = 0 ∨ ϖ = X.ζ a - 1)}) f ne ⟨1, le_rfl, .inl rfl⟩ fun S s => by
    obtain ⟨l, r, ⟨l1, r1⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 s
    have l2 : max l 0 < 1 := max_lt l1 one_pos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans q1)) l2
    have e := (cy p X p2 (k + 1) (Nat.le_add_left 1 k)).1
    have lt : ‖X.ζ (k + 1) - 1‖ < 1 := not_le.1 fun g => (inv_lt_one_of_one_lt₀ q1).not_ge (e ▸ one_le_pow₀ g)
    refine ⟨_, ⟨k + 1, Nat.le_add_left 1 k, .inr rfl⟩, h ⟨(le_max_left l 0).trans_lt (not_le.1 fun g => hk.not_ge ?_), lt.trans r1⟩, lt⟩
    rw [← e]
    exact (pow_le_pow_of_le_one (norm_nonneg _) lt.le ((Nat.lt_pow_self p1).le.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt p1)))).trans (pow_le_pow_left₀ (norm_nonneg _) g k)
  choose c a b using fun i => exists_chart_isNearestPoint ht (u i)
  refine ⟨n, c, ⟨f, fun i => (a i).imp fun _ h => h.2.1, ht, ?_, M, fun i j ne V m => ?_⟩, a⟩
  · ext V; simp [b, ← v, ClosedCurveField.PP]
  · rw [b, b] at m; exact hM i j ne _ ⟨m.1.2.2, m.2.2.2⟩
theorem proTwoSectionsEllipticCurve_of_base : W0 → ChartReductionStatement := fun h => chartCovering_main h.2.2.2.2.2.2.2.2.2.2.1
end ProPGrothendieck.PadicSimpsonCocycles
