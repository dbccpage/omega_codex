import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialApproximation
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

theorem exists_polynomial_approx_natDegree_le_atEveryPrime (gl : ChartCoverGluingAtEveryPrime) (p2 : 2 ≤ p) {t : X.Ω} {B n} {c : Fin n → AnnulusChart X} (co : ChartsCoverLine t B c) {hY hη} {x : (X.ValuationRings → Qb p) × (Fin n × ℕ → X.Ω)}
    (h : x ∈ approximablePolyGrowthSubring t (fun j : Fin n × ℕ => (c j.1).Y0) (fun j => 1 / ((j.2 : ℝ) + 1)) hY hη) (k : ∀ j, x.2 j ∈ (Qb p)⟮t⟯) :
    ∃ (m : ℕ) (q : ℕ → (Qb p)[X]), (∀ l, (q l).natDegree ≤ m) ∧ ∀ V ∈ X.PP t Bᶜ, Tendsto (fun l => (q l).eval (X.ev V t)) atTop (𝓝 (x.1 V)) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨M, hM⟩ := co.2.2.2.2
  have : ∀ l : ℕ, ∃ q : (Qb p)[X], q.natDegree ≤ m ∧ ∀ i, ∀ V ∈ (c i).Y0, ‖q.eval (X.ev V t) - X.ev V (x.2 (i, l))‖ ≤ 1 / ((l : ℝ) + 1) * (2 * max 1 M) ^ m := fun l => by
    refine gl p X p2 t B n c (fun i => x.2 (i, l)) m _ (2 ^ m) co (fun i => ⟨k _, fun V v => ⟨(h (i, l) V v).1, ?_⟩⟩) (by positivity) fun i j V v => ?_
    · rw [← mul_pow]; exact norm_le_of_norm_sub_le_mul (hη (i, l)).2 (h (i, l) V v).2.1 (h (i, l) V v).2.2
    · by_cases e : i = j
      · rw [e, sub_self, norm_zero]; positivity
      · have := padic_norm_sub_le_of_le (h (j, l) V v.2).2.2 (h (i, l) V v.1).2.2
        rw [sub_sub_sub_cancel_left] at this
        refine this.trans ?_
        have := hM i j e V v
        unfold growthWeight
        gcongr
  choose q d hq using this
  refine ⟨m, q, d, fun V v => ?_⟩
  rw [← co.2.2.2.1] at v
  obtain ⟨i, v⟩ := Set.mem_iUnion.1 v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((2 * max 1 M) ^ m + growthWeight t V ^ m)
  rw [zero_mul] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) z
  have := (norm_sub_le _ _).trans (add_le_add (hq l i V v) (h (i, l) V v).2.2)
  rwa [sub_sub_sub_cancel_right, ← mul_add] at this

end ProPGrothendieck.SenTheoryCharts
