import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.DecompositionGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
open Polynomial in
theorem exists_tendsto_ultrafilter_of_natDegree_le {p : ℕ} [Fact p.Prime] (𝒰 : Ultrafilter ℕ) (z : ℕ → Qb p) (d : ℕ) (R : ℝ) (h : ∀ᶠ k in 𝒰, ‖z k‖ ≤ R ∧ (minpoly ℚ_[p] (z k)).natDegree ≤ d) : ∃ a, Tendsto z 𝒰 (𝓝 a) := by
  classical
  have it : ∀ k, IsIntegral ℚ_[p] (z k) := fun k => Algebra.IsIntegral.isIntegral _
  obtain ⟨n, -, hn⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun n k => (minpoly ℚ_[p] (z k)).natDegree = n) (Set.finite_Iic d)).1 (h.mono fun k h => ⟨_, h.2, rfl⟩)
  have c : ∀ i, ∃ c, Tendsto (fun k => (minpoly ℚ_[p] (z k)).coeff i) 𝒰 (𝓝 c) := fun i => by
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℚ_[p]) (max R 1 ^ d * d.choose (d / 2))).ultrafilter_le_nhds (𝒰.map fun k => (minpoly ℚ_[p] (z k)).coeff i) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      refine h.mono fun k h => ?_
      have := coeff_bdd_of_roots_le (algebraMap ℚ_[p] (Qb p)) (minpoly.monic (it k)) (IsAlgClosed.splits _) h.2 (B := R) (fun y hy => by
        obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' (it k).isAlgebraic (x := y) (by rw [aeval_def, eval₂_eq_eval_map]; exact isRoot_of_mem_roots hy)
        rw [← e, norm_padicAbsGaloisGroup_apply]; exact h.1) i
      rw [coeff_map, norm_algebraMap'] at this
      simpa using this)
    exact ⟨c, hc⟩
  choose c hc using c
  have cn : c n = 1 := tendsto_nhds_unique (hc n) (tendsto_const_nhds.congr' (hn.mono fun k e => by rw [← e]; exact (minpoly.monic (it k)).coeff_natDegree.symm))
  let P : (Qb p)[X] := ∑ i ∈ Finset.range (n + 1), C (algebraMap ℚ_[p] _ (c i)) * X ^ i
  have mo : P.Monic := monic_of_natDegree_le_of_coeff_eq_one n (natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (by
    simp [P, coeff_X_pow, cn])
  have t0 : Tendsto (fun k => P.eval (z k)) 𝒰 (𝓝 0) := by
    have : Tendsto (fun k => ∑ i ∈ Finset.range (n + 1), algebraMap ℚ_[p] (Qb p) (c i - (minpoly ℚ_[p] (z k)).coeff i) * z k ^ i) 𝒰 (𝓝 (∑ i ∈ Finset.range (n + 1), 0)) :=
      tendsto_finset_sum _ fun i _ => squeeze_zero_norm' (a := fun k => ‖c i - (minpoly ℚ_[p] (z k)).coeff i‖ * R ^ i) (h.mono fun k h => by
        rw [norm_mul, norm_algebraMap', norm_pow]; gcongr; exact h.1) (by simpa using ((hc i).const_sub (c i)).norm.mul_const (R ^ i))
    rw [Finset.sum_const_zero] at this
    refine this.congr' (hn.mono fun k e => ?_)
    have a := minpoly.aeval ℚ_[p] (z k)
    rw [aeval_eq_sum_range, e] at a
    simp only [Algebra.smul_def] at a
    simp [P, eval_finset_sum, sub_mul, a]
  by_contra no
  push Not at no
  have far : ∀ a, ∃ ε > (0 : ℝ), ∀ᶠ k in 𝒰, ε ≤ ‖z k - a‖ := fun a => by
    have := no a
    rw [Metric.tendsto_nhds] at this
    push Not at this
    obtain ⟨ε, e, h⟩ := this
    exact ⟨ε, e, h.mono fun k h => by rwa [dist_eq_norm] at h⟩
  have low : ∀ s : Multiset (Qb p), ∃ ε > (0 : ℝ), ∀ᶠ k in 𝒰, ε ≤ ‖eval (z k) (s.map fun a => X - C a).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | cons a s i =>
      obtain ⟨ε, e, h⟩ := i
      obtain ⟨δ, e', h'⟩ := far a
      refine ⟨δ * ε, mul_pos e' e, (h.and h').mono fun k h => ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, eval_sub, eval_X, eval_C]
      exact mul_le_mul h.2 h.1 e.le (norm_nonneg _)
  obtain ⟨ε, e, k⟩ := low P.roots
  rw [← (IsAlgClosed.splits P).eq_prod_roots_of_monic mo] at k
  obtain ⟨k, h1, h2⟩ := (k.and (Metric.tendsto_nhds.1 t0 ε e)).exists
  rw [dist_zero_right] at h2
  exact h2.not_ge h1
theorem lo_O4 : O4 := by
  intro p _ X hp S l fi ne ad co 𝒰 y v dg
  have inv : ∀ (x : X.Ω) (R : ℝ), 0 < R → ¬ (∀ᶠ k in 𝒰, x ∈ y k ∧ ‖X.ev (y k) x‖ ≤ R) → ∀ᶠ k in 𝒰, x⁻¹ ∈ y k ∧ ‖X.ev (y k) x⁻¹‖ ≤ R⁻¹ := fun x R r n =>
    (Ultrafilter.eventually_not.2 n).mono fun k h => by
      by_cases m : x ∈ y k
      · have l := not_le.1 fun a => h ⟨m, a⟩
        have := inv_mem_and_ev_inv (v k) m (norm_pos_iff.1 (r.trans l))
        exact ⟨this.1, by rw [this.2, norm_inv]; exact inv_anti₀ r l.le⟩
      · exact ⟨(inv_mem_and_ev_inv_eq_zero_of_notMem (v k) m).1, by rw [(inv_mem_and_ev_inv_eq_zero_of_notMem (v k) m).2, norm_zero]; positivity⟩
  let W : X.ValuationRings :=
    { carrier := {x | ∃ R : ℝ, ∀ᶠ k in 𝒰, x ∈ y k ∧ ‖X.ev (y k) x‖ ≤ R}
      mul_mem' := fun ⟨R, a⟩ ⟨R', b⟩ => ⟨R * R', (a.and b).mono fun k ⟨a, b⟩ => ⟨mul_mem a.1 b.1, by
        rw [place_ev_mul (v k) a.1 b.1, norm_mul]; exact mul_le_mul a.2 b.2 (norm_nonneg _) ((norm_nonneg _).trans a.2)⟩⟩
      one_mem' := ⟨1, .of_forall fun k => ⟨one_mem _, by rw [placeValue_one (v k), norm_one]⟩⟩
      add_mem' := fun ⟨R, a⟩ ⟨R', b⟩ => ⟨R + R', (a.and b).mono fun k ⟨a, b⟩ => ⟨add_mem a.1 b.1, by rw [place_ev_add (v k) a.1 b.1]; exact norm_add_le_of_le a.2 b.2⟩⟩
      zero_mem' := ⟨0, .of_forall fun k => ⟨zero_mem _, by rw [place_ev_zero (v k), norm_zero]⟩⟩
      neg_mem' := fun ⟨R, a⟩ => ⟨R, a.mono fun k a => ⟨neg_mem a.1, by rw [place_ev_neg (v k) a.1, norm_neg]; exact a.2⟩⟩
      mem_or_inv_mem' := fun x => (em _).imp (fun h => ⟨1, h⟩) fun n => ⟨_, inv x 1 one_pos n⟩ }
  have w : IsPlaceTrivialOnConstants ℚ_[p] W := Pl_iff_ne_top_and_c_mem.2 ⟨fun e => by
    have all : ∀ x, x ∈ W := fun x => e ▸ trivial
    obtain ⟨t, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 ne)
    obtain ⟨d, hd⟩ := dg t m
    obtain ⟨R, hR⟩ := all t
    obtain ⟨a, ha⟩ := exists_tendsto_ultrafilter_of_natDegree_le 𝒰 (fun k => X.ev (y k) t) d R (hR.mono fun k h => ⟨h.2, hd _ ⟨k, rfl⟩ h.1⟩)
    obtain ⟨R', h'⟩ := all (t - X.c a)⁻¹
    have n0 : t - X.c a ≠ 0 := fun e => n (sub_eq_zero.1 e ▸ IntermediateField.algebraMap_mem _ a)
    have t0 : Tendsto (fun k => ‖X.ev (y k) t - a‖ * R') 𝒰 (𝓝 0) := by simpa using (ha.sub_const a).norm.mul_const R'
    obtain ⟨k, h1, h2, h3⟩ := (hR.and (h'.and (t0.eventually_lt_const one_pos))).exists
    have e := place_ev_mul (v k) (sub_mem h1.1 (c_mem_valuationSubring (v k) a)) h2.1
    rw [mul_inv_cancel₀ n0, placeValue_one (v k), place_ev_sub (v k) h1.1 (c_mem_valuationSubring (v k) a), placeValue_const (v k)] at e
    have := congrArg norm e
    rw [norm_one, norm_mul] at this
    exact h3.not_ge (this.le.trans (mul_le_mul_of_nonneg_left h2.2 (norm_nonneg _))), fun a => ⟨‖a‖, .of_forall fun k => ⟨c_mem_valuationSubring (v k) a, by rw [placeValue_const (v k)]⟩⟩⟩
  refine ⟨W, w, fun f _ m => ?_⟩
  have s := Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (valuation_sub_placeValue_lt_one w m)
  obtain ⟨R, hR⟩ := m
  refine ⟨hR.mono fun k h => h.1, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_⟩
  have : ∀ᶠ k in 𝒰, ‖X.ev (y k) (f - X.c (X.ev W f))‖ ≤ ε := by
    rcases s with s | s
    · exact .of_forall fun k => by rw [s, place_ev_zero (v k), norm_zero]; exact e.le
    · simpa using (inv _ ε⁻¹ (inv_pos.2 e) fun h => s ⟨_, h⟩).mono fun k h => h.2
  refine (this.and hR).mono fun k h => ?_
  rw [place_ev_sub (v k) h.2.1 (c_mem_valuationSubring (v k) _), placeValue_const (v k)] at h
  rw [Metric.mem_closedBall, dist_eq_norm]; exact h.1
end ProPGrothendieck.FibreSums
