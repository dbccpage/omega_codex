import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
section
variable {K N I : Type} [Field K] [Fintype I] {r : ℕ}
theorem span_eq_top_of_distinct_traces [Monoid N] [NeZero r] (ρ : I → N →* Matrix (Fin r) (Fin r) K) (s : ∀ i, Submodule.span K (Set.range (ρ i)) = ⊤) (t : ∀ i j, (∀ u, (ρ i u).trace = (ρ j u).trace) → i = j) :
    Submodule.span K (Set.range fun u i => ρ i u) = ⊤ := by
  classical
  let a i := MonoidAlgebra.lift K _ N (ρ i)
  have l : ∀ i u, a i (.of K N u) = ρ i u := fun i u => MonoidAlgebra.lift_of (ρ i) u
  have sj : ∀ i, Function.Surjective (a i) := fun i m => (Submodule.span_le (p := (a i).toLinearMap.range)).2 (by rintro _ ⟨u, rfl⟩; exact ⟨_, l i u⟩) ((s i).ge trivial)
  have e : ∀ i j, j ≠ i → ∃ y, a j y = 0 ∧ a i y = 1 := fun i j n => by
    by_cases z : ∀ y, a j y = 0 → a i y = 0
    · obtain ⟨σ, h⟩ := (a j).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (sj j))
      replace h : ∀ m, a j (σ m) = m := DFunLike.congr_fun h
      have k : ∀ y, ((a i).toLinearMap ∘ₗ σ) (a j y) = a i y := fun y => sub_eq_zero.1 ((map_sub (a i) _ _).symm.trans (z _ (by rw [map_sub, h, sub_self])))
      have u : Function.Surjective ((a i).toLinearMap ∘ₗ σ) := (sj i).forall.2 fun y => ⟨_, k y⟩
      replace k : ∀ y, LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.2 u, u⟩ (a j y) = a i y := k
      obtain ⟨f, e⟩ := matrix_algEquiv_inner (.ofLinearEquiv (.ofBijective _ ⟨LinearMap.injective_iff_surjective.2 u, u⟩) (by rw [← map_one (a j), k, map_one, map_one]) ((sj j).forall₂.2 fun x y => by rw [← map_mul, k, k, k, map_mul]))
      refine (n (t j i fun v => ?_)).elim
      rw [← trace_units_conj f, ← l, (e _).trans (congrArg (· * f.1) (k _)), Units.mul_inv_cancel_right, l]
    · push Not at z
      obtain ⟨y, y1, y2⟩ := z
      exact (TwoSidedIdeal.mem_mk' {m | ∃ y, a j y = 0 ∧ a i y = m} ⟨0, by simp⟩ (by rintro _ _ ⟨u, b, rfl⟩ ⟨v, c, rfl⟩; exact ⟨u + v, by simp [b, c]⟩) (by rintro _ ⟨u, b, rfl⟩; exact ⟨-u, by simp [b]⟩)
        (by rintro m _ ⟨u, b, rfl⟩; obtain ⟨v, rfl⟩ := sj i m; exact ⟨v * u, by simp [b]⟩) (by rintro _ m ⟨u, b, rfl⟩; obtain ⟨v, rfl⟩ := sj i m; exact ⟨u * v, by simp [b]⟩) 1).1
        (IsSimpleRing.one_mem_of_ne_zero_mem _ y2 ((TwoSidedIdeal.mem_mk' ..).2 ⟨y, y1, rfl⟩))
  have e' : ∀ i (T : Finset I), ∃ y, a i y = 1 ∧ ∀ j ∈ T, j ≠ i → a j y = 0 := fun i T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j T _ ih =>
      obtain ⟨y, y1, y2⟩ := ih
      by_cases n : j = i
      · exact ⟨y, y1, by simpa [n] using y2⟩
      · obtain ⟨w, w1, w2⟩ := e i j n
        exact ⟨y * w, by simp [y1, w2], Finset.forall_mem_insert .. |>.2 ⟨fun _ => by simp [w1], fun k m o => by simp [y2 k m o]⟩⟩
  have k : ∀ y, (fun i => a i y) ∈ Submodule.span K (Set.range fun u i => ρ i u) := fun y => by
    induction y using MonoidAlgebra.induction_on with
    | of u => exact Submodule.subset_span ⟨u, funext fun i => (l i u).symm⟩
    | add x y b c => simp only [map_add]; exact add_mem b c
    | smul c x b => simp only [map_smul]; exact Submodule.smul_mem _ c b
  refine eq_top_iff.2 fun m _ => Finset.univ_sum_single m ▸ sum_mem fun i _ => ?_
  obtain ⟨y, y1, y2⟩ := e' i .univ
  obtain ⟨w, hw⟩ := sj i (m i)
  convert k (y * w) with j
  by_cases n : j = i
  · simp [n, y1, hw]
  · simp [n, y2 j (by simp) n]
theorem gram_exists_trace_form_det_ne_zero_of_span_eq_top (ρ : N → I → Matrix (Fin r) (Fin r) K) (s : Submodule.span K (Set.range ρ) = ⊤) :
    ∃ k : Fin (Fintype.card I * r ^ 2) → N, (of fun a b => ∑ i, (ρ (k a) i * ρ (k b) i).trace).det ≠ 0 := by
  classical
  obtain ⟨a, ha, hs, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range ρ)
  have e : Module.finrank K (Submodule.span K (Set.range ρ)) = Fintype.card I * r ^ 2 := by
    rw [s, finrank_top]; simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]
  generalize Module.finrank K (Submodule.span K (Set.range ρ)) = n at a ha hs hl e
  subst e
  choose k hk using ha
  refine ⟨k, fun h0 => ?_⟩
  obtain ⟨c, c0, hc⟩ := exists_vecMul_eq_zero_iff.2 h0
  refine c0 (funext (Fintype.linearIndependent_iff.1 hl c (funext fun i => ext_iff_trace_mul_right.2 fun b => ?_)))
  have := (Submodule.span_le (p := LinearMap.ker (∑ i, traceLinearMap _ K K ∘ₗ LinearMap.mulLeft K ((∑ j, c j • a j) i) ∘ₗ LinearMap.proj i))).2 (by
    rintro _ ⟨j, rfl⟩
    have := congrFun hc j
    simp only [vecMul, dotProduct, of_apply, hk, Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    simpa [Finset.sum_mul, trace_sum] using this) ((hs.trans s).ge (Submodule.mem_top (x := Pi.single i b)))
  rw [LinearMap.mem_ker, LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ n => by simp [n]) (by simp)] at this
  simpa using this
theorem trace_eq_on_commutator_of_projectively_eq [Group N] [NeZero r] (α β : N →* Matrix (Fin r) (Fin r) K) (f : GL (Fin r) K) (h : ∀ g, ∃ s : K, β g⁻¹ * f * α g = s • f.1) {g : N} (m : g ∈ commutator N) : (α g).trace = (β g).trace := by
  choose s hs using h
  have i : ∀ a b : K, a • f.1 = b • f.1 → a = b := fun a b e => smul_left_injective K f.ne_zero e
  let σ : N →* K := ⟨⟨s, i _ _ (by simp [← hs])⟩, fun a b => i _ _ (by
    dsimp only
    rw [← hs, mul_smul, ← hs b, ← smul_mul_assoc, ← mul_smul_comm, ← hs]; simp [mul_assoc])⟩
  have : s g = 1 := congrArg Units.val (Abelianization.commutator_subset_ker σ.toHomUnits m)
  have k := congrArg (β g * ·) (hs g)
  simp only [this, one_smul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at k
  rw [← trace_units_conj f, k, Units.mul_inv_cancel_right]
end
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem eval_factors_through_expansion_at_point {p : ℕ} [Fact p.Prime] {I : Type} [Finite I] (a : I → ℂ_[p]) (ha : ∀ i, ‖a i - 1‖ < 1) : ∃ F : MvPowerSeries I ℂ_[p] → ℂ_[p], ∀ (c : I → ℂ_[p]) (ev : MvPowerSeries I ℤ_[p] →+* _)
    (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]), (∀ i, ‖c i - 1‖ < 1) → Continuous ev → Continuous e → (∀ i, ev (1 + X i) = C (c i) * (1 + X i)) → (∀ i, e (1 + X i) = c i * a i) → ∀ f, e f = F (ev f) := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  have he : HasEval fun i => (⟨a i - 1, mem_closedBall_zero_iff.2 (ha i).le⟩ : S) := ⟨fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ha i), by simp [Filter.cofinite_eq_bot]⟩
  have ci : Continuous (RingHom.id S) := continuous_id
  have inj : Function.Injective (map (σ := I) S.subtype) := fun f g h => ext fun d => Subtype.ext (congrArg (coeff d) h)
  refine ⟨fun g => (eval₂Hom ci he (Function.invFun (map S.subtype) g)).1, fun c ev e hc c1 c2 e1 e2 f => ?_⟩
  let ι : ℤ_[p] →+* S := (zC p).codRestrict S fun z => mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)
  have cι : Continuous ((C (σ := I)).comp ι) := WithPiTopology.continuous_C.comp (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).subtype_mk _)
  let d i : S := ⟨c i - 1, mem_closedBall_zero_iff.2 (hc i).le⟩
  have hb : HasEval fun i => (C (d i) * (1 + X i) + X i : MvPowerSeries I S) := ⟨fun i => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (by
    simpa [IsTopologicallyNilpotent] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := d i) (hc i)), by simp [Filter.cofinite_eq_bot]⟩
  have cE : Continuous (eval₂Hom cι hb) := coe_eval₂Hom cι hb ▸ continuous_eval₂ cι hb
  have xE : ∀ i, eval₂Hom cι hb (X i) = C (d i) * (1 + X i) + X i := fun i => by rw [coe_eval₂Hom, eval₂_X]
  beta_reduce
  rw [continuous_eval_mvPowerSeries_ext (e' := (MvPowerSeries.map S.subtype).comp (eval₂Hom cι hb)) c1 (Continuous.comp (g := MvPowerSeries.map S.subtype) (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t)) cE) fun i => by
    have := e1 i
    simp only [RingHom.comp_apply, xE, map_add, map_mul, map_one, map_C, map_X, Subring.subtype_apply, d, map_sub] at this ⊢
    linear_combination this, RingHom.comp_apply, Function.leftInverse_invFun inj,
    continuous_eval_mvPowerSeries_ext (e' := S.subtype.comp ((eval₂Hom ci he).comp (eval₂Hom cι hb))) c2 (continuous_subtype_val.comp ((coe_eval₂Hom ci he ▸ continuous_eval₂ ci he).comp cE)) fun i => by
    have := e2 i
    simp only [RingHom.comp_apply, xE, map_add, map_mul, map_one] at this ⊢
    simp only [coe_eval₂Hom, eval₂_X, eval₂_C, Subring.subtype_apply, d, RingHom.id_apply]
    linear_combination this]
  rfl
end ProPGrothendieck.IR
