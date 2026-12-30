import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleChart.SecondFoxExpression

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
theorem y2_ev {I J B S : Type} [Finite I] [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [CompleteSpace S] [T2Space S]
    [IsLinearTopology S S] (φ : B →+* MvPowerSeries J S) (c : Continuous φ) (a : I → MvPowerSeries J S) (ha : ∀ i, IsTopologicallyNilpotent (constantCoeff (a i))) :
    ∃ ev : MvPowerSeries I B →+* MvPowerSeries J S, Continuous ev ∧ (∀ r, ev (C r) = φ r) ∧ ∀ i, ev (X i) = a i := by
  have he : HasEval a := ⟨fun i => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (ha i), by simp [Filter.cofinite_eq_bot]⟩
  exact ⟨eval₂Hom c he, coe_eval₂Hom c he ▸ continuous_eval₂ c he, fun i => by rw [coe_eval₂Hom, eval₂_C], fun i => by rw [coe_eval₂Hom, eval₂_X]⟩
theorem y2_cm {I B S : Type} [CommRing B] [CommRing S] [TopologicalSpace B] [TopologicalSpace S] {φ : B →+* S} (c : Continuous φ) : Continuous (map (σ := I) φ) :=
  continuous_pi fun d => c.comp (WithPiTopology.continuous_coeff _ d)
theorem y2_pt {p : ℕ} [Fact p.Prime] {I : Type} [Finite I] (f : MvPowerSeries (I × Bool) ℤ_[p]) (f0 : f ≠ 0) : ∃ g : MvPowerSeries I ℤ_[p], g ≠ 0 ∧ ∀ (ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (ζ ζ' : I → ℂ_[p]),
    Continuous ev → ev g ≠ 0 → (∀ i, ζ i * ζ' i = 1 ∧ ‖ζ i - 1‖ < 1 ∧ ‖ζ' i - 1‖ < 1 ∧ ‖ev (X i)‖ < 1) →
    ∃ e : _ →+* MvPowerSeries I ℂ_[p], Continuous e ∧ (∀ i, e (X (i, true)) = C (ζ i) * (1 + X i) - 1 ∧ e (X (i, false)) = C (ev (X i))) ∧ e f ≠ 0 := by
  have := isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  have cC : ∀ {J B : Type} [CommRing B] [TopologicalSpace B], Continuous (C : B →+* MvPowerSeries J B) := WithPiTopology.continuous_C
  obtain ⟨σ, σ1, -, σ2⟩ := y2_ev (I := I × Bool) (J := I) (S := MvPowerSeries I ℤ_[p]) (C.comp C) (cC.comp cC) (fun q => cond q.2 (X q.1) (C (X q.1))) (by
    rintro ⟨i, _ | _⟩ <;> exact WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp))
  obtain ⟨r, r1, r2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : I => X (i, false)) (by simp)
  obtain ⟨τ, τ1, τ2, τ3⟩ := y2_ev r r1 (fun i : I => X (i, true)) (by simpa using fun _ => .zero)
  have i : τ.comp σ = .id _ := continuous_eval_mvPowerSeries_ext (τ1.comp σ1) continuous_id (by rintro ⟨i, _ | _⟩ <;> simp [*])
  obtain ⟨d, hd⟩ : ∃ d, coeff d (σ f) ≠ 0 := not_forall.1 fun h => f0 (by simpa [show σ f = 0 from MvPowerSeries.ext h] using (DFunLike.congr_fun i f).symm)
  refine ⟨_, hd, fun ev ζ ζ' c n h => ?_⟩
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  let s : ∀ {a : ℂ_[p]}, ‖a‖ < 1 → S := fun m => ⟨_, mem_closedBall_zero_iff.2 m.le⟩
  have t : ∀ {a} (m : ‖a‖ < 1), IsTopologicallyNilpotent (s m) := fun m => tendsto_pow_atTop_nhds_zero_of_norm_lt_one m
  obtain ⟨e, e1, -, e2⟩ := y2_ev (I := I × Bool) (J := I) (C.comp ((zC p).codRestrict S fun z => mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)))
    (cC.comp (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).subtype_mk _)) (fun q => cond q.2 (C (s (h q.1).2.1 + 1) * (1 + X q.1) - 1) (C (s (h q.1).2.2.2))) (by
      rintro ⟨i, _ | _⟩
      exacts [by simpa using t (h i).2.2.2, by simpa using t (h i).2.1])
  obtain ⟨T, T1, T2, T3⟩ := y2_ev (J := I) C cC (fun i => C (s (h i).2.2.1 + 1) * (1 + X i) - 1) fun i => by simpa using t (h i).2.2.1
  have cs := y2_cm (I := I) (φ := S.subtype) continuous_subtype_val
  have j : (map S.subtype).comp (T.comp e) = (map ev).comp σ := continuous_eval_mvPowerSeries_ext (cs.comp (T1.comp e1)) ((y2_cm c).comp σ1) (by
    rintro ⟨i, _ | _⟩
    · simp [*, s]
    · simp [e2, T2, T3, σ2, s]
      rw [← mul_assoc, ← map_mul, (h i).1, map_one, one_mul, add_sub_cancel_left])
  refine ⟨(map S.subtype).comp e, cs.comp e1, fun i => by simp [e2, s], fun m => n ?_⟩
  have : e f = 0 := MvPowerSeries.ext fun d => Subtype.ext (by simpa using congrArg (coeff d) m)
  simpa [this] using (congrArg (coeff d) (DFunLike.congr_fun j f)).symm
end ProPGrothendieck.IR
