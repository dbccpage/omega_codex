import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.KernelSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Filter Topology AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
set_option maxHeartbeats 600000 in
theorem hasFiniteRankStableSet_of_integral_relations (hl : LogarithmsOnPolynomialFunctions) (tr : LogTranscendentalOverBounded) : P.ForallWeightPlanes fun p _ _ _ _ _ θ d α β U x a => (∀ y, x y ∈ (zC p).range) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ u γ, d = .single u γ → IsUnipotentOnCoset x t u → ShiftsPlane U x a u → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B →
    IsNilpotent (B.map constantCoeff) ∧ ∀ (S : Submodule _ _) (T : Set (U →₀ ℤ)), (∀ c, c ∈ S ↔ c ∈ PlaneCocycles (PlaneCharacter x a t) ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν.1 = 0) →
      (∀ v ∈ S.comap (Fintype.linearCombination _ b), de α β μ B 0 v ∈ S.comap (Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b)) → HasFiniteRankStableSet α β μ B (S.comap (Fintype.linearCombination _ b)) := by
  rintro p _ Q _ _ _ _ _ _ g a' b' G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ _ U su op α β x A a0' pn xr t ht u γ rfl ⟨u₀, N, u1, un⟩ ⟨σ, sh⟩ r b μ B ba
  have H := ad_k hl p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, v⟩ := universalStatement_holds p Q g a' b' G₀ p2 pp sf i1 i2 U op
  obtain ⟨-, -, e4, -⟩ := ev_of hl p Q g a' _ G₀ p2 pp sf i1 i2 E κ ct sm θ _ U su op α β x A a0' pn h z χ v t ht _ rfl
  obtain ⟨hx, x0, -, -, ⟨D, hD⟩, ha⟩ := pn
  have := (ub_of_uv pp v).1
  classical
  have uG : u ∈ κ.range := su u (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 fun o => x0 (by simpa [show γ = 0 by simpa using o, lw] using (ha 0 _ rfl).2.1.symm)))
  replace ha := fun m => (ha m _ rfl).1
  let u' : U →* U := .mk' u₀ fun y w => Subtype.ext (by simp [u1])
  choose M hM using X_pow_dvd_funLeft_sub_one_pow p2 pp v hx x0 ht (u := u') (continuous_induced_rng.2 (.congr ((uG.elim fun e o => o ▸ (sm e).1 : Continuous u).comp continuous_subtype_val) fun y => (u1 y).symm)) un (fun y => by
    exact sub_left_injective (b := (1 : ℂ_[p])) <| sub_eq_zero.1 <| congrFun (comp_sub_eq_zero_of_finite_range u₀ N (t · - 1) ((ht.range_finite.image (· - 1)).subset (Set.range_subset_iff.2 fun y => ⟨_, ⟨y, rfl⟩, rfl⟩)) (un 1 (IsLocallyConstant.const 1) (fun _ _ => rfl) _
      (Submodule.subset_span ⟨ht.continuous.sub continuous_const, fun y w => by simp; ring⟩))) y) (σ := σ) fun y => (congrArg x (u1 y)).trans (sh _ y.2).1
  replace hM := fun j => hM j A D ha hD fun y => (congrArg A (u1 y)).trans (sh _ y.2).2
  generalize hk : (LinearMap.funLeft _ _ u' - 1 : Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) = k at hM
  obtain ⟨l, el⟩ : ∃ l, l = Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b := ⟨_, rfl⟩
  have lr : LinearMap.range l = PlaneCocycles (PlaneCharacter x A t) := el ▸ (Fintype.range_linearCombination ..).trans ba.2.1
  have li : Function.Injective l := el ▸ ba.1.fintypeLinearCombination_injective
  have dv (T : Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) {f : PolynomialPowerSeries ℂ_[p]⟦X⟧} {c : U → _} (o : ∀ y, f ∣ c y) (y) : f ∣ T c y := by
    choose c' e using o
    rw [show c = f • c' from funext e, map_smul]; exact dvd_mul_right ..
  have F (j w y) : X ^ (j + 1) ∣ aw (l w y) - l (de α β μ B 0 w) y - ∑ m ∈ .range (M j), (γ * ((-1) ^ m / (m + 1))) • (k ^ (m + 1)) (l w) y := X_pow_dvd_iff_coeff_eq_zero.2 fun i n e o => by
    obtain ⟨q, c⟩ := (ax_ad_eq_de H op su (fun c m => (e4 c m).2) ba l el).2 0 w i n e
    have s (N : ℕ) : xt i n e (l w) ((u ^ N) y) - xt i n e (l w) y = ∑ m ∈ .range (M j), N.choose (m + 1) * cf i n e ((k ^ (m + 1)) (l w) y) := by
      have : ∀ c y, xt i n e c ((u ^ N) y.1) = cf i n e (((k + 1) ^ N) c y) := by
        rw [← hk, sub_add_cancel]
        induction N with
        | zero => exact fun c => extendByZero_apply_coe₂ i n e
        | succ N I => exact fun c y => by rw [pow_succ, pow_succ', MulAut.mul_apply, ← u1, I]; rfl
      rw [this, extendByZero_apply_coe₂, (Commute.one_right k).add_pow, Finset.sum_range_succ']
      simp only [cf_eq_cl, one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, LinearMap.add_apply, Pi.add_apply, map_add, Module.End.one_apply, add_sub_cancel_right, LinearMap.sum_apply, Finset.sum_apply, map_sum,
        ← nsmul_eq_mul', LinearMap.smul_apply, Pi.smul_apply, map_nsmul, ← nsmul_eq_mul]
      exact (Finset.sum_subset (Finset.range_mono (N.le_add_right (M j))) fun m _ l => by rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using l), zero_smul]).trans (Finset.sum_subset (Finset.range_mono (Nat.le_add_left ..)) fun m _ l => by
        obtain ⟨d, q⟩ := Nat.exists_eq_add_of_le' (show M j ≤ m + 1 by simp at l; omega)
        exact smul_eq_zero_of_right _ (X_pow_dvd_iff_coeff_eq_zero.1 (by rw [q, pow_add k]; exact dv (k ^ d) (hM j _ (lr.le ⟨w, rfl⟩)) y) i n e o)).symm
    have := tendsto_nhds_unique (ad_tend H uG q y) (by simpa only [s, Finset.mul_sum, ← mul_assoc, one_mul] using tendsto_finsetSum (.range (M j)) fun m _ => (tendsto_inv_pow_mul_choose 1 m).mul_const (cf i n e ((k ^ (m + 1)) (l w) y)))
    replace c := (extendByZero_apply_coe₂ i n e y).symm.trans (congrFun c y)
    simpa [ad, lw, this, cf_eq_cl, Finset.mul_sum, mul_assoc, sub_eq_zero] using c
  refine ⟨⟨M 0, Matrix.ext fun a c => ?_⟩, fun S T hT sd => ?_⟩
  · obtain ⟨T, c1, hT⟩ : ∃ T, Commute T k ∧ ∀ w y, X ∣ l (de α β μ B 0 w) y - (T * k) (l w) y := ⟨-∑ m ∈ .range (M 0), (γ * ((-1) ^ m / (m + 1))) • k ^ m, (Commute.sum_left _ _ _ fun m _ => (Commute.pow_self ..).smul_left _).neg_left, fun w y => by
      simpa [Finset.sum_mul, pow_succ k, sub_sub, aw_eq_X_mul_dw] using dvd_sub (dvd_mul_right X (dw (l w y))) (pow_one (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) ▸ F 0 w y :)⟩
    have this (n : ℕ) : ∃ w, (∀ y, X ∣ l w y - ((T * k) ^ n) (l (Pi.single c 1)) y) ∧ ∀ a, constantCoeff (w a) = (B.map constantCoeff ^ n) a c := by
      induction n with
      | zero => exact ⟨Pi.single c 1, by simp, fun a => by simp [Pi.single_apply, Matrix.one_apply, apply_ite constantCoeff]⟩
      | succ n I => exact I.elim fun w o => ⟨_, fun y => by simpa [pow_succ' (T * k)] using dvd_add (hT w y) (dv (T * k) (c := l w - _) o.1 y), fun a => by simp [de, pow_succ', Matrix.mul_apply, mulVec, dotProduct, o.2]⟩
    obtain ⟨w, w1, w2⟩ := this (M 0)
    choose d hd using fun y => (dvd_sub_left (by rw [c1.mul_pow]; exact (dvd_pow_self X one_ne_zero).trans (dv (T ^ M 0) (hM 0 _ (lr.le ⟨_, rfl⟩)) y))).1 (w1 y)
    have m := mem_planeCocycles_iff.1 (lr.le ⟨w, rfl⟩)
    obtain ⟨w', rfl⟩ := lr.ge (mem_planeCocycles_iff.2 ⟨continuous_iff_continuous_cf.2 fun i n j => by simpa [hd, Function.comp_def, cf] using continuous_iff_continuous_cf.1 m.1 i n (j + 1), fun y z => mul_left_cancel₀ X_ne_zero (by simpa [hd, mul_add, mul_left_comm] using m.2 y z)⟩ : d ∈ _)
    simp [← w2, li ((funext hd).trans (map_smul l X w').symm)]
  rw [← el] at sd ⊢
  let J := mp (substExpSubalgebra p).val.toRingHom
  have : IsDomain (PolynomialPowerSeries (substExpSubalgebra p)) := inferInstance
  refine ⟨substExpSubalgebra p, h + h + 1, (S.comap l).toAddSubgroup ⊓ (AddSubgroup.pi .univ fun _ => J.range.toAddSubgroup).comap l.toAddMonoidHom, tr p, fun w o => ⟨o.1, ⟨sd w o.1, fun y _ => mem_range_map_substExpSubalgebra_iff.2 fun j i => ?_⟩,
    fun f => ⟨Submodule.smul_mem _ _ o.1, fun y _ => show l (J f • w) y ∈ J.range by rw [map_smul]; exact J.range.mul_mem ⟨f, rfl⟩ (o.2 y trivial)⟩⟩, fun w => ?_, fun w o => ?_⟩
  · have s (m) : ∀ y, (k ^ m) (l w) y ∈ J.range := by
      induction m with
      | zero => exact (o.2 · trivial)
      | succ m I => exact fun y => by rw [pow_succ', Module.End.mul_apply]; nth_rw 1 [← hk]; exact sub_mem (I _) (I _)
    have := X_pow_dvd_iff.1 (F j w y) j j.lt_succ_self
    rw [sub_right_comm, map_sub, sub_eq_zero] at this
    rw [LinearMap.toAddMonoidHom_coe, ← this, map_sub, map_sum, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    refine sub_mem ?_ (sum_mem fun m _ => by rw [coeff_coeff_smul]; exact (substExpSubalgebra p).smul_mem (mem_range_map_substExpSubalgebra_iff.1 (s _ y) j i) _)
    rcases j with _ | j
    · simp [aw_eq_X_mul_dw]
    · simpa [aw_eq_X_mul_dw, coeff_coeff_dw] using derivative_of_mem_substExpSubalgebra (mem_range_map_substExpSubalgebra_iff.1 (s 0 y) j i)
  · choose c e using fun i e => (w i).2.2 (z e) trivial
    obtain ⟨f, f1, i, f2⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent (PolynomialPowerSeries (substExpSubalgebra p)) c => by simpa using q.fintype_card_le_finrank
    refine ⟨f, fun q => f2 (congrFun q i), li (((e4 _ (lr.le ⟨_, rfl⟩)).1 (funext fun d => ?_)).trans (map_zero l).symm)⟩
    simpa [e, show mp ((substExpSubalgebra p).val : substExpSubalgebra p →+* ℂ_[p]⟦X⟧) = J from rfl] using congrArg (J <| · d) f1
  obtain ⟨i, x0⟩ := l2_x (ub_of_uv pp v) hx x0
  obtain ⟨c, -, c2⟩ := l2_u p2 pp v i
  obtain ⟨ev, e1, e2, -⟩ := ev_ex hx ha ht hD (ub_of_uv pp v)
  obtain ⟨c1, c2⟩ := c2 ev _ e2 e1
  choose c' hc using fun e y => mem_range_map_substExpSubalgebra_of_continuous (ub_of_uv pp v) xr ha ht e2 e1 (c e y)
  choose s hs using fun e => lr.ge (c1 e)
  have q (ν : T) (y : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Finsupp.linearCombination ℤ (∑ e, y e • ev ∘ c e) ν.1 = ∑ e, J (Finsupp.linearCombination ℤ (c' e) ν.1) * y e := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum, map_sum, map_zsmul, Finset.sum_mul, J, hc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp; ring)
  obtain ⟨o1, o2⟩ := (hT _).1 (Submodule.smul_mem _ (PlaneCharacter x A t (z i) - 1) o)
  obtain ⟨f, f0, m⟩ := ker_le_span_of_integral_relations (j := Polynomial.mapRingHom (substExpSubalgebra p).val.toRingHom) (Polynomial.map_injective _ Subtype.val_injective) .univ (fun (ν : T) e => Finsupp.linearCombination ℤ (c' e) ν.1) (l w ∘ z) (by simp) fun ν =>
    (q ν _).symm.trans (c2 _ (lr.le ⟨w, rfl⟩) ▸ o2 ν :)
  have ls (y) : l (Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) s y) = ∑ e, y e • ev ∘ c e := by simp [Fintype.linearCombination_apply, hs]
  refine ⟨constantCoeff (f * (PlaneCharacter x A t (z i) - 1)), by rw [map_mul, l2_c]; exact mul_ne_zero f0 (Polynomial.C_ne_zero.2 (x0 t)), _, Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (Fintype.linearCombination _ s) m), fun a => ?_⟩
  · rintro _ ⟨_, ⟨y, y1, rfl⟩, rfl⟩
    refine ⟨(hT ..).2 ⟨lr.le ⟨_, rfl⟩, fun ν => ?_⟩, fun d _ => ⟨∑ e, y e * c' e d, by simp [ls, ← hc, J, mp]⟩⟩
    rw [ls, q]
    exact (Finset.sum_congr rfl fun e _ => (map_mul J ..).symm).trans ((map_sum J ..).symm.trans ((congrArg J (y1.2 ν)).trans (map_zero J)))
  rw [map_smul, li ((ls (l w ∘ z)).trans ((c2 _ (lr.le ⟨w, rfl⟩)).trans (map_smul l _ w).symm))]
  simp [X_dvd_iff, mul_assoc]
theorem integralRelations_of_nodalCurveReduction (hl : LogarithmsOnPolynomialFunctions) (tr : LogTranscendentalOverBounded) : BoundedCoefficientsPlaneShift := fun p _ Q _ _ _ _ _ _ g a' b' G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn K k1 k2 k3 xr t ht u γ e uc sh r b μ B ba =>
  (hasFiniteRankStableSet_of_integral_relations hl tr p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn xr t ht u γ e uc sh r b μ B ba).imp_right fun h n => (l2_w k1 n).elim fun T hT =>
    h _ T (hT _) (wordKilledCocycles_isSaturatedStable hl (ev_of hl) p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn K k1 k2 k3 t ht r b μ B n _ ba rfl).2
end ProPGrothendieck.SO.A
