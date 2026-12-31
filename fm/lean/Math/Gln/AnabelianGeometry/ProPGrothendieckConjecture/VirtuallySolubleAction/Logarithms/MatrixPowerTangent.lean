import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.PowerSeries.FirstAxisModP

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative IsLocalRing Matrix
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]
theorem exists_direction_map_residue_ne_zero {f : dvL p I} (h : ¬ (p : dvL p I) ∣ f) : ∃ m : I → ℕ, ∀ y : I → ℕ, (∀ i, (y i : ZMod p) ≠ 0) → ∀ τ, isTranslationAlong (fun i => ((p ^ m i * y i : ℕ) : ℤ_[p])) τ → (τ f).map (residue _) ≠ 0 := by
  let σ := (Fintype.equivFin I).symm
  obtain ⟨k, -, c, mc, mn⟩ := PowerSeriesLayers.c2_wt (p := p) _ {d | PadicInt.toZMod (coeff (Finsupp.equivFunOnFinite.symm (d ∘ σ.symm)) f) ≠ 0} (by
    by_contra o
    have : ∀ d : I →₀ ℕ, (p : ℤ_[p]) ∣ coeff d f := fun d => by
      rw [← PadicInt.norm_lt_one_iff_dvd, ← IR.toZMod_eq_zero_iff_norm_lt_one₃]
      exact by_contra fun w => o ⟨d ∘ σ, by simpa [Function.comp_assoc] using w⟩
    choose q e using this
    exact h ⟨q, MvPowerSeries.ext fun d => (e d).trans (by rw [← map_natCast C]; exact (coeff_C_mul d q _).symm)⟩)
  refine ⟨k ∘ σ.symm, fun y y0 τ T z => ?_⟩
  let N := ∑ i, p ^ k i * c i
  let φ := (PowerSeries.map (PadicInt.toZMod.comp constantCoeff)).comp τ
  let l : dvL p I →+ ZMod p := (PowerSeries.coeff N).toAddMonoidHom.comp φ.toAddMonoidHom
  have cz : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := continuous_of_continuousAt_zero PadicInt.toZMod (by
    rw [ContinuousAt, map_zero, nhds_discrete (ZMod p), Filter.tendsto_pure]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x m => (IR.toZMod_eq_zero_iff_norm_lt_one₃ x).2 (by simpa using m))
  have cl : Continuous l := cz.comp ((WithPiTopology.continuous_constantCoeff _).comp ((WithPiTopology.continuous_coeff _ _).comp T.1))
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom (PowerSeries.C_injective) p
  let U i : PowerSeries (ZMod p) := ∑ j ∈ Finset.range (y i), (1 + PowerSeries.X ^ p ^ k (σ.symm i)) ^ j
  have e i : φ (X i) = .X ^ p ^ k (σ.symm i) * U i := by
    have := congrArg (PowerSeries.map (PadicInt.toZMod.comp constantCoeff)) (T.2.2 i)
    rw [binomialSeries_natCast, map_mul, map_pow, pow_mul, map_add _ 1 PowerSeries.X, add_pow_char_pow] at this
    have k := mul_geom_sum (1 + PowerSeries.X ^ p ^ k (σ.symm i) : PowerSeries (ZMod p)) (y i)
    rw [add_sub_cancel_left] at k
    rw [k, eq_sub_iff_add_eq']
    simpa [φ] using this
  have ml : ∀ d a, l (monomial d a) = PadicInt.toZMod a * if ∑ i, p ^ k i * d (σ i) ≤ N then PowerSeries.coeff (N - ∑ i, p ^ k i * d (σ i)) (∏ i, U i ^ d i) else 0 := fun d a => by
    show PowerSeries.coeff N (φ _) = _
    rw [monomial_eq', Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, show φ (C a) = .C (PadicInt.toZMod a) by simp [φ, T.2.1], PowerSeries.coeff_C_mul]
    simp only [map_prod, map_pow, e, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow_mul', ← σ.sum_comp, σ.symm_apply_apply]
  have := ((WithPiTopology.hasSum_of_monomials_self f).map l cl).unique (hasSum_single (Finsupp.equivFunOnFinite.symm (c ∘ σ.symm)) fun d o => by
    rw [Function.comp, ml]
    split_ifs with v
    · exact mul_eq_zero_of_left (by_contra fun y => o (by rw [← mn (d ∘ σ) (by simpa [Function.comp_assoc] using y) v]; simp [Function.comp_assoc])) _
    · exact mul_zero _)
  rw [Function.comp, ml, if_pos (by simp [N]), show N - _ = 0 by simp [N]] at this
  refine mul_ne_zero mc ?_ (this.symm.trans ((IR.toZMod_eq_zero_iff_norm_lt_one₃ _).2 (PadicInt.mem_nonunits.1 (mt isUnit_iff_constantCoeff.2 ?_))))
  · simp [U, Finset.prod_eq_zero_iff, y0, hp.out.ne_zero]
  · exact (residue_eq_zero_iff _).1 (congrArg (PowerSeries.coeff N) z)
theorem dvd_pow_of_zeros_over_finite_order_points {F B : PowerSeries (dvL p I)} (h : F.map (residue _) ≠ 0) (k : ∀ E : _ →+* ℂ_[p], Continuous E → isFiniteOrderPoint (E.comp PowerSeries.C) → E F = 0 → E B = 0) : ∃ d, F ∣ B ^ d := by
  have : IsAdicComplete (maximalIdeal (dvL p I)) (dvL p I) := by
    rw [← IsAdicComplete.congr_ringEquiv _ (renameEquiv ℤ_[p] (Fintype.equivFin I)).toRingEquiv, map_ringEquiv_maximalIdeal]; exact (isAdicComplete_and_uniqueFactorization_mvPowerSeries _).1
  obtain ⟨P, u, H⟩ := F.exists_isWeierstrassFactorization h
  obtain ⟨q, r, -, e⟩ := B.exists_isWeierstrassDivision h
  have m := H.isDistinguishedAt.monic
  have : P ∣ r ^ P.natDegree := (Polynomial.modByMonic_eq_zero_iff_dvd m).1 (Polynomial.ext fun n => eq_zero_of_finiteOrderPoint_vanishing fun v t => by
    have m' := m.map v
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ m, (Polynomial.modByMonic_eq_zero_iff_dvd m').2, Polynomial.coeff_zero]
    rw [Polynomial.map_pow, ← m.natDegree_map v, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.prod_replicate, ← Multiset.map_const']
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic m').dvd.trans (Multiset.prod_dvd_prod_of_dvd _ _ fun s w => Polynomial.dvd_iff_isRoot.2 ?_)
    have w : P.eval₂ v s = 0 := Polynomial.eval_map v s ▸ Polynomial.isRoot_of_mem_roots w
    obtain ⟨E, c, a, b⟩ := exists_continuous_powerSeries_ringHom_X_eq t.1 (s := s) (lt_of_not_ge fun l => by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at w
      refine (Finset.sum_induction _ (‖·‖ < ‖s‖ ^ P.natDegree) (fun x y a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)) (norm_zero.trans_lt (pow_pos (one_pos.trans_le l) _)) fun i j => ?_).ne (by rw [w, norm_neg, norm_pow])
      rw [norm_mul, norm_pow]
      exact (mul_lt_of_lt_one_left (by positivity) (norm_map_lt_one_of_not_isUnit t.1 (H.isDistinguishedAt.mem (Finset.mem_range.1 j)))).trans_le (pow_le_pow_right₀ l (Finset.mem_range.1 j).le))
    have j (Q : Polynomial (dvL p I)) : E Q = Q.eval₂ v s := DFunLike.congr_fun (Polynomial.ringHom_ext (f := E.comp Polynomial.coeToPowerSeries.ringHom) (g := Polynomial.eval₂RingHom v s) (by simpa using a) (by simpa using b)) Q
    have z : E F = 0 := by rw [H.eq_mul, map_mul, j, w, zero_mul]
    have := k E c (by rwa [show E.comp PowerSeries.C = v from RingHom.ext a]) z
    rwa [e, map_add, map_mul, z, zero_mul, zero_add, j, ← Polynomial.eval_map] at this)
  refine ⟨P.natDegree, ?_⟩
  have a : F ∣ (r : PowerSeries (dvL p I)) ^ P.natDegree := by
    rw [H.eq_mul, H.isUnit.mul_right_dvd]; simpa using map_dvd Polynomial.coeToPowerSeries.ringHom this
  simpa using ((Dvd.intro q (eq_sub_of_add_eq e.symm)).trans (sub_dvd_pow_sub_pow _ _ P.natDegree)).add a
theorem exists_tangent_matrix_powers {G : Matrix I I ℤ_[p]} (u : IsUnit G) : ∃ N ≠ 0, ∃ (A : Matrix I I ℤ_[p]) (φ : ℕ → ℕ) (B : ℕ → Matrix I I ℤ_[p]), (∀ t, A *ᵥ t = 0 → G ^ N *ᵥ t = t) ∧ Tendsto φ atTop atTop ∧ Tendsto B atTop (𝓝 A) ∧
    ∀ k, ∃ m, G ^ m = 1 + p ^ φ k • B k := by
  let π : Matrix I I ℤ_[p] →+* _ := (PadicInt.toZModPow 2).mapMatrix
  obtain ⟨N, N0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (u.map π).unit)
  replace e : π (G ^ N) = 1 := by simpa using congrArg Units.val e
  have k {M} (z : π M = 0) : ∃ W, M = p • p • W := by
    have : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ M i j := fun i j => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; exact congrFun (congrFun z i) j
    choose W w using this
    exact ⟨.of W, Matrix.ext fun i j => by rw [w]; simp [-nsmul_eq_mul, sq, mul_assoc, nsmul_eq_mul p (_ : ℤ_[p])]⟩
  have : ∀ n, ∃ V, (G ^ N) ^ p ^ n - 1 = p ^ n • ((1 + p • V) * (G ^ N - 1)) := fun n => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n b =>
      obtain ⟨V, b⟩ := b
      obtain ⟨W, w⟩ := k (M := ∑ i ∈ Finset.range p, ((G ^ N) ^ p ^ n) ^ i - p • 1) (by simp [-map_pow, map_pow π (G ^ N), map_pow π ((G ^ N) ^ _), e])
      refine ⟨W + V + p • (W * V), ?_⟩
      rw [pow_succ, pow_mul, ← geom_sum_mul, b, eq_add_of_sub_eq w, ← smul_add, smul_mul_smul_comm, mul_comm p, ← mul_assoc]
      congr 2
      simp only [add_mul, mul_add, smul_add, smul_mul_smul_comm, mul_smul, one_mul, mul_one]
      abel
  choose V hV using this
  have : CompactSpace (Matrix I I ℤ_[p]) := Pi.compactSpace
  have : FirstCountableTopology (Matrix I I ℤ_[p]) := inferInstanceAs (FirstCountableTopology (I → I → ℤ_[p]))
  obtain ⟨W, φ, m, t⟩ := CompactSpace.tendsto_subseq V
  refine ⟨N, N0.ne', (1 + p • W) * (G ^ N - 1), φ, _, fun x z => ?_, m.tendsto_atTop, ((t.const_smul p).const_add 1).mul_const _, fun k => ⟨N * p ^ φ k, by rw [pow_mul]; exact eq_add_of_sub_eq' (hV _)⟩⟩
  rw [← mulVec_mulVec] at z
  have := eq_zero_of_mulVec_eq_zero (fun d => by
    have := PadicInt.toZMod.map_det (1 + p • W)
    rw [d, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)] at this
    simp at this) z
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
end ProPGrothendieck.VirtuallySolubleAction
