import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CurveStabilizer
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SheetUnits

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise nonZeroDivisors
def IsSimpleRootOffRoots {K : Type} [Field K] (N d : K[X]) (x : K) : Prop := N.eval x = 0 ∧ (derivative N).eval x ≠ 0 ∧ d.eval x ≠ 0
theorem exists_ne_zero_isSimpleRootOffRoots_map {R K ι : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K] [IsAlgClosed K] [Fintype ι] (N d : R[X]) (w : R →+* K) (s : ι → K) (i : s.Injective)
    (h : ∀ j, IsSimpleRootOffRoots (N.map w) (d.map w) (s j)) : ∃ F : R, F ≠ 0 ∧ ∀ a : R →+* K, a F ≠ 0 → ∃ s' : ι → K, s'.Injective ∧ ∀ j, IsSimpleRootOffRoots (N.map a) (d.map a) (s' j) := by
  classical
  rcases isEmpty_or_nonempty ι with o | ⟨⟨j₀⟩⟩
  · exact ⟨1, one_ne_zero, fun a _ => ⟨s, i, o.elim⟩⟩
  obtain ⟨M, hM⟩ : ∃ M, M = derivative N * d := ⟨_, rfl⟩
  obtain ⟨Q, ⟨g, k, e, gM⟩, mi⟩ := wellFounded_dvdNotUnit.has_min {Q | ∃ g k, N = Q * g ∧ g ∣ M ^ k} ⟨N, 1, 0, by simp⟩
  have q0 : Q.map w ≠ 0 := fun o => (h j₀).2.1 (by rw [e, Polynomial.map_mul, o]; simp)
  have Q0 : Q ≠ 0 := fun o => q0 (by simp [o])
  have rp : IsRelPrime Q M := fun u ⟨Q', a⟩ b => by_contra fun n => mi Q' ⟨u * g, k + 1, by rw [e, a]; ring, by rw [pow_succ']; exact mul_dvd_mul b gM⟩
    ⟨fun o => Q0 (by simp [a, o]), u, n, by rw [a, mul_comm]⟩
  have := Classical.arbitrary (NormalizedGCDMonoid R)
  have ij := IsFractionRing.injective R (FractionRing R)
  obtain ⟨u, v, uv⟩ : IsCoprime (Q.map (algebraMap R (FractionRing R))) (M.map (algebraMap _ _)) := IsRelPrime.isCoprime fun u a b => by
    obtain ⟨c, c0, hc⟩ := IsLocalization.integerNormalization_spec R⁰ u
    have : (IsLocalization.integerNormalization R⁰ u).primPart.map (algebraMap _ _) ∣ u := by
      have := map_dvd (algebraMap R (FractionRing R)) (IsLocalization.integerNormalization R⁰ u).primPart_dvd
      rwa [hc, Algebra.smul_def, Polynomial.algebraMap_apply, (isUnit_C.2 ((map_ne_zero_iff _ ij).2 (nonZeroDivisors.ne_zero c0)).isUnit).dvd_mul_left] at this
    exact isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (ne_zero_of_dvd_ne_zero ((Polynomial.map_ne_zero_iff ij).2 Q0) a)
      (rp ((isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map (this.trans a)) ((isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map (this.trans b)))
  obtain ⟨b, b0, hb⟩ := IsLocalization.integerNormalization_spec R⁰ u
  obtain ⟨c, c0, hc⟩ := IsLocalization.integerNormalization_spec R⁰ v
  generalize IsLocalization.integerNormalization R⁰ u = U at hb
  generalize IsLocalization.integerNormalization R⁰ v = V at hc
  have bz : C c * U * Q + C b * V * M = C (b * c) := map_injective _ ij (by
    simp only [Polynomial.map_add, Polynomial.map_mul, hb, hc, map_C, map_mul, Algebra.smul_def, Polynomial.algebraMap_apply]
    linear_combination C (algebraMap R (FractionRing R) b) * C (algebraMap R (FractionRing R) c) * uv)
  have dg : Fintype.card ι ≤ Q.natDegree := by
    refine le_trans ?_ (natDegree_map_le (f := w))
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ i]
    refine card_le_degree_of_subset_roots fun x m => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 m
    have := (h j).1
    rw [e, Polynomial.map_mul, eval_mul] at this
    refine (mem_roots q0).2 ((mul_eq_zero.1 this).resolve_right fun o => ?_)
    have := eval_dvd (x := s j) (map_dvd w gM)
    rw [o, zero_dvd_iff, hM, Polynomial.map_pow, eval_pow, Polynomial.map_mul, eval_mul, ← derivative_map] at this
    exact pow_ne_zero _ (mul_ne_zero (h j).2.1 (h j).2.2) this
  refine ⟨b * c * Q.leadingCoeff, mul_ne_zero (nonZeroDivisors.ne_zero (mul_mem b0 c0)) (leadingCoeff_ne_zero.2 Q0), fun a o => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at o
  have S : ∀ x, (Q.map a).eval x = 0 → IsSimpleRootOffRoots (N.map a) (d.map a) x := fun x z => ⟨by rw [e, Polynomial.map_mul, eval_mul, z, zero_mul], by
    have := congrArg (fun f => (f.map a).eval x) bz
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, z, mul_zero, zero_add, map_C, eval_C, hM, ← derivative_map] at this
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul (this ▸ o.1))⟩
  have nd : (Q.map a).roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    rw [count_roots]
    by_contra! l
    have z : (Q.map a).eval x = 0 := isRoot_iterate_derivative_of_lt_rootMultiplicity (one_pos.trans l)
    have z' : (derivative (Q.map a)).eval x = 0 := isRoot_iterate_derivative_of_lt_rootMultiplicity l
    exact (S x z).2.1 (by rw [e, Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_mul, z, z']; simp)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := (Q.map a).roots.toFinset) (by
    rwa [Fintype.card_coe, Multiset.toFinset_card_of_nodup nd, IsAlgClosed.card_roots_eq_natDegree, natDegree_map_of_leadingCoeff_ne_zero _ o.2])
  exact ⟨fun j => f j, Subtype.val_injective.comp f.injective, fun j => S _ (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (f j).2))⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem denseRange_algebraMap_padicComplex : DenseRange (algebraMap (Qb p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
theorem exists_hasDerivAt_ser_euler {φ : ℕ → ℂ_[p]} {ρ : ℝ} (r0 : 0 < ρ) (h : Bd φ ρ) {z : ℂ_[p]} (l : ‖z‖ ≤ ρ) : ∃ D, HasDerivAt (ser (th φ)) D z ∧ z * D = ser (th (th φ)) z ∧ (z = 0 → D = φ 1) := by
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  let P := FormalMultilinearSeries.ofScalars ℂ_[p] (th φ)
  have zr : (‖z‖₊ : ENNReal) < P.radius := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (l.trans_lt (lt_mul_of_one_lt_left r0 p1))) (P.le_radius_of_bound 1 (r := ⟨p * ρ, by positivity⟩) fun k => by
    rw [FormalMultilinearSeries.ofScalars_norm, th, norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ k)) (pow_nonneg (NNReal.coe_nonneg _) _)).trans (h.2 k))
  have H := P.hasFPowerSeriesOnBall (pos_of_gt zr)
  rw [show P.sum = ser (th φ) from FormalMultilinearSeries.ofScalarsSum_eq_tsum _] at H
  have d := (H.hasFDerivAt zr).differentiableAt
  rw [zero_add] at d
  refine ⟨_, d.hasDerivAt, ?_, ?_⟩
  · have := (H.fderiv.hasSum (y := z) (by simpa using (show ‖z‖ₑ < _ from zr))).mapL (ContinuousLinearMap.apply ℂ_[p] ℂ_[p] z)
    simp only [ContinuousLinearMap.apply_apply, FormalMultilinearSeries.derivSeries_apply_diag, P, FormalMultilinearSeries.ofScalars_apply_eq, zero_add, fderiv_eq_smul_deriv, smul_eq_mul] at this
    refine (HasSum.tsum_eq ((hasSum_nat_add_iff' 1).1 ?_)).symm
    simpa [th, mul_assoc] using this
  · rintro rfl
    simpa [P, th] using H.hasFPowerSeriesAt.deriv
theorem exists_simple_zero_of_isSimpleRootOffRoots_prod {ι : Type} [Fintype ι] {N d : ℂ_[p][X]} {a : Qb p} {ρ : ℝ} (r0 : 0 < ρ) {φ : ι → ℕ → ℂ_[p]} (h : ∀ q, Bd (φ q) ρ) {k : ℕ}
    (e : ∀ u : Qb p, ‖u‖ ≤ ρ → N.eval (a + u : ℂ_[p]) * u ^ k = d.eval (a + u : ℂ_[p]) * ∏ q, ser (th (φ q)) u) {z : ℂ_[p]} (l : ‖z‖ ≤ ρ) (z0 : z ≠ 0) (s : IsSimpleRootOffRoots N d (a + z)) : ∃ q, IsSimpleZeroOfDlogForm 0 (φ q) z := by
  classical
  have o := IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) r0.ne'
  have df : ∀ q, ∀ u ∈ Metric.closedBall (0 : ℂ_[p]) ρ, DifferentiableAt ℂ_[p] (ser (th (φ q))) u := fun q u m => (exists_hasDerivAt_ser_euler r0 (h q) (by simpa using m)).elim fun _ b => b.1.differentiableAt
  have E : Set.EqOn (fun u : ℂ_[p] => N.eval (a + u) * u ^ k) (fun u : ℂ_[p] => d.eval (a + u) * ∏ q, ser (th (φ q)) u) (Metric.closedBall (0 : ℂ_[p]) ρ) :=
    Set.EqOn.of_subset_closure (by rintro _ ⟨m, u, rfl⟩; exact e u (by simpa using m)) (by fun_prop)
      (ContinuousOn.mul (by fun_prop) (continuousOn_finsetProd _ fun q _ u m => (df q u m).continuousAt.continuousWithinAt)) Set.inter_subset_left (denseRange_algebraMap_padicComplex.open_subset_closure_inter o)
  have m : z ∈ Metric.closedBall (0 : ℂ_[p]) ρ := by simpa using l
  have := E m
  simp only [s.1, zero_mul] at this
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 this.symm).resolve_left s.2.2)
  obtain ⟨D, d1, d2, -⟩ := exists_hasDerivAt_ser_euler r0 (h q) l
  refine ⟨q, z0, by simp [hq], d2 ▸ mul_ne_zero z0 fun D0 => ?_⟩
  have g : DifferentiableAt ℂ_[p] (fun u : ℂ_[p] => d.eval (a + u) * ∏ j ∈ Finset.univ.erase q, ser (th (φ j)) u) z :=
    ((d.hasDerivAt _).comp_const_add _ _).differentiableAt.mul (DifferentiableAt.fun_finsetProd fun j _ => df j z m)
  have := (((N.hasDerivAt _).comp_const_add (a : ℂ_[p]) z).mul (hasDerivAt_pow k z)).unique ((d1.mul g.hasDerivAt).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds m) fun u n => (E n).trans (by
    simp only [Pi.mul_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), mul_left_comm])))
  simp [D0, hq, s.1, s.2.1, z0] at this
variable {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {ι κ : Type} [Fintype ι] [Fintype κ] {r : ι → X.Au} {G : κ → X.Ω}
def IsNormFormQuotient (t : X.Ω) (r : ι → X.Au) (G : κ → X.Ω) (N : MvPolynomial κ (Qb p)[X]) (d : (Qb p)[X]) : Prop :=
  d ≠ 0 ∧ MvPolynomial.map (aeval t).toRingHom N = MvPolynomial.C (aeval t d) * ∏ q, ∑ i, MvPolynomial.C (r q (G i)) * MvPolynomial.X i
theorem exists_normFormQuotient (ht : Transcendental (Qb p) t) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) (g : ∀ i, ∀ s ∈ J, s (G i) = G i) : ∃ N d, IsNormFormQuotient t r G N d := by
  classical
  unfold IsNormFormQuotient
  generalize hA : (∏ q, ∑ i, MvPolynomial.C (r q (G i)) * MvPolynomial.X i : MvPolynomial κ X.Ω) = A
  have : ∀ m, A.coeff m ∈ IntermediateField.adjoin (Qb p) {t} := fun m => (mem_adjoin_iff_fixed ht).2 fun s a => by
    choose f f1 f2 using fun q => R.2 _ (mul_mem a (R.1 q))
    have b : f.Bijective := Finite.injective_iff_bijective.1 fun q q' o => (R.2 _ (R.1 q')).unique (by simpa [o, mul_assoc] using mul_mem (inv_mem (f1 q)) (f1 q')) (by simp)
    refine (CompatibilityTheory.MvPolynomial.coeff_map (s : X.Ω →+* X.Ω) A m).symm.trans (congrArg _ ?_)
    rw [← hA, map_prod]
    refine Fintype.prod_bijective f b _ _ fun q => ?_
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← g i _ (f1 q), ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rfl
  choose P Q q1 _ q2 using fun m => exists_monic_coprime_aeval_div ht (this m)
  refine ⟨∑ m ∈ A.support, MvPolynomial.monomial m (P m * ∏ n ∈ A.support.erase m, Q n), ∏ n ∈ A.support, Q n, Finset.prod_ne_zero_iff.2 fun n _ => (q1 n).ne_zero, ?_⟩
  conv_rhs => rw [A.as_sum]
  rw [map_sum, ← A.as_sum]
  nth_rw 4 [A.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m o => ?_
  (first | (unfold MvPolynomial.coeff at *; (rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, q2 m, ← Finset.mul_prod_erase _ _ o, map_mul (aeval t), mul_right_comm, mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero), ← map_mul])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, q2 m, ← Finset.mul_prod_erase _ _ o, map_mul (aeval t), mul_right_comm, mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero), ← map_mul])) | ((first | rewrite [MvPolynomial.map_monomial] | (unfold MvPolynomial.coeff; rewrite [MvPolynomial.map_monomial]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [MvPolynomial.map_monomial]) | (have hh_ := MvPolynomial.map_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @MvPolynomial.map_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [MvPolynomial.map_monomial] | simp only [MvPolynomial.map_monomial] | skip); (first | rewrite [MvPolynomial.C_mul_monomial] | (unfold MvPolynomial.coeff; rewrite [MvPolynomial.C_mul_monomial]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [MvPolynomial.C_mul_monomial]) | (have hh_ := MvPolynomial.C_mul_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @MvPolynomial.C_mul_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [MvPolynomial.C_mul_monomial] | simp only [MvPolynomial.C_mul_monomial] | skip); (first | rewrite [q2 m] | (unfold MvPolynomial.coeff; rewrite [q2 m]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [q2 m]) | (have hh_ := q2 m; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @q2 m; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [q2 m] | simp only [q2 m] | skip); (first | rewrite [← Finset.mul_prod_erase _ _ o] | (unfold MvPolynomial.coeff; rewrite [← Finset.mul_prod_erase _ _ o]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← Finset.mul_prod_erase _ _ o]) | (have hh_ := Finset.mul_prod_erase _ _ o; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @Finset.mul_prod_erase _ _ o; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← Finset.mul_prod_erase _ _ o] | simp only [← Finset.mul_prod_erase _ _ o] | skip); (first | rewrite [map_mul (aeval t)] | (unfold MvPolynomial.coeff; rewrite [map_mul (aeval t)]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [map_mul (aeval t)]) | (have hh_ := map_mul (aeval t); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @map_mul (aeval t); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [map_mul (aeval t)] | simp only [map_mul (aeval t)] | skip); (first | rewrite [mul_right_comm] | (unfold MvPolynomial.coeff; rewrite [mul_right_comm]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [mul_right_comm]) | (have hh_ := mul_right_comm; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @mul_right_comm; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [mul_right_comm] | simp only [mul_right_comm] | skip); (first | rewrite [mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero)] | (unfold MvPolynomial.coeff; rewrite [mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero)]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero)]) | (have hh_ := mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero)] | simp only [mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 m).ne_zero)] | skip); (first | rewrite [← map_mul] | (unfold MvPolynomial.coeff; rewrite [← map_mul]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← map_mul]) | (have hh_ := map_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @map_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← map_mul] | simp only [← map_mul] | skip); (try with_reducible rfl)))
  rfl
theorem normForm_eval_at_place_eq_mul_prod {N d} (h : IsNormFormQuotient t r G N d) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : t ∈ W) (g : ∀ q i, r q (G i) ∈ W) {K : Type} [CommRing K] (j : Qb p →+* K) (c : κ → K) :
    N.eval₂ (eval₂RingHom j (j (X.ev W t))) c = j (d.eval (X.ev W t)) * ∏ q, ∑ i, j (X.ev W (r q (G i))) * c i := by
  let θ : (Qb p)[X] →+* W := (aeval t).toRingHom.codRestrict W fun f => (aeval_mem_and_ev_aeval v m f).1
  have e : MvPolynomial.map θ N = MvPolynomial.C (θ d) * ∏ q, ∑ i, MvPolynomial.C ⟨_, g q i⟩ * MvPolynomial.X i := MvPolynomial.map_injective W.subtype Subtype.val_injective (by
    rw [MvPolynomial.map_map]
    simp only [map_sum, map_mul, map_prod, MvPolynomial.map_C, MvPolynomial.map_X]
    exact h.2)
  have := congrArg (MvPolynomial.eval₂Hom (j.comp (placeValueRingHom v)) c) e
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_map_hom] at this
  rw [← (aeval_mem_and_ev_aeval v m d).2]
  refine Eq.trans (congrArg (N.eval₂ · c) (RingHom.ext fun f => ?_)) this
  exact (eval₂_at_apply j _).trans (congrArg j (aeval_mem_and_ev_aeval v m f).2.symm)
def normFormEval {K : Type} [CommRing K] (j : Qb p →+* K) (c : κ → K) (N : MvPolynomial κ (Qb p)[X]) : K[X] := N.eval₂ (mapRingHom j) (C ∘ c)
omit [Fintype κ] in
theorem map_normFormEval {K L : Type} [CommRing K] [CommRing L] (j : Qb p →+* K) (c : κ → K) (N) (f : K →+* L) : (normFormEval j c N).map f = normFormEval (f.comp j) (f ∘ c) N :=
  (MvPolynomial.eval₂_comp_left (mapRingHom f) _ _ _).trans (by rw [normFormEval, mapRingHom_comp]; congr 1; funext i; simp)
omit [Fintype κ] in
theorem eval_normFormEval {K : Type} [CommRing K] (j : Qb p →+* K) (c : κ → K) (N) (x : K) : (normFormEval j c N).eval x = N.eval₂ (eval₂RingHom j x) c :=
  (MvPolynomial.eval₂_comp_left (evalRingHom x) _ _ _).trans (by
    congr 1
    · exact RingHom.ext fun f => eval_map j x
    · funext i; simp)
end ProPGrothendieck.CurvesOverTowers
