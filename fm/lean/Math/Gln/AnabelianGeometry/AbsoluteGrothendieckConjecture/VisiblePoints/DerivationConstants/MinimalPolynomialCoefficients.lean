import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.TwistedDerivations
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

theorem exists_const_near_of_near_rational_function {R : Type} [NormedField R] [IsUltrametricDist R] [CharZero R] {k : ℕ}
    (δ : Fin k → Derivation ℤ R R) (y : Fin k → R)
    (hy : ∀ j i, δ j (y i) = if i = j then 1 else 0) (hn : ∀ i, ‖y i‖ = 1)
    (hB : ∀ j w, hasDividedPowerBound (δ j) w ‖w‖) (K : Subfield R) (hK : ∀ c ∈ K, ∀ j, δ j c = 0) (v : R)
    (hv : ∀ j, δ j v = 0) (P Q : MvPolynomial (Fin k) K) {e : ℝ}
    (h : ‖v - MvPolynomial.eval₂ K.subtype y P / MvPolynomial.eval₂ K.subtype y Q‖ < e) :
    ∃ c ∈ K, ‖v - c‖ < e := by
  classical
  by_cases h0 : MvPolynomial.eval₂ K.subtype y Q = 0
  · rw [h0, div_zero] at h
    exact ⟨0, K.zero_mem, h⟩
  have hQ : Q.support.Nonempty := by
    rw [MvPolynomial.support_nonempty]; rintro rfl; exact h0 (MvPolynomial.eval₂_zero _ _)
  obtain ⟨m0, hm0, hmax⟩ := Q.support.exists_max_image (fun m => ‖K.subtype (Q.coeff m)‖) hQ
  have hq : ‖MvPolynomial.eval₂ K.subtype y Q‖ ≤ ‖K.subtype (Q.coeff m0)‖ := by
    rw [CompatibilityTheory.MvPolynomial.eval₂_eq']
    refine ultrametric_norm_sum_le₄ _ _ (norm_nonneg _) fun m hm => ?_
    rw [norm_mul, norm_prod]
    simp only [norm_pow, hn, one_pow, Finset.prod_const_one, mul_one]
    exact hmax m hm
  have hpos0 := norm_pos_iff.2 h0
  have hne : K.subtype (Q.coeff m0) ≠ 0 := norm_pos_iff.1 (hpos0.trans_le hq)
  have h1 := norm_coeff_le_norm_sum_monomials δ y hy hn hB (fun m => v * K.subtype (Q.coeff m) - K.subtype (P.coeff m))
    (fun m j => by
      rw [map_sub, Derivation.leibniz, hv, hK (K.subtype _) (Q.coeff m).2, hK (K.subtype _) (P.coeff m).2]; simp)
    Finset.univ (P.support ∪ Q.support) (by simp) m0 (Finset.mem_union_right _ hm0)
  have hs : ∀ (T : MvPolynomial (Fin k) K), T.support ⊆ P.support ∪ Q.support →
      ∑ m ∈ P.support ∪ Q.support, K.subtype (T.coeff m) * ∏ i, y i ^ m i =
        MvPolynomial.eval₂ K.subtype y T := fun T hT => by
    rw [CompatibilityTheory.MvPolynomial.eval₂_eq']
    exact (Finset.sum_subset hT fun m _ hm => by
      rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, map_zero, zero_mul]).symm
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  rw [hs P Finset.subset_union_left, hs Q Finset.subset_union_right] at h1
  refine ⟨_, (P.coeff m0 / Q.coeff m0).2, ?_⟩
  change ‖v - K.subtype (P.coeff m0 / Q.coeff m0)‖ < e
  rw [map_div₀, sub_div' hne, norm_div]
  rw [sub_div' h0, norm_div] at h
  exact lt_of_le_of_lt (by gcongr) h

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem mem_constants_of_derivations_eq_zero (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) {k : ℕ}
    (e : Fin k → Fin S.g) (he : Function.Injective e) (K0 : Subfield CC) (hcl : IsClosed (K0 : Set CC))
    (hC : ∀ c ∈ S.C', c ∈ K0) (hy : ∀ i, S.y i ∈ K0 ∨ ∃ j, e j = i)
    (hK : ∀ c ∈ K0, ∀ j, D (e j) c = 0) (v : S.FF0) (hv : ∀ j, gaussPartialDeriv S hD (e j) v = 0) : (v : CC) ∈ K0 := by
  classical
  change (v : CC) ∈ (K0 : Set CC)
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨P, Q, h⟩ := exists_rational_approx_gaussField S v hε
  have hr : ∀ T : MvPolynomial (Fin S.g) S.C', ∃ T' : MvPolynomial (Fin k) (K0.comap S.FF0.subtype),
      MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) T =
        MvPolynomial.eval₂ (K0.comap S.FF0.subtype).subtype (fun j => gaussFieldVariable₂ S (e j)) T' := by
    intro T
    induction T using MvPolynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C ⟨constantsInclusionGaussField S a, hC a a.2⟩, by simp⟩
    | add a b ia ib =>
      obtain ⟨a', ha⟩ := ia
      obtain ⟨b', hb⟩ := ib
      exact ⟨a' + b', by rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]⟩
    | mul_X a i ia =>
      obtain ⟨a', ha⟩ := ia
      rcases hy i with hi | ⟨j, rfl⟩
      · exact ⟨a' * MvPolynomial.C ⟨gaussFieldVariable₂ S i, hi⟩, by simp [MvPolynomial.eval₂_mul, ha]⟩
      · exact ⟨a' * MvPolynomial.X j, by simp [MvPolynomial.eval₂_mul, ha]⟩
  obtain ⟨P', hP⟩ := hr P
  obtain ⟨Q', hQ⟩ := hr Q
  rw [hP, hQ] at h
  obtain ⟨c, hc, h2⟩ := exists_const_near_of_near_rational_function (fun j => gaussPartialDeriv S hD (e j)) (fun j => gaussFieldVariable₂ S (e j))
    (fun j i => by rw [gaussDerivation_variable]; simp [he.eq_iff]) (fun i => norm_gaussFieldVariable S _) (fun j => hasDividedPowerBound_gaussPartialDeriv S hD _) _
    (fun c hc j => Subtype.ext (by rw [coe_gaussPartialDeriv_apply, hK c hc j, mul_zero]; rfl)) v hv P' Q' h
  exact ⟨c, hc, by rw [dist_eq_norm]; exact h2⟩

theorem derivation_minpoly_coeff_eq_zero (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) {v : CC} (hv : v ∈ S.FF)
    (hint : IsIntegral S.FF0 v) (j : Fin S.g) (h0 : D j v = 0) (n : ℕ) :
    gaussPartialDeriv S hD j ((minpoly S.FF0 v).coeff n) = 0 := by
  have hle : S.FF0 ≤ S.FF := coe_FF0_subset_FF S
  set q := minpoly S.FF0 v with hq
  have hpow : ∀ n : ℕ, D j (v ^ n) = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact logDerivation_apply_one hD j
    | succ n ih => rw [pow_succ, isLogDerivations_mul hD j (S.FF.pow_mem hv n) hv, ih, h0]; ring
  set r : Polynomial S.FF0 :=
    ∑ n ∈ Finset.range (q.natDegree + 1), Polynomial.monomial n (gaussPartialDeriv S hD j (q.coeff n)) with hr
  have hrc : ∀ n, r.coeff n = gaussPartialDeriv S hD j (q.coeff n) := fun n => by
    simp only [hr, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hrv : Polynomial.aeval v r = 0 := by
    have e := congrArg (D j) (minpoly.aeval S.FF0 v)
    rw [isLogDerivations_zero hD, Polynomial.aeval_eq_sum_range] at e
    change D j (∑ n ∈ Finset.range (q.natDegree + 1), ((q.coeff n : S.FF0) : CC) * v ^ n) = 0 at e
    rw [isLogDerivations_sum hD j _ _ (fun n _ =>
      S.FF.mul_mem (hle (Subtype.coe_prop _)) (S.FF.pow_mem hv n))] at e
    rw [hr, map_sum, ← mul_zero (S.y j)⁻¹, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.aeval_monomial]
    change (S.y j)⁻¹ * D j (q.coeff n) * v ^ n = (S.y j)⁻¹ * D j ((q.coeff n : CC) * v ^ n)
    rw [isLogDerivations_mul hD j (hle (Subtype.coe_prop _)) (S.FF.pow_mem hv n), hpow]
    ring
  have hr0 : r = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero S.FF0 v hne hrv
    refine absurd h1 (not_le.2 ?_)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [hrc]
    rcases hn.eq_or_lt with h | h
    · rw [← h, (minpoly.monic hint).coeff_natDegree]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero]
  rw [← hrc, hr0, Polynomial.coeff_zero]

end AbsoluteGrothendieck.W80.Ker
end
