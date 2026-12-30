import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.Extension

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem artinSchreier_monic_and_natDegree : (X ^ p - X - C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]).Monic ∧ (X ^ p - X - C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]).natDegree = p := by
  have l : (X + C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]).natDegree < p := by rw [natDegree_X_add_C]; exact (Fact.out : p.Prime).one_lt
  rw [sub_sub]; exact ⟨monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.2 l)), by rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using l), natDegree_X_pow]⟩
theorem artinSchreier_irreducible : Irreducible (X ^ p - X - C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]) := by
  have hp : p.Prime := Fact.out
  have mo : (X ^ 2 - C (X ^ p - X) : (PrimeFieldAlgClosure p)[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have pr := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := PrimeFieldAlgClosure p))
  have h : Irreducible (X ^ 2 - C (X ^ p - X) : (PrimeFieldAlgClosure p)[X][X]) := irreducible_of_eisenstein_criterion pr (by rw [mo.leadingCoeff]; exact (Ideal.ne_top_iff_one _).1 pr.ne_top) (fun n hn => by
      rw [degree_X_pow_sub_C two_pos, Nat.cast_lt] at hn
      rw [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C, zero_sub]
      split_ifs
      · exact neg_mem (Ideal.mem_span_singleton.2 (dvd_sub (dvd_pow_self _ hp.ne_zero) dvd_rfl))
      · simp) (by rw [degree_X_pow_sub_C two_pos]; norm_num) (fun h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C_zero] at h
      simpa [coeff_X_pow, hp.one_lt.ne] using X_pow_dvd_iff.1 h 1 one_lt_two) mo.isPrimitive
  have := (Associated.refl _).neg_right.irreducible ((MulEquiv.irreducible_iff (Bivariate.swap (R := PrimeFieldAlgClosure p))).2 h)
  convert this using 1
  simp [Bivariate.swap_X, Bivariate.swap_Y]
instance a0_dom : IsDomain (Rb p) := AdjoinRoot.isDomain_of_prime artinSchreier_irreducible.prime
def a0_m (x : QuadraticArtinSchreierPoint p) : Ideal (Rb p) := Ideal.span {AdjoinRoot.mk _ (C (X - C x.1.1)), AdjoinRoot.mk _ (X - C (C x.1.2))}
def a0_ev (x : QuadraticArtinSchreierPoint p) : Rb p →+* PrimeFieldAlgClosure p := AdjoinRoot.lift (evalRingHom x.1.1) x.1.2 (by simp [-map_pow, x.2])
theorem a0_ker (x : QuadraticArtinSchreierPoint p) : a0_m x ≤ RingHom.ker (a0_ev x) := Ideal.span_le.2 (by rintro _ (rfl | rfl) <;> simp [a0_ev])
theorem a0_co {x y : QuadraticArtinSchreierPoint p} (h : x ≠ y) : IsCoprime (a0_m x) (a0_m y) := by
  have u {a b : PrimeFieldAlgClosure p} (h : a ≠ b) {r : Rb p} (m : r - AdjoinRoot.mk _ (C (C a)) ∈ a0_m x) (m' : r - AdjoinRoot.mk _ (C (C b)) ∈ a0_m y) : IsCoprime (a0_m x) (a0_m y) :=
    Ideal.isCoprime_iff_sup_eq.2 (Ideal.eq_top_of_isUnit_mem _ (sub_mem (Ideal.mem_sup_right m') (Ideal.mem_sup_left m)) (by
      rw [sub_sub_sub_cancel_left, ← map_sub, ← map_sub, ← map_sub]; exact (((sub_ne_zero.2 h).isUnit.map _).map _).map _))
  by_cases e : x.1.1 = y.1.1
  · exact u (fun e' => h (Subtype.ext (Prod.ext e e'))) (r := AdjoinRoot.mk _ X) (Ideal.subset_span (Or.inr (map_sub _ _ _).symm)) (Ideal.subset_span (Or.inr (map_sub _ _ _).symm))
  · exact u e (r := AdjoinRoot.mk _ (C X)) (Ideal.subset_span (Or.inl (by simp only [map_sub]))) (Ideal.subset_span (Or.inl (by simp only [map_sub])))
theorem a0_lt {k R : Type} [Field k] [CommRing R] [Algebra k R] {I J : Ideal R} (h : I < J) [Module.Finite k (R ⧸ I)] : Module.finrank k (R ⧸ J) < Module.finrank k (R ⧸ I) := by
  let f := (Ideal.Quotient.factorₐ k h.le).toLinearMap
  have := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (Ideal.Quotient.factor_surjective h.le), finrank_top] at this
  obtain ⟨x, j, i⟩ := SetLike.exists_of_lt h
  have : Module.finrank k (LinearMap.ker f) ≠ 0 := fun z => i (Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.finrank_eq_zero.1 z).le (Ideal.Quotient.eq_zero_iff_mem.2 j : f (Ideal.Quotient.mk I x) = 0)))
  omega
theorem a0_fin {g : Rb p} (g0 : g ≠ 0) {I : Ideal (Rb p)} (h : g ∈ I) : Module.Finite (PrimeFieldAlgClosure p) (Rb p ⧸ I) := by
  have b := (AdjoinRoot.powerBasis' (artinSchreier_monic_and_natDegree (p := p)).1).basis
  exact (Ideal.quotientEquivDirectSum (PrimeFieldAlgClosure p) b (I := I) fun e => g0 (e.le h)).symm.finiteDimensional
theorem sum_le_finrank_quotient_prod_pointIdeal {g : Rb p} (g0 : g ≠ 0) (s : Finset (QuadraticArtinSchreierPoint p)) (n : QuadraticArtinSchreierPoint p → ℕ) (h : g ∈ ∏ x ∈ s, a0_m x ^ n x) : ∑ x ∈ s, n x ≤ Module.finrank (PrimeFieldAlgClosure p) (Rb p ⧸ ∏ x ∈ s, a0_m x ^ n x) := by
  classical
  have pw (x I) (k : ℕ) (h : g ∈ a0_m x ^ k * I) : k + Module.finrank (PrimeFieldAlgClosure p) (Rb p ⧸ I) ≤ Module.finrank (PrimeFieldAlgClosure p) (Rb p ⧸ a0_m x ^ k * I) := by
    induction k with
    | zero => rw [pow_zero, one_mul, zero_add]
    | succ k ih =>
      rw [pow_succ' (a0_m x), mul_assoc] at h ⊢
      have := a0_fin g0 h
      have := ih (Ideal.mul_le_right h)
      have := a0_lt (k := PrimeFieldAlgClosure p) (I := a0_m x * (a0_m x ^ k * I)) (lt_of_le_not_ge Ideal.mul_le_right fun l => by
        obtain ⟨r, r1, r0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ (IsNoetherian.noetherian _) l
        rw [(mul_eq_zero.1 (r0 g (Ideal.mul_le_right h))).resolve_right g0] at r1
        simpa using a0_ker x r1)
      omega
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx] at h ⊢
    rw [Finset.sum_insert hx]
    have := ih (Ideal.mul_le_right h)
    have := pw x (∏ x ∈ s, a0_m x ^ n x) (n x) h
    omega
theorem a0_holds : A0 := by
  intro p _ _
  have hp : p.Prime := Fact.out
  refine ⟨fun a j n h => ?_, fun g E g0 E0 m d => AddSubgroup.subset_closure ⟨E0, g, ?_⟩⟩
  · have a0 : a ≠ 0 := fun e => by simp [e, Nat.sub_ne_zero_of_lt hp.one_lt] at h
    let φ := iterateFrobenius (PrimeFieldAlgClosure p) p n
    let f : QuadraticArtinSchreierPoint p → QuadraticArtinSchreierPoint p := fun x => a3_p a h j ⟨(φ x.1.1, φ x.1.2), by simp only [← map_pow, ← map_sub, x.2]⟩
    have fi : f.Injective := fun x y e => Subtype.ext (Prod.ext (φ.injective (mul_left_cancel₀ a0 (congrArg (·.1.1) e))) (φ.injective (mul_left_cancel₀ (pow_ne_zero 2 a0) (add_right_cancel (congrArg (·.1.2) e)))))
    let c : PrimeFieldAlgClosure p →+* Rb p := (AdjoinRoot.mk _).comp (C.comp C)
    have : CharP (Rb p) p := charP_of_injective_ringHom c.injective p
    have u : c a⁻¹ * c a = 1 := by rw [← map_mul, inv_mul_cancel₀ a0, map_one]
    have r : (AdjoinRoot.mk _ X : Rb p) ^ p - AdjoinRoot.mk _ X - AdjoinRoot.mk _ (C X) ^ 2 = 0 := by simp only [← map_pow, ← map_sub, AdjoinRoot.mk_self]
    let θ : Rb p →+* Rb p := AdjoinRoot.lift (eval₂RingHom (c.comp φ) (c a⁻¹ * AdjoinRoot.mk _ (C X))) (c a⁻¹ ^ 2 * (AdjoinRoot.mk _ X - (j : Rb p))) (by
      have e : (c a⁻¹ ^ 2) ^ p = c a⁻¹ ^ 2 := by rw [← pow_sub_one_mul hp.ne_zero, ← map_pow, ← map_pow, inv_pow, inv_pow, h, inv_one, map_one, one_mul]
      rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_pow (eval₂RingHom _ _), coe_eval₂RingHom, eval₂_X, mul_pow, e, sub_pow_char, show (j : Rb p) ^ p = j from map_natCast (frobenius _ p) j]
      linear_combination c a⁻¹ ^ 2 * r)
    have un : IsUnit (c a⁻¹) := (inv_ne_zero a0).isUnit.map c
    have tm x : (a0_m x).map θ = a0_m (f x) := by
      rw [a0_m, a0_m, Ideal.map_span, Set.image_pair, Ideal.span_insert, Ideal.span_insert, ← Ideal.span_singleton_mul_left_unit un (AdjoinRoot.mk _ (C _)), ← Ideal.span_singleton_mul_left_unit (un.pow 2) (AdjoinRoot.mk _ (X - _))]
      congr 3
      · rw [AdjoinRoot.lift_mk, eval₂_C, map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C, map_sub, map_sub]
        show _ - c (φ _) = _ * (_ - c (a * φ _))
        rw [map_mul]; linear_combination c (φ x.1.1) * u
      · rw [AdjoinRoot.lift_mk, eval₂_sub, eval₂_X, eval₂_C, coe_eval₂RingHom, eval₂_C, map_sub]
        show _ - c (φ _) = _ * (_ - c (a ^ 2 * φ _ + j))
        rw [map_add, map_mul, map_pow c, map_natCast]; linear_combination c (φ x.1.2) * (c a⁻¹ * c a + 1) * u
    refine existsUnique_of_exists_of_unique ⟨(QuotientAddGroup.map (PrincipalDivisors₃ p) (PrincipalDivisors₃ p) (Finsupp.mapDomain.addMonoidHom f) ((AddSubgroup.closure_le _).2 fun E hE => hE.2.1.elim fun g hg => AddSubgroup.subset_closure ⟨Finsupp.mapDomain_nonneg hE.1, θ g, ?_⟩)).toIntLinearMap, fun x y e => ?_⟩
      fun F G a b => a3_ext fun x => (a x (f x) rfl).trans (b x (f x) rfl).symm
    · have := congrArg (Ideal.mapHom θ) hg
      rw [mE, map_finsuppProd] at this
      refine ((Finsupp.prod_mapDomain_index_inj fi).trans (Finsupp.prod_congr fun x _ => ?_)).trans (this.trans ((Ideal.map_span θ _).trans (by simp)))
      rw [map_pow (Ideal.mapHom θ)]; exact congrArg (· ^ _) (tm x).symm
    · obtain rfl : y = f x := Subtype.ext e
      exact congrArg _ Finsupp.mapDomain_single
  · have h : g ∈ ∏ x ∈ E.support, a0_m x ^ (E x).toNat := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime fun x _ y _ h => (a0_co h).pow]
      exact Ideal.mem_iInf.2 fun x => Ideal.mem_iInf.2 fun _ => by have := m x; rwa [mE, Finsupp.prod_single_index (by simp)] at this
    have := a0_fin g0 (Ideal.mem_span_singleton_self g)
    refine (((Ideal.span_singleton_le_iff_mem _).2 h).eq_or_lt.resolve_right fun l => ?_).symm
    have := (sum_le_finrank_quotient_prod_pointIdeal g0 _ _ h).trans_lt (a0_lt l)
    rw [finrank_quotient_span_eq_natDegree_norm (AdjoinRoot.powerBasis' artinSchreier_monic_and_natDegree.1).basis g0, ← Nat.cast_lt (α := ℤ), Nat.cast_sum, Finset.sum_congr rfl fun x _ => Int.toNat_of_nonneg (E0 x)] at this
    exact this.not_ge d
end ProPGrothendieck.CurvesOverTowers
