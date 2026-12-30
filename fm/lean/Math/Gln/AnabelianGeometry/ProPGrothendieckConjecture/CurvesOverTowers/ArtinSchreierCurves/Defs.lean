import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.ReducedDivisors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
structure ArtinSchreierExponent₂ (p : ℕ) where
  ν : ℕ
  two : 2 ≤ ν
  nd : ¬ p ∣ ν
variable {p : ℕ} [Fact p.Prime] (κ : ArtinSchreierExponent₂ p)
def ArtinSchreierPoint₂ : Type := {x : PrimeFieldAlgClosure p × PrimeFieldAlgClosure p // x.2 ^ p - x.2 = x.1 ^ κ.ν}
abbrev Rb : Type := AdjoinRoot (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X])
variable {κ} in
def mE (E : ArtinSchreierPoint₂ κ →₀ ℤ) : Ideal (Rb κ) := E.prod fun x n => Ideal.span {AdjoinRoot.mk _ (C (X - C x.1.1)), AdjoinRoot.mk _ (X - C (C x.1.2))} ^ n.toNat
def ArtinSchreierPrincipalDivisors : AddSubgroup (ArtinSchreierPoint₂ κ →₀ ℤ) := .closure {E | 0 ≤ E ∧ (mE E).IsPrincipal}
abbrev ArtinSchreierClassGroup : Type := (ArtinSchreierPoint₂ κ →₀ ℤ) ⧸ ArtinSchreierPrincipalDivisors κ
variable {κ}
def InducesArtinSchreierClassMap (f : PrimeFieldAlgClosure p × PrimeFieldAlgClosure p → PrimeFieldAlgClosure p × PrimeFieldAlgClosure p) (F : Module.End ℤ (ArtinSchreierClassGroup κ)) : Prop := ∀ x y : ArtinSchreierPoint₂ κ, y.1 = f x.1 → F (Finsupp.single x 1 : ArtinSchreierPoint₂ κ →₀ ℤ) = (Finsupp.single y 1 : ArtinSchreierPoint₂ κ →₀ ℤ)
theorem ArtinSchreierExponent₂.ne : κ.ν ≠ 0 := by have := κ.two; omega
theorem artinSchreier_monic_natDegree : (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]).Monic ∧ (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]).natDegree = p := by
  have l : (X + C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]).natDegree < p := by rw [natDegree_X_add_C]; exact (Fact.out : p.Prime).one_lt
  rw [sub_sub]; exact ⟨monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.2 l)), by rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using l), natDegree_X_pow]⟩
theorem artinSchreier_irreducible₂ : Irreducible (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]) := by
  have hp : p.Prime := Fact.out
  have mo : (X ^ κ.ν - C (X ^ p - X) : (PrimeFieldAlgClosure p)[X][X]).Monic := monic_X_pow_sub_C _ κ.ne
  have pr := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := PrimeFieldAlgClosure p))
  have h : Irreducible (X ^ κ.ν - C (X ^ p - X) : (PrimeFieldAlgClosure p)[X][X]) := irreducible_of_eisenstein_criterion pr (by rw [mo.leadingCoeff]; exact (Ideal.ne_top_iff_one _).1 pr.ne_top) (fun n hn => by
      rw [degree_X_pow_sub_C κ.ne.bot_lt, Nat.cast_lt] at hn
      rw [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C, zero_sub]
      split_ifs
      · exact neg_mem (Ideal.mem_span_singleton.2 (dvd_sub (dvd_pow_self _ hp.ne_zero) dvd_rfl))
      · simp) (by rw [degree_X_pow_sub_C κ.ne.bot_lt]; exact Nat.cast_pos.2 κ.ne.bot_lt) (fun h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C_zero] at h
      simpa [coeff_X_pow, hp.one_lt.ne, κ.ne.symm] using X_pow_dvd_iff.1 h 1 one_lt_two) mo.isPrimitive
  have := (Associated.refl _).neg_right.irreducible ((MulEquiv.irreducible_iff (Bivariate.swap (R := PrimeFieldAlgClosure p))).2 h)
  convert this using 1
  simp [Bivariate.swap_X, Bivariate.swap_Y]
instance a0_dom : IsDomain (Rb κ) := AdjoinRoot.isDomain_of_prime artinSchreier_irreducible₂.prime
def a0_m (x : ArtinSchreierPoint₂ κ) : Ideal (Rb κ) := Ideal.span {AdjoinRoot.mk _ (C (X - C x.1.1)), AdjoinRoot.mk _ (X - C (C x.1.2))}
def a0_ev (x : ArtinSchreierPoint₂ κ) : Rb κ →+* PrimeFieldAlgClosure p := AdjoinRoot.lift (evalRingHom x.1.1) x.1.2 (by simp [-map_pow, x.2])
theorem a0_ker (x : ArtinSchreierPoint₂ κ) : a0_m x ≤ RingHom.ker (a0_ev x) := Ideal.span_le.2 (by rintro _ (rfl | rfl) <;> simp [a0_ev])
theorem a0_co {x y : ArtinSchreierPoint₂ κ} (h : x ≠ y) : IsCoprime (a0_m x) (a0_m y) := by
  have u {a b : PrimeFieldAlgClosure p} (h : a ≠ b) {r : Rb κ} (m : r - AdjoinRoot.mk _ (C (C a)) ∈ a0_m x) (m' : r - AdjoinRoot.mk _ (C (C b)) ∈ a0_m y) : IsCoprime (a0_m x) (a0_m y) :=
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
theorem a0_fin {g : Rb κ} (g0 : g ≠ 0) {I : Ideal (Rb κ)} (h : g ∈ I) : Module.Finite (PrimeFieldAlgClosure p) (Rb κ ⧸ I) := by
  have b := (AdjoinRoot.powerBasis' (artinSchreier_monic_natDegree (κ := κ)).1).basis
  exact (Ideal.quotientEquivDirectSum (PrimeFieldAlgClosure p) b (I := I) fun e => g0 (e.le h)).symm.finiteDimensional
theorem sum_le_finrank_quotient_prod_pow {g : Rb κ} (g0 : g ≠ 0) (s : Finset (ArtinSchreierPoint₂ κ)) (n : ArtinSchreierPoint₂ κ → ℕ) (h : g ∈ ∏ x ∈ s, a0_m x ^ n x) : ∑ x ∈ s, n x ≤ Module.finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ ∏ x ∈ s, a0_m x ^ n x) := by
  classical
  have pw (x I) (k : ℕ) (h : g ∈ a0_m x ^ k * I) : k + Module.finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) ≤ Module.finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ a0_m x ^ k * I) := by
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
theorem a3_ext {F G : Module.End ℤ (ArtinSchreierClassGroup κ)} (h : ∀ x : ArtinSchreierPoint₂ κ, F (Finsupp.single x 1 : ArtinSchreierPoint₂ κ →₀ ℤ) = G (Finsupp.single x 1 : ArtinSchreierPoint₂ κ →₀ ℤ)) : F = G := by
  ext c
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add a b u v => simp only [map_add, u, v]
  | single x n => rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul]; exact congrArg _ (h x)
def a3_p (j : ℕ) (x : ArtinSchreierPoint₂ κ) : ArtinSchreierPoint₂ κ := ⟨(x.1.1, x.1.2 + j), by
  have : (j : PrimeFieldAlgClosure p) ^ p = j := map_natCast (frobenius (PrimeFieldAlgClosure p) p) j
  show _ = _
  rw [add_pow_char, this, ← x.2]; ring⟩
def a0_f (j n : ℕ) (x : ArtinSchreierPoint₂ κ) : ArtinSchreierPoint₂ κ := a3_p j ⟨(iterateFrobenius _ p n x.1.1, iterateFrobenius _ p n x.1.2), by simp only [← map_pow, ← map_sub, x.2]⟩
theorem artinSchreier_map_aux (j n : ℕ) : (a0_f (κ := κ) j n).Injective := fun x y e => Subtype.ext (Prod.ext ((iterateFrobenius _ p n).injective (congrArg (·.1.1) e)) ((iterateFrobenius _ p n).injective (add_right_cancel (congrArg (·.1.2) e))))
theorem a0_th (j n : ℕ) : ∃ θ : Rb κ →+* Rb κ, (∀ c, θ (algebraMap (PrimeFieldAlgClosure p) _ c) = algebraMap (PrimeFieldAlgClosure p) _ (c ^ p ^ n)) ∧ ∀ E, mE (E.mapDomain (a0_f j n)) = (mE E).map θ := by
  let φ := iterateFrobenius (PrimeFieldAlgClosure p) p n
  let c : PrimeFieldAlgClosure p →+* Rb κ := (AdjoinRoot.mk _).comp (C.comp C)
  have : CharP (Rb κ) p := charP_of_injective_ringHom c.injective p
  have r : (AdjoinRoot.mk _ X : Rb κ) ^ p - AdjoinRoot.mk _ X - AdjoinRoot.mk _ (C X) ^ κ.ν = 0 := by simp only [← map_pow, ← map_sub, AdjoinRoot.mk_self]
  let θ : Rb κ →+* Rb κ := AdjoinRoot.lift (eval₂RingHom (c.comp φ) (AdjoinRoot.mk _ (C X))) (AdjoinRoot.mk _ X - (j : Rb κ)) (by
    rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_pow (eval₂RingHom _ _), coe_eval₂RingHom, eval₂_X, sub_pow_char, show (j : Rb κ) ^ p = j from map_natCast (frobenius _ p) j]
    linear_combination r)
  have tm x : (a0_m x).map θ = a0_m (a0_f j n x) := by
    rw [a0_m, a0_m, Ideal.map_span, Set.image_pair]
    congr 2
    · rw [AdjoinRoot.lift_mk, eval₂_C, map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C, map_sub, map_sub]; rfl
    · rw [AdjoinRoot.lift_mk, eval₂_sub, eval₂_X, eval₂_C, coe_eval₂RingHom, eval₂_C, map_sub]
      congr 1
      show _ - c (φ _) = _ - c (φ _ + j)
      rw [map_add, map_natCast]; ring
  refine ⟨θ, fun a => (AdjoinRoot.lift_mk _ (C (C a))).trans (by rw [eval₂_C, coe_eval₂RingHom, eval₂_C]; rfl), fun E => ?_⟩
  refine ((Finsupp.prod_mapDomain_index_inj (artinSchreier_map_aux j n)).trans (Finsupp.prod_congr fun x _ => ?_)).trans (map_finsuppProd (Ideal.mapHom θ) _ _).symm
  rw [map_pow (Ideal.mapHom θ)]; exact congrArg (· ^ _) (tm x).symm
variable (κ) in
theorem a0_mv (j n : ℕ) : ∃ F : Module.End ℤ (ArtinSchreierClassGroup κ), InducesArtinSchreierClassMap (fun x => (x.1 ^ p ^ n, x.2 ^ p ^ n + (j : PrimeFieldAlgClosure p))) F ∧ ∀ E : ArtinSchreierPoint₂ κ →₀ ℤ, F E = E.mapDomain (a0_f j n) := by
  obtain ⟨θ, -, h⟩ := a0_th (κ := κ) j n
  refine ⟨(QuotientAddGroup.map (ArtinSchreierPrincipalDivisors κ) (ArtinSchreierPrincipalDivisors κ) (Finsupp.mapDomain.addMonoidHom (a0_f j n)) ((AddSubgroup.closure_le _).2 fun E hE => hE.2.1.elim fun g hg => AddSubgroup.subset_closure ⟨Finsupp.mapDomain_nonneg hE.1, θ g,
    (h E).trans (by rw [hg]; exact (Ideal.map_span θ _).trans (by simp))⟩)).toIntLinearMap, fun x y e => ?_, fun _ => rfl⟩
  obtain rfl : y = a0_f j n x := Subtype.ext e
  exact congrArg _ Finsupp.mapDomain_single
theorem mem_artinSchreierPrincipalDivisors_of_natDegree_norm_le (g : Rb κ) (E) (g0 : g ≠ 0) (E0 : 0 ≤ E) (m : ∀ x, g ∈ mE (Finsupp.single x (E x))) (d : ((Algebra.norm (PrimeFieldAlgClosure p)[X] g).natDegree : ℤ) ≤ E.degree) : E ∈ ArtinSchreierPrincipalDivisors κ := by
  refine AddSubgroup.subset_closure ⟨E0, g, ?_⟩
  · have h : g ∈ ∏ x ∈ E.support, a0_m x ^ (E x).toNat := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime fun x _ y _ h => (a0_co h).pow]
      exact Ideal.mem_iInf.2 fun x => Ideal.mem_iInf.2 fun _ => by have := m x; rwa [mE, Finsupp.prod_single_index (by simp)] at this
    have := a0_fin g0 (Ideal.mem_span_singleton_self g)
    refine (((Ideal.span_singleton_le_iff_mem _).2 h).eq_or_lt.resolve_right fun l => ?_).symm
    have := (sum_le_finrank_quotient_prod_pow g0 _ _ h).trans_lt (a0_lt l)
    rw [finrank_quotient_span_eq_natDegree_norm (AdjoinRoot.powerBasis' artinSchreier_monic_natDegree.1).basis g0, ← Nat.cast_lt (α := ℤ), Nat.cast_sum, Finset.sum_congr rfl fun x _ => Int.toNat_of_nonneg (E0 x)] at this
    exact this.not_ge d
theorem a3_tau {τ} (mv : InducesArtinSchreierClassMap (κ := κ) (fun x => (x.1, x.2 + 1)) τ) : (∀ (k : ℕ) x, (τ ^ k) (Finsupp.single x 1 : ArtinSchreierPoint₂ κ →₀ ℤ) = (Finsupp.single (a3_p k x) 1 : ArtinSchreierPoint₂ κ →₀ ℤ)) ∧ aeval τ (cyclotomic p ℤ) = 0 ∧ τ ^ p = 1 := by
  classical
  have hp : p.Prime := Fact.out
  let t := a3_p (κ := κ)
  have tk (k : ℕ) x : (τ ^ k) (Finsupp.single x 1 : ArtinSchreierPoint₂ κ →₀ ℤ) = (Finsupp.single (t k x) 1 : ArtinSchreierPoint₂ κ →₀ ℤ) := by
    induction k with
    | zero => exact congrArg (fun y => ((Finsupp.single y 1 : ArtinSchreierPoint₂ κ →₀ ℤ) : ArtinSchreierClassGroup κ)) (Subtype.ext (by simp [t, a3_p]))
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; exact mv _ _ (by simp [t, a3_p, add_assoc])
  have z : aeval τ (cyclotomic p ℤ) = 0 := a3_ext fun x => by
    have mo : (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]).Monic ∧ (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]).natDegree = p := by
      have l : (X + C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]).natDegree < p := by rw [natDegree_X_add_C]; exact hp.one_lt
      rw [sub_sub]; exact ⟨monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.2 l)), by rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using l), natDegree_X_pow]⟩
    have nm : Algebra.norm (PrimeFieldAlgClosure p)[X] (AdjoinRoot.mk _ (C (X - C x.1.1)) : Rb κ) = (X - C x.1.1) ^ p := by
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' mo.1).basis]; simp [-map_pow, mo.2]
    have := mem_artinSchreierPrincipalDivisors_of_natDegree_norm_le (AdjoinRoot.mk _ (C (X - C x.1.1))) (∑ k ∈ Finset.range p, Finsupp.single (t k x) 1)
      (AdjoinRoot.mk_ne_zero_of_natDegree_lt mo.1 (C_ne_zero.2 (X_sub_C_ne_zero _)) (by rw [natDegree_C, mo.2]; exact hp.pos)) (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one) (fun y => by
        rw [mE, Finsupp.prod_single_index (by simp), Finsupp.finsetSum_apply]
        by_cases h : ∃ k ∈ Finset.range p, t k x = y
        · obtain ⟨k, hk, rfl⟩ := h
          rw [Finset.sum_eq_single_of_mem k hk fun i hi ne => Finsupp.single_eq_of_ne' fun e => ne
            (CharP.natCast_injOn_Iio (PrimeFieldAlgClosure p) p (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) (add_left_cancel (congrArg (·.1.2) e)))]
          simp only [Finsupp.single_eq_same, Int.toNat_one, pow_one]
          exact Ideal.subset_span (Or.inl (by simp only [t, a3_p]))
        · rw [Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne' fun e => h ⟨i, hi, e⟩]; simp) (by rw [nm]; simp [natDegree_pow])
    rw [cyclotomic_prime, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun k _ => by rw [map_pow, aeval_X, tk]]
    exact (map_sum (QuotientAddGroup.mk' (ArtinSchreierPrincipalDivisors κ)) _ _).symm.trans ((QuotientAddGroup.eq_zero_iff _).2 this)
  exact ⟨tk, z, a3_ext fun x => (tk p x).trans (congrArg (fun y => ((Finsupp.single y 1 : ArtinSchreierPoint₂ κ →₀ ℤ) : ArtinSchreierClassGroup κ)) (Subtype.ext (by simp [t, a3_p])))⟩
end ProPGrothendieck.CurvesOverTowers.N
