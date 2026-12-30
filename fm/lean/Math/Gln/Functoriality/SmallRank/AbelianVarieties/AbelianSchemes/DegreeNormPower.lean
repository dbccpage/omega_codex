import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
section
open Polynomial
noncomputable section
namespace UnitaryShimuraModels
namespace LargestSubspaceTorsionCount

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem prod_pow_deg (c : ι → ℚ[X]) (hc : ∀ i, (c i).natDegree ≤ 1) (s : Finset ι) (d : ι → ℕ) :
    (∏ i ∈ s, c i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, c i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (c i).coeff 1 ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (c a ^ d a).natDegree ≤ d a := by
      simpa using natDegree_pow_le_of_le (d a) (hc a)
    refine ⟨natDegree_mul_le.trans (add_le_add h1 ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h1 ih.1, ih.2]
    have := coeff_pow_of_natDegree_le (m := d a) (hc a)
    rw [mul_one] at this
    rw [this]

theorem sum_eq_of_mem (P : MvPolynomial ι ℚ) (e : ℕ) (hP : P.IsHomogeneous e) (m : ι →₀ ℕ)
    (hm : m ∈ P.support) : ∑ i, m i = e := by
  have := hP.degree_eq_sum_deg_support hm
  rw [this]
  exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm

theorem aeval_homog (P : MvPolynomial ι ℚ) (e : ℕ) (hP : P.IsHomogeneous e) (c : ι → ℚ[X])
    (hc : ∀ i, (c i).natDegree ≤ 1) :
    (MvPolynomial.aeval c P).natDegree ≤ e ∧
      (MvPolynomial.aeval c P).coeff e = MvPolynomial.eval (fun i => (c i).coeff 1) P := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_mul_le).trans ?_
    have h0 : (algebraMap ℚ ℚ[X] (P.coeff m)).natDegree = 0 := by
      rw [algebraMap_eq]; exact natDegree_C _
    rw [h0, zero_add, ← sum_eq_of_mem P e hP m hm]
    exact (prod_pow_deg c hc _ _).1
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [algebraMap_eq, coeff_C_mul, ← sum_eq_of_mem P e hP m hm, (prod_pow_deg c hc _ _).2]

theorem eval_scale (P : MvPolynomial ι ℚ) (e : ℕ) (hP : P.IsHomogeneous e) (t : ℚ) (a : ι → ℚ) :
    MvPolynomial.eval (fun i => t * a i) P = t ^ e * MvPolynomial.eval a P := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_eq_of_mem P e hP m hm]
  ring

omit [Fintype ι] in
theorem eval_aeval (P : MvPolynomial ι ℚ) (c : ι → ℚ[X]) (t : ℚ) :
    (MvPolynomial.aeval c P).eval t = MvPolynomial.eval (fun i => (c i).eval t) P := by
  have := MvPolynomial.comp_aeval_apply (B := ℚ) (φ := Polynomial.aeval t) c P
  simpa [MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using this

variable {Z : Type} [CommRing Z]

omit [Fintype ι] in
theorem coordPoly (b : Module.Basis ι ℤ Z) (W : Z[X]) : ∃ c : ι → ℚ[X], ∀ (T : ℤ) (i : ι),
    (c i).eval (T : ℚ) = (b.repr (W.eval (T : Z)) i : ℚ) := by
  induction W using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨c', hc'⟩ := hq
    refine ⟨fun i => c i + c' i, fun T i => ?_⟩
    simp [eval_add, hc, hc']
  | monomial n a =>
    refine ⟨fun i => monomial n (b.repr a i : ℚ), fun T i => ?_⟩
    have : a * (T : Z) ^ n = (T ^ n) • a := by
      rw [zsmul_eq_mul]; push_cast; ring
    have h2 : b.repr (a * (T : Z) ^ n) i = T ^ n * b.repr a i := by
      rw [this, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    rw [eval_monomial, eval_monomial, h2]
    push_cast
    ring

theorem keyA [IsDomain Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] (deg : Z → ℤ) (e : ℕ)
    (b : Module.Basis ι ℤ Z) (P : MvPolynomial ι ℚ) (hP : P.IsHomogeneous e)
    (hd : ∀ z, (deg z : ℚ) = MvPolynomial.eval (fun i => (b.repr z i : ℚ)) P)
    (h1 : deg 1 = 1) (hm : ∀ z z', z ≠ 0 → z' ≠ 0 → deg (z * z') = deg z * deg z') (w : Z) :
    ∃ j, j * (minpoly ℤ w).natDegree = e ∧ deg (-w) = (minpoly ℤ w).coeff 0 ^ j := by
  classical
  have : CharZero Z := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ Z)
  have hint : IsIntegral ℤ w := Algebra.IsIntegral.isIntegral w
  have hmon : (minpoly ℤ w).Monic := minpoly.monic hint
  obtain ⟨m, hmdef⟩ : ∃ m, m = minpoly ℤ w := ⟨_, rfl⟩
  rw [← hmdef] at hmon ⊢
  have hprime : Prime m := hmdef ▸ minpoly.prime_of_isIntegrallyClosed hint
  have hirr : Irreducible (m.map (algebraMap ℤ ℚ)) :=
    (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hmon).1 hprime.irreducible
  obtain ⟨mq, hmq⟩ : ∃ mq, mq = m.map (algebraMap ℤ ℚ) := ⟨_, rfl⟩
  rw [← hmq] at hirr
  have hqprime : Prime mq := hirr.prime
  have hqmon : mq.Monic := hmq ▸ hmon.map _
  have hqev : ∀ T : ℤ, mq.eval (T : ℚ) = ((m.eval T : ℤ) : ℚ) := fun T => by
    have := eval_map_apply (p := m) (algebraMap ℤ ℚ) T
    simpa [hmq] using this
  have hroot : (m.map (algebraMap ℤ Z)).IsRoot w := by
    rw [IsRoot.def, eval_map_algebraMap, hmdef]; exact minpoly.aeval ℤ w
  obtain ⟨Y, hY⟩ := dvd_iff_isRoot.2 hroot
  have hYev : ∀ T : ℤ, (((T : Z) - w) * Y.eval (T : Z)) = ((m.eval T : ℤ) : Z) := fun T => by
    have h := eval_map_apply (p := m) (algebraMap ℤ Z) T
    rw [hY] at h
    simpa using h
  obtain ⟨cY, hcY⟩ := coordPoly b Y
  obtain ⟨h, hh⟩ : ∃ h, h = MvPolynomial.aeval cY P := ⟨_, rfl⟩
  have hhev : ∀ T : ℤ, h.eval (T : ℚ) = deg (Y.eval (T : Z)) := fun T => by
    rw [hh, eval_aeval, hd]; simp only [hcY]
  obtain ⟨c, hc⟩ : ∃ c : ι → ℚ[X], c = fun i => C (b.repr 1 i : ℚ) * X - C (b.repr w i : ℚ) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = MvPolynomial.aeval c P := ⟨_, rfl⟩
  have hgev : ∀ T : ℤ, g.eval (T : ℚ) = deg ((T : Z) - w) := fun T => by
    rw [hg, eval_aeval, hd]
    congr 2
    funext i
    have : (T : Z) = T • (1 : Z) := by simp
    rw [hc, this, map_sub, map_zsmul]
    simp [mul_comm]
  have hdint : ∀ T : ℤ, deg (T : Z) = T ^ e := fun T => by
    have h2 : ((deg (T : Z) : ℤ) : ℚ) = (T : ℚ) ^ e := by
      rw [hd]
      have : (fun i => ((b.repr (T : Z) i : ℤ) : ℚ)) = fun i => (T : ℚ) * (b.repr 1 i : ℚ) := by
        funext i
        have : (T : Z) = T • (1 : Z) := by simp
        rw [this, map_zsmul]; simp
      rw [this, eval_scale P e hP, ← hd, h1]
      simp
    exact_mod_cast h2
  have hcdeg : ∀ i, (c i).natDegree ≤ 1 := fun i => by
    simp only [hc]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) ?_)
    rw [natDegree_C]; exact zero_le_one
  have hgd := aeval_homog P e hP c hcdeg
  rw [← hg] at hgd
  have hgc : g.coeff e = 1 := by
    rw [hgd.2]
    have : (fun i => (c i).coeff 1) = fun i => (b.repr 1 i : ℚ) := by
      funext i
      simp only [hc, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, one_ne_zero, if_false,
        sub_zero]
    rw [this, ← hd, h1]; simp
  have hgmon : g.Monic := monic_of_natDegree_le_of_coeff_eq_one e hgd.1 hgc
  have hgdeg : g.natDegree = e :=
    le_antisymm hgd.1 (le_natDegree_of_ne_zero (by rw [hgc]; exact one_ne_zero))
  have hprod : g * h = mq ^ e := by
    have hz : (g * h - mq ^ e) * mq = 0 := by
      refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
        (Int.cast_injective (α := ℚ))).mono ?_)
      rintro _ ⟨T, rfl⟩
      simp only [Set.mem_ofPred_eq, IsRoot.def, eval_mul, eval_sub, eval_pow, hgev, hhev, hqev]
      by_cases h0 : m.eval T = 0
      · simp [h0]
      · have h3 : ((m.eval T : ℤ) : Z) ≠ 0 := by exact_mod_cast h0
        rw [← hYev T] at h3
        have h4 := hm _ _ (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3)
        rw [hYev, hdint] at h4
        have h5 : ((deg ((T : Z) - w) : ℚ)) * (deg (Y.eval (T : Z)) : ℚ) = ((m.eval T : ℤ) : ℚ) ^ e := by
          exact_mod_cast h4.symm
        rw [h5]; simp
    have : g * h - mq ^ e = 0 := (mul_eq_zero.1 hz).resolve_right hqprime.ne_zero
    exact sub_eq_zero.1 this
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow hqprime e).1 ⟨h, hprod.symm⟩
  have hgj : g = mq ^ j := eq_of_monic_of_associated hgmon (hqmon.pow j) hj
  have hdq : mq.natDegree = m.natDegree := by
    rw [hmq]; exact hmon.natDegree_map _
  refine ⟨j, ?_, ?_⟩
  · rw [← hdq, ← hgdeg, hgj, hqmon.natDegree_pow]
  · have h0 := hgev 0
    rw [hgj, eval_pow] at h0
    have h6 := hqev 0
    simp only [Int.cast_zero, zero_sub] at h0 h6
    rw [h6] at h0
    have h7 : m.eval 0 = m.coeff 0 := (coeff_zero_eq_eval_zero m).symm
    rw [h7] at h0
    exact_mod_cast h0.symm

theorem exists_normPoly [Module.Free ℤ Z] [Module.Finite ℤ Z] (b : Module.Basis ι ℤ Z) :
    ∃ Q : MvPolynomial ι ℚ, Q.IsHomogeneous (Module.finrank ℤ Z) ∧
      ∀ z, ((Algebra.norm ℤ z : ℤ) : ℚ) = MvPolynomial.eval (fun i => (b.repr z i : ℚ)) Q := by
  classical
  refine ⟨Matrix.det (Matrix.of fun r s => ∑ k, MvPolynomial.C
    ((Algebra.leftMulMatrix b (b k) r s : ℤ) : ℚ) * MvPolynomial.X k), ?_, fun z => ?_⟩
  · rw [Matrix.det_apply', Module.finrank_eq_card_basis b]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have h0 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial ι ℚ) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by simp
    rw [h0]
    have h1 := (MvPolynomial.isHomogeneous_C ι ((Equiv.Perm.sign σ : ℤ) : ℚ)).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i => (Matrix.of fun r s => ∑ k, MvPolynomial.C
          ((Algebra.leftMulMatrix b (b k) r s : ℤ) : ℚ) * MvPolynomial.X k) (σ i) i)
        (fun _ => 1) (fun i _ => ?_))
    · simpa using h1
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
      exact (MvPolynomial.isHomogeneous_C ι _).mul (MvPolynomial.isHomogeneous_X ℚ k)
  · rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
    have h2 : ((Matrix.det (Algebra.leftMulMatrix b z) : ℤ) : ℚ) =
        Matrix.det ((Int.castRingHom ℚ).mapMatrix (Algebra.leftMulMatrix b z)) := by
      rw [← RingHom.map_det]; simp
    rw [h2]
    congr 1
    ext r s
    have h3 : Algebra.leftMulMatrix b z r s =
        ∑ k, b.repr z k * Algebra.leftMulMatrix b (b k) r s := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul]; simp
    simp [h3, mul_comm]

theorem _root_.UnitaryShimuraModels.normPow_holds : NormPow := by
  intro Z _ _ _ _ deg e ι _ b P hP hd h1 hm z
  obtain ⟨Q, hQ, hQe⟩ := exists_normPoly b
  obtain ⟨j, hj, hdj⟩ := keyA deg e b P hP hd h1 hm (-z)
  obtain ⟨i, hi, hni⟩ := keyA (fun z => Algebra.norm ℤ z) (Module.finrank ℤ Z) b Q hQ hQe
    (map_one _) (fun _ _ _ _ => map_mul _ _ _) (-z)
  simp only [neg_neg] at hdj hni
  rw [hdj, hni, ← pow_mul, ← pow_mul, ← hi, ← hj]
  congr 1
  ring

end LargestSubspaceTorsionCount
end UnitaryShimuraModels
end
end
section
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace LargestSubspaceTorsionCount

variable {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] {N : ℕ}

def emL (O E : Type) [CommRing O] [Field E] [Algebra O E] (N : ℕ) : (Fin N → O) →ₗ[O] (Fin N → E) :=
  (Algebra.linearMap O E).compLeft _

def LargestSubspaceOfSubmodule (T : Submodule O (Fin N → E)) : Submodule E (Fin N → E) where
  carrier := {y | ∀ c : E, c • y ∈ T}
  add_mem' := fun {a b} ha hb c => by
    rw [smul_add]; exact T.add_mem (ha c) (hb c)
  zero_mem' := fun c => by rw [smul_zero]; exact T.zero_mem
  smul_mem' := fun a y hy c => by
    rw [smul_smul]; exact hy _

theorem mem_Wsub_iff_forall_smul_mem (T : Submodule O (Fin N → E)) (y : Fin N → E) :
    y ∈ LargestSubspaceOfSubmodule T ↔ ∀ c : E, c • y ∈ T := Iff.rfl

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O E] in
theorem mem_of_mem_Wsub (T : Submodule O (Fin N → E)) {y : Fin N → E} (hy : y ∈ LargestSubspaceOfSubmodule T) : y ∈ T := by
  simpa using hy 1

theorem lim1 [IsAdicComplete (maximalIdeal O) O] (ϖ : O) (hϖ : Irreducible ϖ) (a : ℕ → O) :
    ∃ L : O, ∀ n, ∃ t, L = ∑ i ∈ Finset.range n, ϖ ^ i * a i + ϖ ^ n * t := by
  have hm := hϖ.maximalIdeal_eq
  obtain ⟨f, hf⟩ : ∃ f : ℕ → O, f = fun n => ∑ i ∈ Finset.range n, ϖ ^ i * a i := ⟨_, rfl⟩
  have hdvd : ∀ m n, m ≤ n → ϖ ^ m ∣ f n - f m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have : f (n + 1) - f m = (f n - f m) + ϖ ^ n * a n := by
        simp only [hf, Finset.sum_range_succ]; ring
      rw [this]
      exact dvd_add ih (Dvd.dvd.mul_right (pow_dvd_pow _ h) _)
  have hI : ∀ m, ((maximalIdeal O) ^ m • ⊤ : Ideal O) = Ideal.span {ϖ ^ m} := by
    intro m
    rw [hm, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal O) O)
    (f := f) (fun {m n} h => by
      rw [SModEq.sub_mem, hI, Ideal.mem_span_singleton]
      have := hdvd m n h
      rw [← dvd_neg, neg_sub] at this
      exact this)
  refine ⟨L, fun n => ?_⟩
  have h := hL n
  rw [SModEq.sub_mem, hI, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, ?_⟩
  have h2 : f n = ∑ i ∈ Finset.range n, ϖ ^ i * a i := by rw [hf]
  rw [← h2, mul_neg, ← ht]
  ring

theorem exists_uniformiser_adic_limit [IsAdicComplete (maximalIdeal O) O] (ϖ : O) (hϖ : Irreducible ϖ)
    (zs : ℕ → Fin N → O) : ∃ s : Fin N → O, ∀ n, ∃ t : Fin N → O,
      s = ∑ i ∈ Finset.range n, ϖ ^ i • zs i + ϖ ^ n • t := by
  choose L hL using fun j => lim1 ϖ hϖ (fun i => zs i j)
  refine ⟨L, fun n => ?_⟩
  choose t ht using fun j => hL j n
  refine ⟨t, funext fun j => ?_⟩
  simp [ht j, Finset.sum_apply]

theorem exists_den (ϖ : O) (hϖ : Irreducible ϖ) (c : E) :
    ∃ (a : O) (n : ℕ), c * algebraMap O E (ϖ ^ n) = algebraMap O E a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) c
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hϖ
  refine ⟨a * u, n, ?_⟩
  have hb' : algebraMap O E b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [← hu, map_mul, map_mul]
  field_simp

theorem split [IsAdicComplete (maximalIdeal O) O] (ϖ : O) (hϖ : Irreducible ϖ)
    (T : Submodule O (Fin N → E)) (hO : ∀ y, emL O E N y ∈ T)
    (hdiv : ∀ y ∈ T, ∃ y' ∈ T, ∃ z, y = ϖ • y' + emL O E N z) (y : Fin N → E) (hy : y ∈ T) :
    ∃ y' ∈ LargestSubspaceOfSubmodule T, ∃ z, y = y' + emL O E N z := by
  choose f hf g hg using hdiv
  obtain ⟨seq, hs0, hs1⟩ : ∃ seq : ℕ → T, seq 0 = ⟨y, hy⟩ ∧
      ∀ n, seq (n + 1) = ⟨f (seq n).1 (seq n).2, hf _ _⟩ :=
    ⟨fun n => Nat.rec ⟨y, hy⟩ (fun _ p => ⟨f p.1 p.2, hf p.1 p.2⟩) n, rfl, fun _ => rfl⟩
  obtain ⟨zs, hzs⟩ : ∃ zs : ℕ → Fin N → O, zs = fun n => g (seq n).1 (seq n).2 := ⟨_, rfl⟩
  have step : ∀ n, (seq n).1 = ϖ • (seq (n + 1)).1 + emL O E N (zs n) := fun n => by
    rw [hs1, hzs]; exact hg _ _
  have form : ∀ n, y = ϖ ^ n • (seq n).1 +
      emL O E N (∑ i ∈ Finset.range n, ϖ ^ i • zs i) := by
    intro n
    induction n with
    | zero => simp [hs0]
    | succ n ih =>
      conv_lhs => rw [ih, step n]
      simp only [Finset.sum_range_succ, map_add, map_smul]
      module
  obtain ⟨s, hs⟩ := exists_uniformiser_adic_limit ϖ hϖ zs
  refine ⟨y - emL O E N s, ?_, s, by abel⟩
  intro c
  obtain ⟨a, n, hc⟩ := exists_den ϖ hϖ c
  obtain ⟨t, ht⟩ := hs n
  have h1 : y - emL O E N s = ϖ ^ n • ((seq n).1 - emL O E N t) := by
    rw [ht, map_add, map_smul]
    conv_lhs => rw [form n]
    module
  have h2 : c • (y - emL O E N s) = a • ((seq n).1 - emL O E N t) := by
    rw [h1, ← algebraMap_smul E (ϖ ^ n), smul_smul, hc, algebraMap_smul]
  rw [h2]
  exact T.smul_mem _ (T.sub_mem (seq n).2 (hO t))

end LargestSubspaceTorsionCount
end UnitaryShimuraModels
end
end
section
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace LargestSubspaceTorsionCount

variable {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] {N : ℕ}

def Lam (T : Submodule O (Fin N → E)) : Submodule O (Fin N → O) :=
  ((LargestSubspaceOfSubmodule T).restrictScalars O).comap (emL O E N)

theorem mem_Lam (T : Submodule O (Fin N → E)) (z : Fin N → O) :
    z ∈ Lam T ↔ emL O E N z ∈ LargestSubspaceOfSubmodule T := Iff.rfl

theorem emL_injective : Function.Injective (emL O E N) := fun _ _ h => funext fun j =>
  IsFractionRing.injective O E (congrFun h j)

theorem map_ne (ϖ : O) (hϖ : Irreducible ϖ) : algebraMap O E ϖ ≠ 0 := fun h =>
  hϖ.ne_zero (IsFractionRing.injective O E (by rw [h, map_zero]))

theorem sat (ϖ : O) (hϖ : Irreducible ϖ) (T : Submodule O (Fin N → E)) (u : Fin N → O)
    (hu : u ∈ Lam T) (h0 : ∀ j, residue O (u j) = 0) : ∃ v ∈ Lam T, u = ϖ • v := by
  have hm := hϖ.maximalIdeal_eq
  have h1 : ∀ j, ∃ v, u j = ϖ * v := fun j => by
    have := (residue_eq_zero_iff _).1 (h0 j)
    rw [hm, Ideal.mem_span_singleton] at this
    exact this
  choose v hv using h1
  have huv : u = ϖ • v := funext fun j => by simp [hv j]
  refine ⟨v, ?_, huv⟩
  have h2 : emL O E N v = (algebraMap O E ϖ)⁻¹ • emL O E N u := by
    rw [huv, map_smul, ← algebraMap_smul E ϖ, smul_smul, inv_mul_cancel₀ (map_ne ϖ hϖ), one_smul]
  rw [mem_Lam, h2]
  exact (LargestSubspaceOfSubmodule T).smul_mem _ hu

theorem finrank_W (T : Submodule O (Fin N → E)) {r : ℕ} (β : Module.Basis (Fin r) O (Lam T)) :
    Module.finrank E (LargestSubspaceOfSubmodule T) = r := by
  obtain ⟨v, hv⟩ : ∃ v : Fin r → Fin N → E, v = fun i => emL O E N (β i).1 := ⟨_, rfl⟩
  have hli : LinearIndependent E v := by
    rw [← LinearIndependent.iff_fractionRing O E]
    have := β.linearIndependent.map' ((emL O E N).comp (Lam T).subtype)
      (LinearMap.ker_eq_bot.2 (emL_injective.comp Subtype.val_injective))
    rw [hv]
    exact this
  have hsp : Submodule.span E (Set.range v) = LargestSubspaceOfSubmodule T := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
    · rintro _ ⟨i, rfl⟩
      rw [hv]
      exact (β i).2
    · obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
        (fun j => w j)
      choose x hx using hc
      have hc0 : algebraMap O E c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
      have hx' : emL O E N x = algebraMap O E c • w := funext fun j => by
        have := hx j
        simpa [emL, Algebra.smul_def] using this
      have hxl : x ∈ Lam T := by
        rw [mem_Lam, hx']
        exact (LargestSubspaceOfSubmodule T).smul_mem _ hw
      have h4 : x = ∑ i, β.repr ⟨x, hxl⟩ i • (β i).1 := by
        have h5 : (∑ i, β.repr ⟨x, hxl⟩ i • β i : Lam T).1 = x := by rw [β.sum_repr]
        exact h5.symm.trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)
      have h3 : emL O E N x ∈ Submodule.span E (Set.range v) := by
        rw [h4, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul, ← algebraMap_smul E]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
        rw [hv]
      rw [hx'] at h3
      exact (Submodule.smul_mem_iff _ hc0).1 h3
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]

theorem card_tors [Finite (ResidueField O)] (ϖ : O) (hϖ : Irreducible ϖ)
    (T : Submodule O (Fin N → E))
    (hsplit : ∀ y ∈ T, ∃ y' ∈ LargestSubspaceOfSubmodule T, ∃ z, y = y' + emL O E N z) {r : ℕ}
    (β : Module.Basis (Fin r) O (Lam T)) :
    Nat.card {y : Fin N → ResidueField O // ∃ z : Fin N → O, (∀ i, residue O (z i) = y i) ∧
      (fun i => algebraMap O E (z i) / algebraMap O E ϖ) ∈ T} =
      Nat.card (ResidueField O) ^ r := by
  have hres : residue O ϖ = 0 := (residue_eq_zero_iff ϖ).2 ((mem_maximalIdeal _).2 hϖ.not_isUnit)
  have hϖ0 : algebraMap O E ϖ ≠ 0 := map_ne ϖ hϖ
  obtain ⟨lf, hlf⟩ : ∃ lf : ResidueField O → O, ∀ c, residue O (lf c) = c :=
    ⟨Function.surjInv residue_surjective, Function.surjInv_eq _⟩
  obtain ⟨Fv, hFv⟩ : ∃ Fv : (Fin r → ResidueField O) → Fin N → ResidueField O,
      Fv = fun c j => ∑ i, c i * residue O ((β i).1 j) := ⟨_, rfl⟩
  have hFl : ∀ (a : Fin r → O) (j : Fin N), residue O ((∑ i, a i • β i : Lam T).1 j) =
      ∑ i, residue O (a i) * residue O ((β i).1 j) := fun a j => by
    simp [Finset.sum_apply, map_sum]
  have hmem : ∀ c, ∃ z : Fin N → O, (∀ i, residue O (z i) = Fv c i) ∧
      (fun i => algebraMap O E (z i) / algebraMap O E ϖ) ∈ T := fun c => by
    refine ⟨(∑ i, lf (c i) • β i : Lam T).1, fun j => ?_, ?_⟩
    · rw [hFl, hFv]; simp only [hlf]
    · have h1 : ∀ z : Fin N → O, (fun i => algebraMap O E (z i) / algebraMap O E ϖ) =
          (algebraMap O E ϖ)⁻¹ • emL O E N z := fun z => funext fun j => by
        simp [emL, div_eq_inv_mul]
      rw [h1]
      exact mem_of_mem_Wsub T ((LargestSubspaceOfSubmodule T).smul_mem _ (∑ i, lf (c i) • β i : Lam T).2)
  have hF : Function.Bijective (fun c => (⟨Fv c, hmem c⟩ : {y : Fin N → ResidueField O //
      ∃ z : Fin N → O, (∀ i, residue O (z i) = y i) ∧
      (fun i => algebraMap O E (z i) / algebraMap O E ϖ) ∈ T})) := by
    constructor
    · intro c c' h
      have hv : Fv c = Fv c' := congrArg Subtype.val h
      obtain ⟨d, hd⟩ : ∃ d : Fin r → O, d = fun i => lf (c i) - lf (c' i) := ⟨_, rfl⟩
      have h0 : ∀ j, residue O ((∑ i, d i • β i : Lam T).1 j) = 0 := fun j => by
        have := congrFun hv j
        rw [hFv] at this
        rw [hFl, hd]
        simp only [map_sub, hlf, sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 this
      obtain ⟨v, hvm, huv⟩ := sat ϖ hϖ T _ (∑ i, d i • β i : Lam T).2 h0
      have hu2 : (∑ i, d i • β i : Lam T) = ϖ • (⟨v, hvm⟩ : Lam T) := Subtype.ext huv
      funext i
      have h4 : d i = ϖ * β.repr ⟨v, hvm⟩ i := by
        have := congrFun (β.repr_sum_self d) i
        rw [hu2] at this
        rw [← this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h5 : residue O (d i) = 0 := by rw [h4, map_mul, hres, zero_mul]
      rw [hd] at h5
      simpa [hlf, sub_eq_zero] using h5
    · rintro ⟨y, z, hz, hT⟩
      obtain ⟨y', hy', z', he⟩ := hsplit _ hT
      have hu : z - ϖ • z' ∈ Lam T := by
        have h1 : emL O E N z = algebraMap O E ϖ • (fun i => algebraMap O E (z i) / algebraMap O E ϖ) :=
          funext fun i => by
            simp [emL]
            field_simp
        have h2 : emL O E N (z - ϖ • z') = algebraMap O E ϖ • y' := by
          rw [map_sub, map_smul, h1, he, ← algebraMap_smul E ϖ, smul_add, add_sub_cancel_right]
        rw [mem_Lam, h2]
        exact (LargestSubspaceOfSubmodule T).smul_mem _ hy'
      refine ⟨fun i => residue O (β.repr ⟨_, hu⟩ i), Subtype.ext (funext fun j => ?_)⟩
      have h2 : (z - ϖ • z') j = (∑ i, β.repr ⟨_, hu⟩ i • β i : Lam T).1 j := by
        rw [β.sum_repr]
      have h3 : residue O (z j) = residue O ((z - ϖ • z') j) := by simp [hres]
      show Fv _ j = y j
      rw [← hz j, h3, h2, hFl, hFv]
  rw [← Nat.card_congr (Equiv.ofBijective _ hF), Nat.card_fun, Nat.card_fin]

theorem _root_.UnitaryShimuraModels.divSub_holds : DivSub := by
  intro O E _ _ _ _ _ _ _ _ N ϖ T hϖ hO hdiv
  have hsp := split ϖ hϖ T hO hdiv
  obtain ⟨r, β⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin N)) (Lam T)
  refine ⟨LargestSubspaceOfSubmodule T, fun y => Iff.rfl, fun y => ⟨fun hy => hsp y hy, ?_⟩, ?_⟩
  · rintro ⟨y', hy', z, rfl⟩
    exact T.add_mem (mem_of_mem_Wsub T hy') (hO z)
  · rw [finrank_W T β]
    exact card_tors ϖ hϖ T hsp β

end LargestSubspaceTorsionCount
end UnitaryShimuraModels
end
end
