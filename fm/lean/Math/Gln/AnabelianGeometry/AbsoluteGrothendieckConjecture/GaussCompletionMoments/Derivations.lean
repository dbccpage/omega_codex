import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.CompletedField

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

theorem iterate_sum_of_map_add {M ι : Type*} [AddCommGroup M] (f : M → M)
    (hf : ∀ x y, f (x + y) = f x + f y) (n : ℕ) (s : Finset ι) (g : ι → M) :
    f^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[n] (g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.iterate_succ_apply']
    exact map_sum (AddMonoidHom.mk' f hf) _ s

theorem iterate_leibniz_of_map_add {R : Type*} [CommRing R] (f : R →+ R)
    (hf : ∀ x y, f (x * y) = x * f y + y * f x) (n : ℕ) (x y : R) :
    f^[n] (x * y) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (f^[k] x * f^[n - k] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ∀ (m : ℕ) (z : R), f ((m : R) * z) = (m : R) * f z := fun m z => by
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
    rw [Function.iterate_succ_apply', ih, map_sum, show n + 1 + 1 = n + 2 from rfl,
      Finset.sum_choose_succ_mul (fun i k => f^[i] x * f^[k] y) n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : n + 1 - k = n - k + 1 := by omega
    rw [hc, hf, e, Function.iterate_succ_apply', Function.iterate_succ_apply' f k]
    ring

theorem pderiv_pderiv_comm (i j : Fin (d + 1)) (p : MvPolynomial (Fin (d + 1)) K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  refine MvPolynomial.induction_on' p (fun s a => ?_) (fun p q hp hq => ?_)
  · simp only [pderiv_monomial]
    rw [tsub_right_comm]
    congr 1
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij),
        tsub_zero]
      ring
  · rw [map_add, map_add, hp, hq, map_add, map_add]

theorem iterate_pderiv_monomial (j : Fin (d + 1)) (n : ℕ) (s : Fin (d + 1) →₀ ℕ) (c : K) :
    (pderiv j)^[n] (monomial s c) =
      monomial (s - Finsupp.single j n) (c * ((s j).descFactorial n : K)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_monomial, tsub_tsub, ← Finsupp.single_add,
      Nat.descFactorial_succ, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_mul]
    congr 1
    ring

theorem mvGaussNorm_monomial_le (s : Fin (d + 1) →₀ ℕ) (c : K) :
    mvGaussNorm (monomial s c) ≤ ‖c‖ :=
  mvGaussNorm_le (norm_nonneg c) fun m => by
    rw [coeff_monomial]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg c

theorem mvGaussNorm_sum_le {ι : Type*} (t : Finset ι) (g : ι → MvPolynomial (Fin (d + 1)) K) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ t, mvGaussNorm (g i) ≤ C) : mvGaussNorm (∑ i ∈ t, g i) ≤ C := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (mvGaussNorm_eq_zero_iff (0 : MvPolynomial (Fin (d + 1)) K)).mpr rfl]
    exact hC
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (mvGaussNorm_add_le _ _).trans (max_le (h a (Finset.mem_insert_self a t)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem pderiv_iter (j : Fin (d + 1)) (n : ℕ) (p : MvPolynomial (Fin (d + 1)) K) :
    ∃ P : MvPolynomial (Fin (d + 1)) K, (pderiv j)^[n] p = (n.factorial : MvPolynomial _ K) * P ∧
      mvGaussNorm P ≤ mvGaussNorm p := by
  refine ⟨∑ m ∈ p.support, monomial (m - Finsupp.single j n) (coeff m p * ((m j).choose n : K)),
    ?_, ?_⟩
  · conv_lhs => rw [as_sum p]
    rw [iterate_sum_of_map_add (pderiv j) (fun x y => map_add _ x y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [iterate_pderiv_monomial, ← map_natCast (C : K →+* MvPolynomial (Fin (d + 1)) K),
      C_mul_monomial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    congr 1
    ring
  · refine mvGaussNorm_sum_le _ _ (mvGaussNorm_nonneg p) fun m _ => ?_
    refine (mvGaussNorm_monomial_le _ _).trans ?_
    rw [norm_mul]
    calc ‖coeff m p‖ * ‖((m j).choose n : K)‖ ≤ ‖coeff m p‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K _) (norm_nonneg _)
      _ ≤ mvGaussNorm p := by rw [mul_one]; exact norm_coeff_le_mvGaussNorm p m

theorem rationalGaussAbs_div_eq_mvGaussNorm_div :
    ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
      rationalGaussAbs K d (algebraMap _ (MvRationalFunctionField K d) p / algebraMap _ (MvRationalFunctionField K d) q) =
        mvGaussNorm p / mvGaussNorm q :=
  (Classical.choose_spec (rationalGaussAbs_exists K d)).2

theorem isNonarchimedean_rationalGaussAbs : IsNonarchimedean (rationalGaussAbs K d : MvRationalFunctionField K d → ℝ) :=
  (Classical.choose_spec (rationalGaussAbs_exists K d)).1

theorem mvGaussNorm_one : mvGaussNorm (1 : MvPolynomial (Fin (d + 1)) K) = 1 := by
  simp [mvGaussNorm, MvPolynomial.support_one]

theorem rationalGaussAbs_algebraMap (p : MvPolynomial (Fin (d + 1)) K) :
    rationalGaussAbs K d (algebraMap _ (MvRationalFunctionField K d) p) = mvGaussNorm p := by
  have h := rationalGaussAbs_div_eq_mvGaussNorm_div (K := K) (d := d) p 1 one_ne_zero
  rwa [map_one, div_one, mvGaussNorm_one, div_one] at h

theorem rationalPderiv_algebraMap (j : Fin (d + 1)) (p : MvPolynomial (Fin (d + 1)) K) :
    fractionPderivAddHom j (algebraMap _ (MvRationalFunctionField K d) p) = algebraMap _ _ (pderiv j p) := by
  change fractionPderivFun j _ = _
  rw [fractionPderivFun_eq j _ p 1 one_ne_zero (by rw [map_one, mul_one])]
  simp [pderivQuotientRule]

theorem δ_iter_map (j : Fin (d + 1)) (n : ℕ) (p : MvPolynomial (Fin (d + 1)) K) :
    (fractionPderivAddHom j)^[n] (algebraMap _ (MvRationalFunctionField K d) p) = algebraMap _ _ ((pderiv j)^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, rationalPderiv_algebraMap, Function.iterate_succ_apply']

theorem rationalPderiv_mul (j : Fin (d + 1)) (x y : MvRationalFunctionField K d) :
    fractionPderivAddHom j (x * y) = x * fractionPderivAddHom j y + y * fractionPderivAddHom j x := by
  obtain ⟨a, b, hb, hx⟩ := exists_mul_algebraMap_eq_of_fractionRing x
  obtain ⟨c, e, he, hy⟩ := exists_mul_algebraMap_eq_of_fractionRing y
  have hxy : (x * y) * algebraMap _ (MvRationalFunctionField K d) (b * e) = algebraMap _ _ (a * c) := by
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  have hx' := fractionPderivFun_eq j x a b hb hx
  have hy' := fractionPderivFun_eq j y c e he hy
  have hxy' := fractionPderivFun_eq j (x * y) _ _ (mul_ne_zero hb he) hxy
  have hB := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) hb
  have hE := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) he
  have ex : x = algebraMap _ _ a / algebraMap _ _ b := eq_div_of_mul_eq hB hx
  have ey : y = algebraMap _ _ c / algebraMap _ _ e := eq_div_of_mul_eq hE hy
  change fractionPderivFun j (x * y) = x * fractionPderivFun j y + y * fractionPderivFun j x
  rw [hxy', hx', hy']
  subst ex ey
  unfold pderivQuotientRule
  simp only [map_add, map_mul, map_sub, map_pow, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem rationalPderiv_comm (i j : Fin (d + 1)) (x : MvRationalFunctionField K d) :
    fractionPderivAddHom i (fractionPderivAddHom j x) = fractionPderivAddHom j (fractionPderivAddHom i x) := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing x
  have hE : ∀ y z : MvRationalFunctionField K d,
      fractionPderivAddHom i (fractionPderivAddHom j (y * z)) - fractionPderivAddHom j (fractionPderivAddHom i (y * z)) =
        y * (fractionPderivAddHom i (fractionPderivAddHom j z) - fractionPderivAddHom j (fractionPderivAddHom i z)) +
          z * (fractionPderivAddHom i (fractionPderivAddHom j y) - fractionPderivAddHom j (fractionPderivAddHom i y)) := by
    intro y z
    simp only [rationalPderiv_mul, map_add]
    ring
  have hP : ∀ p : MvPolynomial (Fin (d + 1)) K,
      fractionPderivAddHom i (fractionPderivAddHom j (algebraMap _ (MvRationalFunctionField K d) p)) -
        fractionPderivAddHom j (fractionPderivAddHom i (algebraMap _ (MvRationalFunctionField K d) p)) = 0 := by
    intro p
    rw [rationalPderiv_algebraMap, rationalPderiv_algebraMap, rationalPderiv_algebraMap, rationalPderiv_algebraMap, pderiv_pderiv_comm, sub_self]
  have h1 := hE x (algebraMap _ _ b)
  rw [h, hP, hP, mul_zero, zero_add] at h1
  have h2 := (mul_eq_zero.mp h1.symm).resolve_left (algebraMap_fractionRing_mvPolynomial_ne_zero hb)
  exact sub_eq_zero.mp h2

theorem rationalGaussAbs_sum_le {ι : Type*} (t : Finset ι) (g : ι → MvRationalFunctionField K d) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ t, rationalGaussAbs K d (g i) ≤ C) :
    rationalGaussAbs K d (∑ i ∈ t, g i) ≤ C := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact hC
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (isNonarchimedean_rationalGaussAbs _ _).trans (max_le (h a (Finset.mem_insert_self a t)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem δ_iter (j : Fin (d + 1)) (f : MvRationalFunctionField K d) (n : ℕ) :
    ∃ g : MvRationalFunctionField K d, (fractionPderivAddHom j)^[n] f = (n.factorial : MvRationalFunctionField K d) * g ∧
      rationalGaussAbs K d g ≤ rationalGaussAbs K d f := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing f
  have hB := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) hb
  have hvb : 0 < rationalGaussAbs K d (algebraMap _ (MvRationalFunctionField K d) b) :=
    (rationalGaussAbs K d).pos hB
  have hva : rationalGaussAbs K d (algebraMap _ (MvRationalFunctionField K d) a) =
      rationalGaussAbs K d f * rationalGaussAbs K d (algebraMap _ (MvRationalFunctionField K d) b) := by
    rw [← h, map_mul]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  choose! g hg1 hg2 using ih
  obtain ⟨P, hP1, hP2⟩ := pderiv_iter j n a
  choose Q hQ1 hQ2 using fun k => pderiv_iter j k b
  have hsum : ∑ k ∈ Finset.range n, ((n.choose k : ℕ) : MvRationalFunctionField K d) *
      ((fractionPderivAddHom j)^[k] f * (fractionPderivAddHom j)^[n - k] (algebraMap _ _ b)) =
      (n.factorial : MvRationalFunctionField K d) * ∑ k ∈ Finset.range n, g k * algebraMap _ _ (Q (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    rw [hg1 k hk', δ_iter_map, hQ1, map_mul, map_natCast]
    have e : ((n.choose k : ℕ) : MvRationalFunctionField K d) * (k.factorial : MvRationalFunctionField K d) *
        ((n - k).factorial : MvRationalFunctionField K d) = (n.factorial : MvRationalFunctionField K d) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hk'.le]
    linear_combination (g k * algebraMap _ _ (Q (n - k))) * e
  have hL := iterate_leibniz_of_map_add (fractionPderivAddHom j) (rationalPderiv_mul j) n f (algebraMap _ _ b)
  rw [Finset.sum_range_succ, hsum, Nat.choose_self, Nat.sub_self, Function.iterate_zero_apply, h,
    δ_iter_map, hP1, map_mul, map_natCast] at hL
  refine ⟨(algebraMap _ _ P - ∑ k ∈ Finset.range n, g k * algebraMap _ _ (Q (n - k))) /
    algebraMap _ _ b, ?_, ?_⟩
  · rw [mul_div_assoc', eq_div_iff hB]
    linear_combination -hL
  · rw [map_div₀, div_le_iff₀ hvb, ← hva]
    have hvf : 0 ≤ rationalGaussAbs K d f := (rationalGaussAbs K d).nonneg f
    rw [sub_eq_add_neg]
    refine (isNonarchimedean_rationalGaussAbs _ _).trans (max_le ?_ ?_)
    · rw [rationalGaussAbs_algebraMap, rationalGaussAbs_algebraMap]; exact hP2
    · rw [AbsoluteValue.map_neg]
      refine rationalGaussAbs_sum_le _ _ ((rationalGaussAbs K d).nonneg _) fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      rw [map_mul, hva, rationalGaussAbs_algebraMap, rationalGaussAbs_algebraMap]
      exact mul_le_mul (hg2 k hk') (hQ2 _) (mvGaussNorm_nonneg _) hvf

theorem gaussCompletionPderiv_continuous (j : Fin (d + 1)) : Continuous (gaussCompletionPderiv K d j) :=
  (Classical.choose_spec (gaussCompletionPderiv_exists K d j)).1

theorem gaussCompletionPderiv_ι_div (j : Fin (d + 1)) (p q : MvPolynomial (Fin (d + 1)) K) (hq : q ≠ 0) :
    gaussCompletionPderiv K d j (toGaussCompletion K d (algebraMap _ _ p / algebraMap _ _ q)) =
      toGaussCompletion K d (algebraMap _ _ (pderiv j p * q - p * pderiv j q) / algebraMap _ _ (q ^ 2)) :=
  (Classical.choose_spec (gaussCompletionPderiv_exists K d j)).2 p q hq

theorem D_ι_eq (j : Fin (d + 1)) (f : MvRationalFunctionField K d) :
    gaussCompletionPderiv K d j (toGaussCompletion K d f) = toGaussCompletion K d (fractionPderivAddHom j f) := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing f
  have hf : f = algebraMap _ _ a / algebraMap _ _ b := eq_div_of_mul_eq (algebraMap_fractionRing_mvPolynomial_ne_zero hb) h
  rw [show fractionPderivAddHom j f = pderivQuotientRule j a b from fractionPderivFun_eq j f a b hb h, hf, gaussCompletionPderiv_ι_div j a b hb]
  rfl

theorem gaussCompletionPderiv_ι (j : Fin (d + 1)) (f : MvRationalFunctionField K d) :
    ∃ g : MvRationalFunctionField K d, gaussCompletionPderiv K d j (toGaussCompletion K d f) = toGaussCompletion K d g :=
  ⟨fractionPderivAddHom j f, D_ι_eq j f⟩

theorem gaussCompletionPderiv_add (j : Fin (d + 1)) (x y : GaussCompletion K d) :
    gaussCompletionPderiv K d j (x + y) = gaussCompletionPderiv K d j x + gaussCompletionPderiv K d j y := by
  have hc := gaussCompletionPderiv_continuous (K := K) j
  refine isClosed_property2 (p := fun x y => gaussCompletionPderiv K d j (x + y) = gaussCompletionPderiv K d j x + gaussCompletionPderiv K d j y)
    denseRange_ι ?_ ?_ x y
  · exact isClosed_eq (hc.comp continuous_add)
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  · intro a b
    rw [← map_add, D_ι_eq, D_ι_eq, D_ι_eq, map_add, map_add]

theorem gaussCompletionPderiv_mul (j : Fin (d + 1)) (x y : GaussCompletion K d) :
    gaussCompletionPderiv K d j (x * y) = x * gaussCompletionPderiv K d j y + y * gaussCompletionPderiv K d j x := by
  have hc := gaussCompletionPderiv_continuous (K := K) j
  refine isClosed_property2
    (p := fun x y => gaussCompletionPderiv K d j (x * y) = x * gaussCompletionPderiv K d j y + y * gaussCompletionPderiv K d j x)
    denseRange_ι ?_ ?_ x y
  · exact isClosed_eq (hc.comp continuous_mul)
      ((continuous_fst.mul (hc.comp continuous_snd)).add
        (continuous_snd.mul (hc.comp continuous_fst)))
  · intro a b
    rw [← map_mul, D_ι_eq, rationalPderiv_mul, map_add, map_mul, map_mul, D_ι_eq, D_ι_eq]

def completedPartialDerivation (j : Fin (d + 1)) : Derivation ℤ (GaussCompletion K d) (GaussCompletion K d) where
  toFun := gaussCompletionPderiv K d j
  map_add' := gaussCompletionPderiv_add j
  map_smul' n x := by
    have h := (AddMonoidHom.mk' (gaussCompletionPderiv K d j) (gaussCompletionPderiv_add j)).map_zsmul n x
    simp only [AddMonoidHom.mk'_apply, zsmul_eq_mul] at h
    simp only [Algebra.smul_def, eq_intCast, zsmul_eq_mul]
    exact h
  map_one_eq_zero' := by
    have h := gaussCompletionPderiv_mul j (1 : GaussCompletion K d) 1
    simp only [one_mul, mul_one] at h
    linear_combination (-1 : GaussCompletion K d) * h
  leibniz' x y := by
    simpa [smul_eq_mul] using gaussCompletionPderiv_mul j x y

theorem completedPartialDerivation_apply (j : Fin (d + 1)) (x : GaussCompletion K d) :
    completedPartialDerivation j x = gaussCompletionPderiv K d j x := rfl

theorem gaussCompletionPderiv_κ (j : Fin (d + 1)) (c : K) : gaussCompletionPderiv K d j (gaussCompletionConst K d c) = 0 := by
  rw [gaussCompletionConst, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
    D_ι_eq, rationalPderiv_algebraMap, Derivation.map_algebraMap, map_zero, map_zero]

theorem gaussCompletionPderiv_th (j i : Fin (d + 1)) :
    gaussCompletionPderiv K d j (gaussCompletionVar K d i) = if i = j then 1 else 0 := by
  rw [gaussCompletionVar, D_ι_eq, rationalPderiv_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem gaussCompletionPderiv_comm (i j : Fin (d + 1)) (x : GaussCompletion K d) :
    gaussCompletionPderiv K d i (gaussCompletionPderiv K d j x) = gaussCompletionPderiv K d j (gaussCompletionPderiv K d i x) := by
  have hi := gaussCompletionPderiv_continuous (K := K) i
  have hj := gaussCompletionPderiv_continuous (K := K) j
  refine isClosed_property (p := fun x => gaussCompletionPderiv K d i (gaussCompletionPderiv K d j x) =
    gaussCompletionPderiv K d j (gaussCompletionPderiv K d i x)) denseRange_ι ?_ ?_ x
  · exact isClosed_eq (hi.comp hj) (hj.comp hi)
  · intro f
    rw [D_ι_eq, D_ι_eq, D_ι_eq, D_ι_eq, rationalPderiv_comm]

theorem norm_D_le (j : Fin (d + 1)) (x : GaussCompletion K d) : ‖gaussCompletionPderiv K d j x‖ ≤ ‖x‖ := by
  have hc := gaussCompletionPderiv_continuous (K := K) j
  refine isClosed_property (p := fun x => ‖gaussCompletionPderiv K d j x‖ ≤ ‖x‖) denseRange_ι ?_ ?_ x
  · exact isClosed_le (continuous_norm.comp hc) continuous_norm
  · intro f
    rw [D_ι_eq, norm_toGaussCompletion_eq_rationalGaussAbs, norm_toGaussCompletion_eq_rationalGaussAbs]
    exact fractionPderivAddHom_le j _ rationalGaussAbs_div_eq_mvGaussNorm_div f

theorem D_iter_ι (j : Fin (d + 1)) (n : ℕ) (f : MvRationalFunctionField K d) :
    (gaussCompletionPderiv K d j)^[n] (toGaussCompletion K d f) = toGaussCompletion K d ((fractionPderivAddHom j)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, D_ι_eq, Function.iterate_succ_apply']

theorem norm_iterate_D_le (j : Fin (d + 1)) (n : ℕ) (x : GaussCompletion K d) :
    ‖(gaussCompletionPderiv K d j)^[n] x‖ ≤ ‖(n.factorial : GaussCompletion K d)‖ * ‖x‖ := by
  have hc := (gaussCompletionPderiv_continuous (K := K) j).iterate n
  refine isClosed_property
    (p := fun x => ‖(gaussCompletionPderiv K d j)^[n] x‖ ≤ ‖(n.factorial : GaussCompletion K d)‖ * ‖x‖)
    denseRange_ι ?_ ?_ x
  · exact isClosed_le (continuous_norm.comp hc) (continuous_const.mul continuous_norm)
  · intro f
    obtain ⟨g, hg1, hg2⟩ := δ_iter j f n
    rw [D_iter_ι, hg1, map_mul, map_natCast, norm_mul, norm_toGaussCompletion_eq_rationalGaussAbs, norm_toGaussCompletion_eq_rationalGaussAbs]
    exact mul_le_mul_of_nonneg_left hg2 (norm_nonneg _)

end
