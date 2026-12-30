import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.KernelOfDerivations

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem eval2_mul_of_isHomogeneous {R S σ : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (μ : MvPolynomial σ R) {n : ℕ} (hμ : μ.IsHomogeneous n) (s : S) (z : σ → S) :
    MvPolynomial.eval₂ f (fun k => s * z k) μ = s ^ n * MvPolynomial.eval₂ f z μ := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = n := by
    have := hμ (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem exists_eq_add_single_of_degree_eq_succ {σ : Type*} (m : σ →₀ ℕ) (n : ℕ) (hm : m.degree = n + 1) :
    ∃ i m', m = m' + Finsupp.single i 1 ∧ m'.degree = n := by
  classical
  have hne : m ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Finsupp.ext hc)
  refine ⟨i, m - Finsupp.single i 1, ?_, ?_⟩
  · ext l
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  · have h1 : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext l
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have := congrArg Finsupp.degree h1
    rw [map_add, Finsupp.degree_single] at this
    omega

theorem eval_mul_of_isHomogeneous₂ {R σ : Type*} [CommSemiring R] (μ : MvPolynomial σ R) {n : ℕ}
    (hμ : μ.IsHomogeneous n) (s : R) (z : σ → R) :
    MvPolynomial.eval (fun k => s * z k) μ = s ^ n * MvPolynomial.eval z μ :=
  eval2_mul_of_isHomogeneous (RingHom.id R) μ hμ s z

set_option maxHeartbeats 800000 in
theorem U_iter (hK : isDiscretelyValuedNorm K) (a : Fin (d + 1)) (h : isMomentData K d HH D' u M x a)
    (N : ℕ) (μ : MvPolynomial (Fin (d + 1)) K) (hμ : μ.totalDegree ≤ N) :
    ∃ t : GaussCompletion K d, ∑ y, M y * eval₂ (constantsToExtension K d HH) (u y) μ = algebraMap _ HH t ∧
      (gaussCompletionPderiv K d a)^[N - 2] (t - cuspMoment x a μ) = 0 := by
  classical
  obtain ⟨hD', -, hua, -, -, hperm, hM, hdu, hx, hAb⟩ := h
  choose τ hτ using fun ν => exists_weightedPointMoment_eq_algebraMap u M hperm ν
  have hinj : Function.Injective (algebraMap (GaussCompletion K d) HH) :=
    (algebraMap (GaussCompletion K d) HH).injective
  have τadd : ∀ p q, τ (p + q) = τ p + τ q := fun p q =>
    hinj (by rw [map_add, ← hτ, ← hτ, ← hτ, weightedPointMoment_add])
  have τC : ∀ c p, τ (MvPolynomial.C c * p) = gaussCompletionConst K d c * τ p := fun c p =>
    hinj (by rw [map_mul, ← hτ, ← hτ, weightedPointMoment_C]; rfl)
  have τa : ∀ p, τ (MvPolynomial.X a * p) = τ p := fun p =>
    hinj (by
      rw [← hτ, ← hτ]
      simp only [weightedPointMoment, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hua, one_mul])
  have τrel : ∀ p i, gaussCompletionPderiv K d i (τ p) = gaussCompletionPderiv K d a (τ (p * MvPolynomial.X i)) := fun p i =>
    hinj (by rw [← hD', ← hD', ← hτ, ← hτ]; exact weightedPointMoment_rel D' hD' u M a hua hM hdu p i)
  have τ2 : ∀ j k, τ (MvPolynomial.X j * MvPolynomial.X k) =
      cuspMoment x a (MvPolynomial.X j * MvPolynomial.X k) := fun j k =>
    hinj (by rw [← hτ, weightedPointMoment_deg2, hAb j k, cuspMoment_deg2 x hx a j k])
  have T0a : ∀ p, cuspMoment x a (MvPolynomial.X a * p) = cuspMoment x a p := by
    intro p
    simp only [cuspMoment]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_mul, MvPolynomial.eval_X, div_self (hx c a), one_mul]
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin (d + 1)) K → GaussCompletion K d,
      ∀ ν, U ν = τ ν - cuspMoment x a ν := ⟨_, fun _ => rfl⟩
  have Uadd : ∀ p q, U (p + q) = U p + U q := by
    intro p q; simp only [hU, τadd, T0_add]; ring
  have UC : ∀ c p, U (MvPolynomial.C c * p) = gaussCompletionConst K d c * U p := by
    intro c p; simp only [hU, τC, cuspMoment_C_mul]; ring
  have Ua : ∀ p, U (MvPolynomial.X a * p) = U p := by
    intro p; simp only [hU, τa, T0a]
  have U2 : ∀ j k, U (MvPolynomial.X j * MvPolynomial.X k) = 0 := by
    intro j k; simp only [hU, τ2, sub_self]
  let Dl : Fin (d + 1) → (GaussCompletion K d →ₗ[ℤ] GaussCompletion K d) := fun i =>
    (completedPartialDerivation (K := K) i).toLinearMap
  have hDl : ∀ i z, Dl i z = gaussCompletionPderiv K d i z := fun _ _ => rfl
  have Urel : ∀ p i, Dl i (U p) = Dl a (U (p * MvPolynomial.X i)) := by
    intro p i
    rw [hU, hU, map_sub, map_sub, hDl, hDl, hDl, hDl, τrel, cuspMoment_rel x hx a p i]
  have hcomm : ∀ i, Commute (Dl a) (Dl i) := fun i =>
    LinearMap.ext fun z => by
      simp only [Module.End.mul_apply, hDl]
      exact gaussCompletionPderiv_comm a i z
  have hDκ : ∀ (k : ℕ) (c : K) (z : GaussCompletion K d),
      (gaussCompletionPderiv K d a)^[k] (gaussCompletionConst K d c * z) = gaussCompletionConst K d c * (gaussCompletionPderiv K d a)^[k] z := by
    intro k c z
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, gaussCompletionPderiv_mul, gaussCompletionPderiv_κ,
        mul_zero, add_zero]
  have hpow : ∀ (k : ℕ) (z : GaussCompletion K d), (Dl a ^ k) z = (gaussCompletionPderiv K d a)^[k] z := by
    intro k z
    rw [Module.End.pow_apply]
    rfl
  have Cn : ∀ (n : ℕ) (m : Fin (d + 1) →₀ ℕ), m.degree = n → ∀ j k,
      (Dl a ^ n) (U (MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.monomial m (1 : K))) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm j k
      rw [(Finsupp.degree_eq_zero_iff m).mp hm, pow_zero, Module.End.one_apply]
      change U (MvPolynomial.X j * MvPolynomial.X k * 1) = 0
      rw [mul_one, U2]
    | succ n ih =>
      intro m hm j k
      obtain ⟨i, m', rfl, hm'⟩ := exists_eq_add_single_of_degree_eq_succ m n hm
      rw [MvPolynomial.monomial_add_single, pow_one, ← mul_assoc, pow_succ,
        Module.End.mul_apply, ← Urel, ← Module.End.mul_apply, ((hcomm i).pow_left n).eq,
        Module.End.mul_apply, ih m' hm' j k, map_zero]
  have Mono : ∀ (m : Fin (d + 1) →₀ ℕ) (N : ℕ), m.degree ≤ N →
      (Dl a ^ (N - 2)) (U (MvPolynomial.monomial m (1 : K))) = 0 := by
    intro m N hmN
    rcases Nat.lt_or_ge m.degree 2 with hlt | hge
    · have h0 : U (MvPolynomial.monomial m (1 : K)) = 0 := by
        rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h1 | h1
        · have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (by omega)
          rw [hm0]
          calc U (MvPolynomial.monomial 0 (1 : K))
              = U (MvPolynomial.X a * (MvPolynomial.X a * 1)) := by rw [Ua, Ua]; rfl
            _ = U (MvPolynomial.X a * MvPolynomial.X a) := by rw [mul_one]
            _ = 0 := U2 a a
        · obtain ⟨i, m', rfl, hm'⟩ := exists_eq_add_single_of_degree_eq_succ m 0 h1
          rw [(Finsupp.degree_eq_zero_iff m').mp hm', zero_add]
          change U (MvPolynomial.X i) = 0
          rw [show U (MvPolynomial.X i) = U (MvPolynomial.X a * MvPolynomial.X i) from (Ua _).symm,
            U2]
      rw [h0, map_zero]
    · obtain ⟨i, m1, hm1, h1⟩ := exists_eq_add_single_of_degree_eq_succ m (m.degree - 1) (by omega)
      obtain ⟨j, m2, hm2, h2⟩ := exists_eq_add_single_of_degree_eq_succ m1 (m.degree - 2) (by omega)
      have hdeg2 : m2.degree + 2 ≤ N := by omega
      have hmono : MvPolynomial.monomial m (1 : K) =
          MvPolynomial.X j * MvPolynomial.X i * MvPolynomial.monomial m2 1 := by
        rw [hm1, hm2, MvPolynomial.monomial_add_single, MvPolynomial.monomial_add_single, pow_one,
          pow_one]
        ring
      rw [hmono, show N - 2 = (N - 2 - m2.degree) + m2.degree by omega, pow_add,
        Module.End.mul_apply, Cn m2.degree m2 rfl j i, map_zero]
  have hsum : (Dl a ^ (N - 2)) (U μ) = 0 := by
    let UL : MvPolynomial (Fin (d + 1)) K →+ GaussCompletion K d :=
      AddMonoidHom.mk' U Uadd
    have hUL : ∀ p, UL p = U p := fun _ => rfl
    conv_lhs => rw [μ.as_sum]
    rw [← hUL, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [hUL, show MvPolynomial.monomial m (μ.coeff m) =
        MvPolynomial.C (μ.coeff m) * MvPolynomial.monomial m 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], UC, hpow, hDκ, ← hpow, Mono m N ?_, mul_zero]
    exact le_trans (MvPolynomial.le_totalDegree hm) hμ
  refine ⟨τ μ, hτ μ, ?_⟩
  rw [hpow, hU] at hsum
  exact hsum

set_option maxHeartbeats 800000 in
theorem exists_eq_polynomial_eval_one_variable (hK : isDiscretelyValuedNorm K) (a : Fin (d + 1)) (N : ℕ) (f : MvRationalFunctionField K d)
    (e : Fin N → GaussCompletion K d) (he : ∀ i, e i ∈ omitVarsClosure K d {a})
    (hf : toGaussCompletion K d f = ∑ i, e i * gaussCompletionVar K d a ^ (i : ℕ)) :
    ∃ P : Polynomial (MvRationalFunctionField K d), (∀ i, P.coeff i ∈ omitVarsSubfield K d {a}) ∧
      (∀ i, N ≤ i → P.coeff i = 0) ∧
      f = P.eval (algebraMap _ (MvRationalFunctionField K d) (X a : MvPolynomial (Fin (d + 1)) K)) := by
  classical
  set A := omitVarsSubfield K d {a} with hA
  set Xa : MvRationalFunctionField K d := algebraMap _ (MvRationalFunctionField K d) (X a : MvPolynomial (Fin (d + 1)) K) with hXa
  have hfs : f ∈ polyQuotientSubfield A Xa := by
    refine subfield_eq_top_of_constants_and_vars (polyQuotientSubfield A Xa) (fun c => le_fs _ _ ?_) (fun l => ?_) f
    · exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    · by_cases hl : l = a
      · subst hl
        exact th_mem_fs _ _
      · exact le_fs _ _ (Subfield.subset_closure (Or.inr ⟨l, by simpa using hl, rfl⟩))
  obtain ⟨P, Q, hP, hQ, hQ0, hfPQ⟩ := (mem_polyQuotientSubfield_iff A Xa f).mp hfs
  obtain ⟨PA, hPA⟩ : P ∈ Polynomial.lifts A.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).mpr fun n => ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨QA, hQA⟩ : Q ∈ Polynomial.lifts A.subtype :=
    (Polynomial.lifts_iff_coeff_lifts Q).mpr fun n => ⟨⟨_, hQ n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hPA hQA
  subst hPA hQA
  have hQA0 : QA ≠ 0 := by
    rintro rfl
    simp at hQ0
  set Qm := QA * Polynomial.C QA.leadingCoeff⁻¹ with hQm
  set Pm := PA * Polynomial.C QA.leadingCoeff⁻¹ with hPm
  have hQmon : Qm.Monic := Polynomial.monic_mul_leadingCoeff_inv hQA0
  have hlc : (QA.leadingCoeff⁻¹ : A) ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQA0)
  have hQm0 : (Qm.map A.subtype).eval Xa ≠ 0 := by
    rw [hQm, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C]
    exact mul_ne_zero hQ0 (by simpa using hlc)
  have hfm : f * (Qm.map A.subtype).eval Xa = (Pm.map A.subtype).eval Xa := by
    rw [hQm, hPm, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      ← mul_assoc, hfPQ]
  set φ : A →+* GaussCompletion K d := (toGaussCompletion K d).comp A.subtype with hφ
  have hφinj : Function.Injective φ := (toGaussCompletion K d).injective.comp Subtype.val_injective
  set Epol : Polynomial (GaussCompletion K d) :=
    ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ) with hEpol
  have hEeval : Epol.eval (gaussCompletionVar K d a) = toGaussCompletion K d f := by
    rw [hEpol, Polynomial.eval_finsetSum, hf]
    simp
  have hEcoeff : ∀ k, Epol.coeff k ∈ omitVarsClosureSubfield (K := K) (d := d) {a} := by
    intro k
    rw [hEpol, Polynomial.finsetSum_coeff]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact (mem_ESub {a} _).mpr (he i)
    · exact Subfield.zero_mem _
  have hEhigh : ∀ k, N ≤ k → Epol.coeff k = 0 := by
    intro k hk
    rw [hEpol, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have := i.2
    omega
  have hφmem : ∀ c : A, φ c ∈ omitVarsClosureSubfield (K := K) (d := d) {a} := by
    intro c
    rw [mem_ESub]
    exact subset_closure ⟨c.1, c.2, rfl⟩
  have hcmap : ∀ (R : Polynomial A) k, (R.map φ).coeff k ∈ omitVarsClosureSubfield (K := K) (d := d) {a} := by
    intro R k
    rw [Polynomial.coeff_map]
    exact hφmem _
  have hid : Pm.map φ = Qm.map φ * Epol := by
    set Z := Pm.map φ - Qm.map φ * Epol with hZ
    have hZc : ∀ k, Z.coeff k ∈ omitVarsClosure K d {a} := by
      intro k
      rw [← mem_ESub]
      have := coeff_add_mem_subfield (hcmap Pm) (coeff_neg_mem_subfield (coeff_mul_mem_subfield₃ (hcmap Qm) hEcoeff)) k
      rwa [← sub_eq_add_neg] at this
    have hZe : Z.eval (gaussCompletionVar K d a) = 0 := by
      have hth : gaussCompletionVar K d a = toGaussCompletion K d Xa := rfl
      have hev : ∀ R : Polynomial A,
          (R.map φ).eval (gaussCompletionVar K d a) = toGaussCompletion K d ((R.map A.subtype).eval Xa) := by
        intro R
        rw [hth, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
      rw [hZ, Polynomial.eval_sub, Polynomial.eval_mul, hEeval, hev, hev, ← hfm, map_mul,
        mul_comm, sub_self]
    have hZ0 : Z = 0 := by
      ext k
      have := gauss_E {a} a (Set.mem_singleton a) Z hZc k
      rw [hZe, norm_zero] at this
      simpa using norm_le_zero_iff.mp this
    exact sub_eq_zero.mp hZ0
  have hdvd : Qm ∣ Pm := by
    rw [← Polynomial.map_dvd_map φ hφinj hQmon, hid]
    exact dvd_mul_right _ _
  obtain ⟨Dq, hDq⟩ := hdvd
  have hDmap : Dq.map φ = Epol := by
    have h1 : Qm.map φ * Dq.map φ = Qm.map φ * Epol := by
      rw [← Polynomial.map_mul, ← hDq, hid]
    have hQne : Qm.map φ ≠ 0 := (hQmon.map φ).ne_zero
    exact mul_left_cancel₀ hQne h1
  refine ⟨Dq.map A.subtype, fun i => ?_, fun i hi => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (Dq.coeff i).2
  · rw [Polynomial.coeff_map]
    have h2 : φ (Dq.coeff i) = 0 := by
      rw [← Polynomial.coeff_map, hDmap, hEhigh i hi]
    have h3 : Dq.coeff i = 0 := hφinj (by rw [h2, map_zero])
    rw [h3, map_zero]
  · apply mul_right_cancel₀ hQm0
    rw [hfm, hDq, Polynomial.map_mul, Polynomial.eval_mul, mul_comm]

theorem T_rat_a (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (a : Fin (d + 1))
    (μ : MvPolynomial (Fin (d + 1)) K) :
    ∃ r : MvRationalFunctionField K d, ∑ y, M y * u y a ^ 2 * eval₂ (constantsToExtension K d HH) (fun k => u y k / u y a) μ =
      ratFuncToExtension K d HH r := by
  classical
  have h0 := isMomentData_of_isHyperplaneMomentData h
  have hu0 : ∀ y, u y 0 = 1 := h.2.2.1
  have hne : ∀ y j, u y j ≠ 0 := h.2.2.2.1
  set F : Subfield HH := (ratFuncToExtension K d HH).fieldRange with hF
  have hΦ : ∀ m, (∏ y, ∑ j, MvPolynomial.X j * MvPolynomial.C (u y j) :
      MvPolynomial (Fin (d + 1)) HH).coeff m ∈ F := by
    intro m
    obtain ⟨r, hr⟩ := exists_rationalFunction_eq_coeff_prod_linear_forms hK D' u M x h0 m
    rw [hr]
    exact RingHom.mem_fieldRange_self _ _
  have hint : ∀ k, ∃ P : Polynomial HH, P.Monic ∧ (∀ i, P.coeff i ∈ F) ∧
      ∀ y, P.eval (u y k) = 0 := by
    intro k
    refine ⟨∏ y, (Polynomial.X - Polynomial.C (u y k)),
      Polynomial.monic_prod_of_monic _ _ fun y _ => Polynomial.monic_X_sub_C _, fun i => ?_,
      fun y => ?_⟩
    · have hl := gaussCompletionMoments_lemma4 F u 0 hu0 hΦ k
      obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hl i
      rw [← hc]
      exact c.2
    · rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)
  obtain ⟨g, hgF, hg⟩ := exists_mvPolynomial_inverse_coordinate_on_finite F u hint a (fun y => hne y a)
  obtain ⟨gR, hgR⟩ := gaussCompletionMoments_lemma5 (ratFuncToExtension K d HH) g (fun m => by
    obtain ⟨r, hr⟩ := (RingHom.mem_fieldRange).mp (hgF m)
    exact ⟨r, hr⟩)
  set νR : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d) :=
    MvPolynomial.X a ^ 2 * MvPolynomial.bind₁ (fun k => MvPolynomial.X k * gR)
      (MvPolynomial.map (algebraMap K (MvRationalFunctionField K d)) μ) with hνR
  obtain ⟨r, hr⟩ := gaussCompletionMoments_lemma2 hK D' u M x h0 (MvPolynomial.map (toGaussCompletion K d) νR)
    (fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact ⟨_, rfl⟩)
  refine ⟨r, ?_⟩
  rw [← hr]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hgy : MvPolynomial.eval₂ (ratFuncToExtension K d HH) (u y) gR = (u y a)⁻¹ := by
    have := hg y
    rw [← hgR, MvPolynomial.eval_map] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [MvPolynomial.eval₂_map]
  change M y * u y a ^ 2 * _ = M y * MvPolynomial.eval₂ (ratFuncToExtension K d HH) (u y) νR
  rw [hνR, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, mul_assoc]
  congr 2
  have hb := MvPolynomial.eval₂Hom_bind₁ (ratFuncToExtension K d HH) (u y) (fun k => MvPolynomial.X k * gR)
    (MvPolynomial.map (algebraMap K (MvRationalFunctionField K d)) μ)
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom] at hb
  rw [hb, MvPolynomial.eval₂_map]
  congr 1
  funext k
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hgy, div_eq_mul_inv]

theorem trace_sum_eq_polynomial_eval_X (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (a : Fin (d + 1))
    (n : ℕ) (μ : MvPolynomial (Fin (d + 1)) K) (hμ : μ.IsHomogeneous n) (w : Fin (d + 1) → K) :
    ∃ P : Polynomial (MvRationalFunctionField K d),
      (∀ i, P.coeff i ∈ omitVarsSubfield K d {a}) ∧ (∀ i, n < i + 2 → P.coeff i = 0) ∧
      ∑ y, M y * eval₂ (extensionConstHom K d HH) (u y) μ * (∑ j, extensionConstHom K d HH (w j) * u y j) *
          u y a / u y a ^ n -
        algebraMap _ HH (∑ c, gaussCompletionConst K d (eval (x c) μ * (∑ j, w j * x c j) * x c a /
            x c a ^ n) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l) =
        algebraMap _ HH (toGaussCompletion K d
          (P.eval (algebraMap _ (MvRationalFunctionField K d) (X a : MvPolynomial (Fin (d + 1)) K)))) := by
  classical
  have h0 := isMomentData_of_isHyperplaneMomentData h
  have hne : ∀ y j, u y j ≠ 0 := h.2.2.2.1
  have hx : ∀ c j, x c j ≠ 0 := h.2.2.2.2.2.2.2.2.1
  have ha := momentData_normalise_coordinate D' u M x h0 a
  set lin : MvPolynomial (Fin (d + 1)) K := ∑ j, MvPolynomial.C (w j) * MvPolynomial.X j with hlin
  set ν := μ * lin with hν
  have hνdeg : ν.totalDegree ≤ n + 1 := by
    refine (MvPolynomial.totalDegree_mul μ lin).trans ?_
    have h1 : μ.totalDegree ≤ n := (hμ.totalDegree_le)
    have h2 : lin.totalDegree ≤ 1 := by
      rw [hlin]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    omega
  obtain ⟨t, ht, hD⟩ := U_iter hK a ha (n + 1) ν hνdeg
  obtain ⟨r, hr⟩ := T_rat_a hK h a ν
  have htr : t = toGaussCompletion K d r := by
    apply (algebraMap (GaussCompletion K d) HH).injective
    rw [← ht]
    exact hr
  obtain ⟨r0, hr0⟩ := cuspMoment_mem x a ν
  have hD' : (gaussCompletionPderiv K d a)^[n + 1 - 2] (toGaussCompletion K d (r - r0)) = 0 := by
    rw [map_sub, ← htr, ← hr0]
    exact hD
  obtain ⟨e, he, hsum⟩ := poly_of_iterate hK a (n + 1 - 2) _ hD'
  obtain ⟨P, hPc, hPdeg, hPe⟩ := exists_eq_polynomial_eval_one_variable hK a (n + 1 - 2) (r - r0) e he hsum
  refine ⟨P, hPc, fun i hi => hPdeg i (by omega), ?_⟩
  rw [← hPe, map_sub, ← htr, ← hr0, map_sub, ← ht]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hua := hne y a
    have hs : (fun k => u y k / u y a) = fun k => (u y a)⁻¹ * u y k := by
      funext k; rw [div_eq_inv_mul]
    show M y * MvPolynomial.eval₂ (constantsToExtension K d HH) (u y) μ *
        (∑ j, constantsToExtension K d HH (w j) * u y j) * u y a / u y a ^ n =
      M y * u y a ^ 2 * MvPolynomial.eval₂ (constantsToExtension K d HH) (fun k => u y k / u y a) ν
    rw [hν, MvPolynomial.eval₂_mul, hs, eval2_mul_of_isHomogeneous _ μ hμ, hlin]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X]
    have hfac : ∑ j, constantsToExtension K d HH (w j) * ((u y a)⁻¹ * u y j) =
        (u y a)⁻¹ * ∑ j, constantsToExtension K d HH (w j) * u y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, inv_pow]
    field_simp
  · congr 1
    simp only [cuspMoment]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    congr 1
    have hxa := hx c a
    have hs : (fun k => x c k / x c a) = fun k => (x c a)⁻¹ * x c k := by
      funext k; rw [div_eq_inv_mul]
    rw [hν, MvPolynomial.eval_mul, hs, eval_mul_of_isHomogeneous₂ μ hμ, hlin]
    simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hfac : ∑ j, w j * ((x c a)⁻¹ * x c j) = (x c a)⁻¹ * ∑ j, w j * x c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, inv_pow]
    field_simp

end
