module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameJacobianAlgebraicValues
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Degree

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃

variable {g : ℕ}

private theorem aeval_monomial_smul_X {σ : Type*} (v : σ → ℂ) (m : σ →₀ ℕ) (c : ℚ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) (monomial m c) : Polynomial ℂ) =
      Polynomial.C (aeval v (monomial m c)) * Polynomial.X ^ m.degree := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, Finset.prod_pow_eq_pow_sum,
    Polynomial.algebraMap_apply, map_mul, map_prod, mul_assoc]

private theorem coeff_aeval_smul_X {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (k : ℕ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).coeff k =
      aeval v (homogeneousComponent k P) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial_smul_X, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m.degree = k
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem eval_aeval_smul_X {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (t : ℂ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).eval t =
      aeval (fun a => t * v a) P := by
  have h := comp_aeval_apply (f := fun a => Polynomial.C (v a) * Polynomial.X)
    ((Polynomial.aeval t).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun w => aeval w P) (funext fun a => ?_)
  simp only [AlgHom.restrictScalars_apply, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _

private theorem aeval_thetaNull_apply {M : ℕ} (P : MvPolynomial (Characteristic g M) ℚ) (x : baseOpen g) :
    (aeval (thetaNull M) P).1 x = aeval (fun a => x.1 none * thetaConstant M (baseMatrix x.1) a) P := by
  have h := comp_aeval_apply (f := thetaNull (g := g) M) ((smoothRing.value x).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply] at h
  change smoothRing.value x _ = _
  rw [h]
  exact congrArg (fun w => aeval w P) (funext fun a => thetaNull_apply M a x)

private theorem exists_monic_of_finite {M : ℕ} {s : Finset (BaseRing g)}
    (hs : (modularRing g M : Set (BaseRing g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))) (s : Set (BaseRing g)))
    (f : Frame g M) :
    ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (frameDegree g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0 := by
  classical
  set A := Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))
  have hint : IsIntegral A (frameForm M f) := by
    refine isIntegral_of_smul_mem_submodule (Submodule.span A (s : Set (BaseRing g))) ?_
      (Submodule.fg_span s.finite_toSet) _ fun n hn => ?_
    · intro h
      have h1 : (1 : BaseRing g) ∈ (modularRing g M : Set (BaseRing g)) := (modularRing g M).one_mem
      rw [hs, h] at h1
      exact one_ne_zero ((Submodule.mem_bot A).mp h1)
    · have hn' : n ∈ (modularRing g M : Set (BaseRing g)) := by rw [hs]; exact hn
      rw [← SetLike.mem_coe, ← hs, smul_eq_mul]
      exact (modularRing g M).mul_mem (frameForm_mem_modularRing M f) hn'
  obtain ⟨p, hpm, hp⟩ := hint
  have hrep : ∀ i, ∃ P : MvPolynomial (Characteristic g M) ℚ,
      aeval (thetaNull M) P = ((p.coeff i : A) : BaseRing g) := by
    intro i
    have h : ((p.coeff i : A) : BaseRing g) ∈ Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M)) :=
      (p.coeff i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hrep
  set n := p.natDegree with hn
  set d := frameDegree g with hd
  let P' : ℕ → MvPolynomial (Characteristic g M) ℚ := fun i => if i = n then 1 else P i
  have hP' : ∀ i, aeval (thetaNull M) (P' i) = ((p.coeff i : A) : BaseRing g) := by
    intro i
    by_cases hi : i = n
    · rw [hi]
      show aeval (thetaNull M) (if n = n then 1 else P n) = _
      simp only [↓reduceIte, map_one]
      rw [hn, hpm.coeff_natDegree, OneMemClass.coe_one]
    · simp only [P', hi, ↓reduceIte, hP]
  set q : Polynomial (MvPolynomial (Characteristic g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (homogeneousComponent (d * (n - i)) (P' i)) with hqdef
  have hq : ∀ j, q.coeff j =
      if j ∈ Finset.range (n + 1) then homogeneousComponent (d * (n - j)) (P' j) else 0 := by
    intro j
    rw [hqdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have hqn : q.coeff n = 1 := by
    rw [hq]
    simp [P']
  have hnat : q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hqn]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hq]
    simp only [Finset.mem_range, ite_eq_right_iff]
    intro h
    omega
  refine ⟨q, ?_, fun j => ?_, fun τ hτ => ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hqn]
  · rw [hq, hnat]
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · set v := thetaConstant M τ
    set J := frameJacobian M τ f
    let Φ : MvPolynomial (Characteristic g M) ℚ → Polynomial ℂ :=
      fun Q => aeval (fun a => Polynomial.C (v a) * Polynomial.X) Q
    have hR : ∑ i ∈ Finset.range (n + 1), Φ (P' i) * (Polynomial.C J * Polynomial.X ^ d) ^ i = 0 := by
      refine Polynomial.funext fun t => ?_
      obtain ⟨x, hxτ, hxt⟩ := exists_baseOpen hτ t
      have h0 := congrArg (smoothRing.value x) hp
      rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at h0
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, eval_aeval_smul_X, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      have h1 := aeval_thetaNull_apply (P' i) x
      rw [hxτ, hxt, hP'] at h1
      have h2 := frameForm_apply M f x
      rw [hxτ, hxt] at h2
      change _ = (((p.coeff i : A) : BaseRing g)).1 x * ((frameForm M f).1 x) ^ i
      rw [h1, h2, mul_comm (t ^ d)]
    have hc := congrArg (fun r : Polynomial ℂ => r.coeff (d * n)) hR
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum, ← hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, ← mul_tsub, coeff_aeval_smul_X]
    simp only [Nat.mul_le_mul_left d hin, ↓reduceIte]
    rfl

theorem frameAlgebraic_of_modularFinite {g M : ℕ} (hfin : ModularFinite g M) : FrameAlgebraic g M := by
  obtain ⟨s, hs⟩ := hfin
  exact Ring.frameAlgebraic_of_integral fun f => exists_monic_of_finite hs f

theorem frameJacobianIntegral (hf : ModularFacts) : Ring.FrameJacobianIntegral := by
  intro g _
  obtain ⟨M₁, hM₁⟩ := hf g
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdvd f => ?_⟩
  have hM4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : M₁ ≤ M := (by omega : M₁ ≤ 4 * (M₁ + 1)).trans (Nat.le_of_dvd hM hdvd)
  obtain ⟨s, hs⟩ := (hM₁ M hM hle hM4).1
  exact exists_monic_of_finite hs f

theorem frameAlgebraicOut (hf : ModularFacts) : FrameAlgebraicOut :=
  Ring.frame_algebraic_out_of_holds (frameJacobianIntegral hf)

end AbcNumberFields.ThetaHeights
