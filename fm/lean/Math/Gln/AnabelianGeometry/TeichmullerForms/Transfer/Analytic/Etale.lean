import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology MvPolynomial TensorProduct MeasureTheory
open scoped ContDiff nonZeroDivisors

section etale
variable (P S : Type) [CommRing P] [CommRing S] [Algebra P S] [Algebra.Etale P S]

open scoped Classical in
theorem Etale.exists_diagonal : ∃ T : Finset (S × S), ∀ φ ψ : S →+* ℂ,
    φ.comp (algebraMap P S) = ψ.comp (algebraMap P S) → ∑ a ∈ T, φ a.1 * ψ a.2 = if φ = ψ then 1 else 0 := by
  obtain ⟨e, h0, h1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := P) (S := S)).1 inferInstance
  obtain ⟨T, rfl⟩ := exists_finset e
  refine ⟨T, fun φ ψ h => ?_⟩
  split_ifs with he
  · simpa [he] using congr(ψ $h1)
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 he
  let := (ψ.comp (algebraMap P S)).toAlgebra
  have := congrArg (Algebra.TensorProduct.productMap (R := P) ⟨φ, fun a => congr($h a)⟩ ⟨ψ, fun _ => rfl⟩) (h0 s)
  simpa [sub_eq_zero, hs.symm] using this

theorem Etale.isIntegrallyClosed [IsDomain P] [IsIntegrallyClosed P] [IsDomain S] [FaithfulSMul P S]
    [Algebra.IsAlgebraic P S] : IsIntegrallyClosed S := by
  have : IsFractionRing S (S ⊗[P] FractionRing P) := by
    refine IsLocalization.of_le_of_exists_dvd (Algebra.algebraMapSubmonoid S P⁰) _ ?_ fun s hs => ?_
    · rintro _ ⟨a, ha, rfl⟩
      simpa using ha
    · obtain ⟨a, ha, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := P) s).exists_nonzero_dvd hs
      exact ⟨_, ⟨a, by simpa, rfl⟩, h⟩
  refine (isIntegrallyClosed_iff (S ⊗[P] FractionRing P)).2 fun {x} hx => ?_
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := P) (S := S) (B := FractionRing P)).2 ⟨x, hx⟩
  obtain ⟨T, rfl⟩ := exists_finset y
  have hy := congrArg Subtype.val hy
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum] at hy
  subst hy
  refine (algebraMap S (S ⊗[P] FractionRing P)).range.sum_mem fun a _ => ?_
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 a.2.2
  refine ⟨b • a.1, ?_⟩
  change (b • a.1) ⊗ₜ[P] 1 = a.1 ⊗ₜ[P] a.2.1
  rw [← hb, smul_tmul, Algebra.algebraMap_eq_smul_one]

variable {S} in
theorem Etale.derivation_eq_zero (φ : S →+* ℂ) (δ : S → ℂ) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a) (h : ∀ a, δ (algebraMap P S a) = 0) (s : S) : δ s = 0 := by
  let := φ.toAlgebra
  let := (φ.comp (algebraMap P S)).toAlgebra
  have : IsScalarTower P S ℂ := .of_algebraMap_eq' rfl
  let D : Derivation P S ℂ := .mk' ⟨⟨δ, hadd⟩, fun a b => by
    simp only [Algebra.smul_def, hmul, h, mul_zero, add_zero]; rfl⟩ hmul
  change D s = 0
  rw [← D.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D P S s) 0, map_zero]

variable {P S}

theorem hasFDerivAt_eval₂ {J : Type} [Fintype J] (χ : P →+* ℂ) (Q : MvPolynomial J P) (y : J → ℂ) :
    HasFDerivAt (fun y => eval₂ χ y Q)
      (∑ i, eval₂ χ y (pderiv i Q) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) i) y := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (χ a) y
  | add Q Q' h h' =>
    simp only [eval₂_add, map_add]
    refine (h.fun_add h').congr_fderiv ?_
    ext; simp [add_mul, Finset.sum_add_distrib]
  | mul_X Q j h =>
    simp only [eval₂_mul, eval₂_X]
    refine (h.fun_mul (hasFDerivAt_apply j y)).congr_fderiv ?_
    ext; simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval₂ χ y), Finset.mul_sum, mul_assoc]

theorem Etale.exists_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (χ : E → P →+* ℂ) (hχ : ∀ a, ContDiff ℂ ∞ (χ · a)) (x : E) (φ : S →+* ℂ)
    (hφ : φ.comp (algebraMap P S) = χ x) : ∃ s : E → S →+* ℂ, s x = φ ∧
      (∀ᶠ y in 𝓝 x, (s y).comp (algebraMap P S) = χ y) ∧ ∀ f, ContDiffAt ℂ ∞ (s · f) x := by
  classical
  obtain ⟨J, K, _, _, A, hA⟩ := (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 ‹Algebra.Etale P S›).out
  have := Fintype.ofFinite J
  have := Fintype.ofFinite K
  have hb : A.map.Bijective := A.map_inj.bijective_of_nat_card_le (Nat.le_of_sub_eq_zero hA)
  have hs (Q : MvPolynomial J P) : ContDiff ℂ ∞ fun y : E × (J → ℂ) => eval₂ (χ y.1) y.2 Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using (hχ a).fst'
    | add Q Q' h h' => simpa using h.add h'
    | mul_X Q j h => simpa using h.mul (contDiff_apply ℂ ℂ j).snd'
  let y₀ (j : J) := φ (A.val j)
  have h0 (Q : MvPolynomial J P) : eval₂ (χ x) y₀ Q = φ (aeval A.val Q) := by rw [map_aeval, hφ]; rfl
  let G (y : E × (J → ℂ)) (k : K) := eval₂ (χ y.1) y.2 (A.relation k)
  have hG : ContDiffAt ℂ ∞ G (x, y₀) := (contDiff_pi.2 fun k => hs _).contDiffAt
  have hi : (fderiv ℂ G (x, y₀) ∘L .inr ℂ E (J → ℂ)).IsInvertible := by
    have hd := ((hG.differentiableAt (by simp)).hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x y₀)).unique
      (hasFDerivAt_pi.2 fun k => hasFDerivAt_eval₂ (χ x) (A.relation k) y₀)
    let B := (φ.comp (algebraMap A.Ring S)).mapMatrix A.jacobiMatrix
    have hB : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, RingHom.comp_apply, ← A.jacobian_eq_jacobiMatrix_det]
      exact A.jacobian_isUnit.map φ
    have : Function.Bijective (fderiv ℂ G (x, y₀) ∘L .inr ℂ E (J → ℂ)) := by
      convert Function.Bijective.comp ⟨Matrix.vecMul_injective_iff_isUnit.2 hB,
        Matrix.vecMul_surjective_iff_isUnit.2 hB⟩ (hb.comp_right (γ := ℂ)) using 1
      ext v k
      rw [hd]
      simp [Matrix.vecMul, dotProduct, B, A.jacobiMatrix_apply, h0, ← hb.sum_comp, mul_comm, A.algebraMap_apply]
    exact ⟨(LinearEquiv.ofBijective (ContinuousLinearMap.toLinearMap _) this).toContinuousLinearEquiv, rfl⟩
  have hn : ∞ ≠ 0 := by simp
  have : ∀ᶠ y in 𝓝 x, ∃ ψ : S →+* ℂ, ∀ Q, ψ (aeval A.val Q) = eval₂ (χ y) (hG.implicitFunction hn hi y) Q := by
    filter_upwards [hG.eventually_apply_implicitFunction hn hi] with y hy
    refine ⟨(aeval (R := P) A.val).toRingHom.liftOfSurjective A.aeval_val_surjective
      ⟨eval₂Hom (χ y) (hG.implicitFunction hn hi y), ?_⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
    refine (A.span_range_relation_eq_ker.trans A.ker_eq_ker_aeval_val).ge.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    simpa [G, h0] using congrFun hy k
  obtain ⟨s, h⟩ := this.choice
  refine ⟨s, RingHom.ext fun f => ?_, h.mono fun y hy => RingHom.ext fun a => by simpa using hy (C a), fun f => ?_⟩
    <;> obtain ⟨Q, rfl⟩ := A.aeval_val_surjective f
  · rw [h.self_of_nhds, hG.implicitFunction_apply_self, h0]
  · exact ((hs Q).comp_contDiffAt x (contDiffAt_id.prodMk (hG.contDiffAt_implicitFunction hn hi))).congr_of_eventuallyEq
      (h.mono fun y hy => hy Q)

end etale

theorem ae_eval_ne_zero {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) : ∀ᵐ x, MvPolynomial.eval x Q ≠ 0 := by
  induction d with
  | zero => exact .of_forall fun x h => hQ (MvPolynomial.funext fun y => by simp [Subsingleton.elim y x, h])
  | succ d ih =>
    have hm : MeasurableSet {y : ℂ × (Fin d → ℂ) | MvPolynomial.eval (Fin.cons y.1 y.2) Q ≠ 0} :=
      (isOpen_ne_fun ((MvPolynomial.continuous_eval Q).comp (by fun_prop)) continuous_const).measurableSet
    have : ∀ᵐ y : ℂ × (Fin d → ℂ), MvPolynomial.eval (Fin.cons y.1 y.2) Q ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 ?_)
      filter_upwards [ih (Q := (finSuccEquiv ℂ d Q).leadingCoeff) (by simpa)] with y hy
      simp only [eval_eq_eval_mv_eval']
      exact (Polynomial.finite_setOfPred_isRoot fun h => hy (by
        simpa using congr(Polynomial.coeff $h (finSuccEquiv ℂ d Q).natDegree))).countable.ae_notMem _
    simpa using (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℂ) 0).quasiMeasurePreserving.ae this

theorem denseRange_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) : DenseRange ι := by
  obtain ⟨j, hj⟩ : ∃ j, ι j = Complex.I := by
    obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
    rcases (sq_eq_sq_iff_eq_or_eq_neg (a := ι j) (b := Complex.I)).1 (by simpa using congr(ι $hj)) with h | h
    exacts [⟨j, h⟩, ⟨-j, by simp [h]⟩]
  refine (Complex.equivRealProdCLM.symm.surjective.denseRange.comp (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
    (map_continuous _)).mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨q.1 + q.2 * j, by simp [hj, Complex.equivRealProdCLM_symm_apply]⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
