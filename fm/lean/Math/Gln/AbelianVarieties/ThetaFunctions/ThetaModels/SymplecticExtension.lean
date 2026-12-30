import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.QuasiPeriods
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.SectionsLemmas

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Fld} [NumberField M] {E : ℚ → Qb} {θ : RationalVectorPair n → Qb}
  {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalVectorPair n)} {R : Finset (RationalVectorPair n)} {F : V n → ℂ}
section
open Complex

theorem exists_compatible_complexStructure (h : InSiegelHalfSpace₂ Ω) : ∃ J : V n → V n, (∀ a, per Ω (J a) = Complex.I • per Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.exists_equiv
  choose J hJ using fun a => E.surjective (Complex.I • per Ω a)
  rw [hE] at hJ
  have d := cx_dotProduct_per h.1
  have im : ∀ a b : V n, (cx a.1 ⬝ᵥ per Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [im_cx_dotProduct, ← im_mulVec_cx]
    simp [per, cx]
  refine ⟨J, hJ, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [hJ, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (cx b.1 ⬝ᵥ per Ω a - cx a.1 ⬝ᵥ per Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [hJ, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (hJ a)).symm
    simpa [per, a1, a2, cx, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def periodMatrixFst (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => per Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def periodMatrixSnd (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => per Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_preserves_sym {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem per_apply_eq_periodMatrixSnd_mulVec (h : InSiegelHalfSpace₂ Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (periodMatrixSnd Ω T₀).det ≠ 0 ∧ InSiegelHalfSpace₂ ((periodMatrixSnd Ω T₀)⁻¹ * periodMatrixFst Ω T₀) ∧
      ∀ a, per Ω (T₀ a) = periodMatrixSnd Ω T₀ *ᵥ per ((periodMatrixSnd Ω T₀)⁻¹ * periodMatrixFst Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (bijective_of_preserves_sym k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, j1, j2, j3⟩ := exists_compatible_complexStructure h
  obtain ⟨E, hE⟩ := h.exists_equiv
  let φ := T.trans E.toLinearEquiv
  have φe : ∀ a, φ a = per Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [φe, φe, T.apply_symm_apply, j1]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have k2 : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (j2 _ _).1, k], by rw [k', k', (j2 _ _).2]⟩
  have k3 : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ j3 _ (by simpa using ha)
  have e : ∀ a : V n, φ a = periodMatrixFst Ω T.toLinearMap *ᵥ cx a.1 + periodMatrixSnd Ω T.toLinearMap *ᵥ cx a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [φe]
      ext i
      simp [periodMatrixFst, periodMatrixSnd, mulVec, dotProduct, cx, mul_comm]
  generalize periodMatrixFst Ω T.toLinearMap = A, periodMatrixSnd Ω T.toLinearMap = N at e ⊢
  have c0 : cx (0 : n → ℝ) = 0 := ThetaSections.complexify_zero
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = cx (fun i => (v i).re) + Complex.I • cx fun i => (v i).im := by
        ext i
        simp [cx, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have y0 : ((0, y) : V n) = 0 := by_contra fun m => (k3 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd y0
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ per (N⁻¹ * A) a = φ a := fun a => by
    rw [per, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [per, cx, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := k2 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (φe a).symm.trans (p a).symm⟩
  have := k3 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem re_add_ratVector (a b : RationalVectorPair n) : re (a + b) = re a + re b := by ext <;> simp [re]

omit [DecidableEq n] in
theorem sym_re_re (a b : RationalVectorPair n) : sym (re a) (re b) = sy a b := by simp [sym, sy, re, dotProduct]

theorem denseRange_re : DenseRange (re : RationalVectorPair n → V n) :=
  dense_isRat.mono fun _ => WAll.re_rat

theorem exists_symplectic_real_extension {T : RationalVectorPair n ≃ₗ[ℚ] RationalVectorPair n} (h : ∀ a b, sy (T a) (T b) = sy a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (re a) = re (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : RationalVectorPair n →ₗ[ℚ] V n := (AddMonoidHom.mk' re re_add_ratVector).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => re (T (b' i)))
  have e : ∀ a, T' (re a) = re (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : re (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [re, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (re (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => denseRange_re.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, sym_re_re, sym_re_re, h]

end ConjugateThetaModels
