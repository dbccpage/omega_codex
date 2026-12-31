import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem rationalVector_add_numerator (N : ℕ) (m m' : Fin n → ℤ) : rq N (m + m') = rq N m + rq N m' := by
  funext i
  simp [rq, add_div]

theorem ThetaSystem₂.periodic (T : ThetaSystem₂ X g ι) {N : ℕ} (hN : N ≠ 0) (i) (m l : Fin n → ℤ) :
    T.Y i (rq N (m + (8 * N ^ 2) • l)) = T.Y i (rq N m) := by
  funext b
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : rq N (m + (8 * N ^ 2) • l) = rq N m + zc (8 • (N • l)) := by
    funext a
    simp only [rq, zc, Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  rw [h1, T.per]
  have h2 : IntMatrixBilinearForm T.E (rq N m) (zc (N • l)) = ((∑ a, ∑ c, m a * T.E a c * l c : ℤ) : ℂ) := by
    simp only [IntMatrixBilinearForm, rq, zc, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    field_simp
  rw [h2]
  have h3 : exp (8 * Real.pi * I * ((∑ a, ∑ c, m a * T.E a c * l c : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨4 * ∑ a, ∑ c, m a * T.E a c * l c, by push_cast; ring⟩
  rw [h3, one_mul]

theorem ThetaSystem₂.bDefect_diff (T : ThetaSystem₂ X g ι) (i) (x : Fin n → ℂ) (b : Fin g → ℂ) :
    DifferentiableAt ℂ (T.Y i x) b := by
  have h : AnalyticAt ℂ (fun b : Fin g → ℂ => T.Y i x b) b :=
    (T.an i (x, b) (Set.mem_univ _)).comp (analyticAt_const.prod analyticAt_id)
  exact h.differentiableAt

theorem ThetaSystem₂.bDefect_line (T : ThetaSystem₂ X g ι) (i) (x : Fin n → ℂ) (v : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => T.Y i x (t • v)) (fderiv ℂ (T.Y i x) 0 v) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt (T.Y i x) (fderiv ℂ (T.Y i x) ((0 : ℂ) • v)) ((0 : ℂ) • v) :=
    (T.bDefect_diff i x _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [zero_smul] at h3
  exact h3

theorem ThetaSystem₂.bDefect_four (T : ThetaSystem₂ X g ι) (k : Fin g) (p q r s : ι) (x x' : Fin n → ℂ) (c : ℂ) :
    HasDerivAt (fun t : ℂ => c * (T.Y p x (t • Pi.single k 1) * T.Y q x (t • Pi.single k 1) *
        (T.Y r x' (t • Pi.single k 1) * T.Y s x' (t • Pi.single k 1))))
      (c * ((pd k (T.Y p x) 0 * T.Y q x 0 + T.Y p x 0 * pd k (T.Y q x) 0) *
        (T.Y r x' 0 * T.Y s x' 0) + T.Y p x 0 * T.Y q x 0 *
          (pd k (T.Y r x') 0 * T.Y s x' 0 + T.Y r x' 0 * pd k (T.Y s x') 0))) 0 := by
  have h := (((T.bDefect_line p x (Pi.single k 1)).mul (T.bDefect_line q x (Pi.single k 1))).mul
    ((T.bDefect_line r x' (Pi.single k 1)).mul
      (T.bDefect_line s x' (Pi.single k 1)))).const_mul c
  refine h.congr_deriv ?_
  simp only [zero_smul, pd, Pi.mul_apply]

theorem ThetaSystem₂.partialDeriv_additionFormula (T : ThetaSystem₂ X g ι) (k i j x x') :
    2 * pd k (T.Y i (x + x')) 0 * T.Y j (x - x') 0 = ∑ p, ∑ q, ∑ r, ∑ s, (T.B i j p q r s : ℂ) *
      ((pd k (T.Y p x) 0 * T.Y q x 0 + T.Y p x 0 * pd k (T.Y q x) 0) * (T.Y r x' 0 * T.Y s x' 0)
        + T.Y p x 0 * T.Y q x 0 *
          (pd k (T.Y r x') 0 * T.Y s x' 0 + T.Y r x' 0 * pd k (T.Y s x') 0)) := by
  have hL : HasDerivAt (fun t : ℂ => T.Y i (x + x') (t • Pi.single k 1 + t • Pi.single k 1) *
      T.Y j (x - x') (t • Pi.single k 1 - t • Pi.single k 1))
      (2 * pd k (T.Y i (x + x')) 0 * T.Y j (x - x') 0) 0 := by
    have h := (T.bDefect_line i (x + x') (Pi.single k 1 + Pi.single k 1)).mul_const
      (T.Y j (x - x') 0)
    convert h using 1
    · funext t
      rw [sub_self, smul_add]
    · simp only [pd, map_add]
      ring
  have hR : HasDerivAt (fun t : ℂ => ∑ p, ∑ q, ∑ r, ∑ s, (T.B i j p q r s : ℂ) *
      (T.Y p x (t • Pi.single k 1) * T.Y q x (t • Pi.single k 1) *
        (T.Y r x' (t • Pi.single k 1) * T.Y s x' (t • Pi.single k 1))))
      (∑ p, ∑ q, ∑ r, ∑ s, (T.B i j p q r s : ℂ) *
      ((pd k (T.Y p x) 0 * T.Y q x 0 + T.Y p x 0 * pd k (T.Y q x) 0) * (T.Y r x' 0 * T.Y s x' 0)
        + T.Y p x 0 * T.Y q x 0 *
          (pd k (T.Y r x') 0 * T.Y s x' 0 + T.Y r x' 0 * pd k (T.Y s x') 0))) 0 := by
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
      HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
    exact T.bDefect_four k p q r s x x' _
  have hEq : (fun t : ℂ => T.Y i (x + x') (t • Pi.single k 1 + t • Pi.single k 1) *
      T.Y j (x - x') (t • Pi.single k 1 - t • Pi.single k 1)) = fun t : ℂ =>
      ∑ p, ∑ q, ∑ r, ∑ s, (T.B i j p q r s : ℂ) *
      (T.Y p x (t • Pi.single k 1) * T.Y q x (t • Pi.single k 1) *
        (T.Y r x' (t • Pi.single k 1) * T.Y s x' (t • Pi.single k 1))) := by
    funext t
    exact T.fe i j x x' _ _
  rw [hEq] at hL
  exact hL.unique hR

theorem ThetaSystem₂.bDefect_null_deriv (T : ThetaSystem₂ X g ι) (k : Fin g) (i) (x : Fin n → ℂ) :
    4 * T.Y i x 0 ^ 3 * pd k (T.Y i x) 0 =
      ∑ p, (T.Nu i p : ℂ) * (2 * pd k (T.Y p (x + x)) 0) := by
  have hL := (T.bDefect_line i x (Pi.single k 1)).fun_pow 4
  have hR : HasDerivAt (fun t : ℂ => ∑ p, (T.Nu i p : ℂ) *
      T.Y p (x + x) (t • Pi.single k 1 + t • Pi.single k 1))
      (∑ p, (T.Nu i p : ℂ) * (2 * pd k (T.Y p (x + x)) 0)) 0 := by
    refine HasDerivAt.fun_sum fun p _ => ?_
    have h := (T.bDefect_line p (x + x) (Pi.single k 1 + Pi.single k 1)).const_mul
      (T.Nu i p : ℂ)
    convert h using 1
    · funext t
      rw [smul_add]
    · simp only [pd, map_add]
      ring
  have hEq : (fun t : ℂ => T.Y i x (t • Pi.single k 1) ^ 4) = fun t : ℂ =>
      ∑ p, (T.Nu i p : ℂ) * T.Y p (x + x) (t • Pi.single k 1 + t • Pi.single k 1) := by
    funext t
    exact T.null i x _
  rw [hEq] at hL
  rw [← hL.unique hR]
  simp only [zero_smul, pd]
  norm_num

theorem ThetaSystem₂.bDefect_a (T : ThetaSystem₂ X g ι) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ}
    {U : Matrix (Fin n) (Fin n) ℤ} (h : ∀ m i, γ (T.Y i (rq N m) 0) = T.Y i (rq N (U *ᵥ m)) 0)
    (k : Fin g) (m : Fin n → ℤ) : ∃ a : ℂ, ∀ i,
      γ (pd k (T.Y i (rq N m)) 0) - pd k (T.Y i (rq N (U *ᵥ m))) 0
        = a * T.Y i (rq N (U *ᵥ m)) 0 := by
  have hK : ∀ w : K, γ (w : ℂ) = w := fun w => γ.commutes w
  obtain ⟨j, hj⟩ := T.nz (rq N (U *ᵥ m))
  refine ⟨(γ (pd k (T.Y j (rq N m)) 0) - pd k (T.Y j (rq N (U *ᵥ m))) 0) /
    T.Y j (rq N (U *ᵥ m)) 0, fun i => ?_⟩
  have h2 := T.wr k i j (rq N (U *ᵥ m)) 0
  have h3 := congrArg γ (T.wr k i j (rq N m) 0)
  simp only [map_sub, map_mul, map_sum, hK, h] at h3
  have h4 := h3.trans h2.symm
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h4

theorem ThetaSystem₂.bDefect_double (T : ThetaSystem₂ X g ι) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ}
    {U : Matrix (Fin n) (Fin n) ℤ} (h : ∀ m i, γ (T.Y i (rq N m) 0) = T.Y i (rq N (U *ᵥ m)) 0)
    (k : Fin g) (m : Fin n → ℤ) (a a2 : ℂ)
    (ha : ∀ i, γ (pd k (T.Y i (rq N m)) 0) - pd k (T.Y i (rq N (U *ᵥ m))) 0
        = a * T.Y i (rq N (U *ᵥ m)) 0)
    (ha2 : ∀ i, γ (pd k (T.Y i (rq N (m + m))) 0) - pd k (T.Y i (rq N (U *ᵥ (m + m)))) 0
        = a2 * T.Y i (rq N (U *ᵥ (m + m))) 0) : a2 = 2 * a := by
  have hK : ∀ w : K, γ (w : ℂ) = w := fun w => γ.commutes w
  obtain ⟨i, hi⟩ := T.nz (rq N (U *ᵥ m))
  have e1 := T.bDefect_null_deriv k i (rq N m)
  have e2 := T.bDefect_null_deriv k i (rq N (U *ᵥ m))
  have e3 := T.null i (rq N (U *ᵥ m)) 0
  rw [← rationalVector_add_numerator] at e1
  rw [← rationalVector_add_numerator, ← Matrix.mulVec_add] at e2 e3
  rw [add_zero] at e3
  have e4 := congrArg γ e1
  simp only [map_mul, map_sum, map_pow, hK, h, map_ofNat] at e4
  have hs : (∑ p, (T.Nu i p : ℂ) * (2 * γ (pd k (T.Y p (rq N (m + m))) 0))) -
      ∑ p, (T.Nu i p : ℂ) * (2 * pd k (T.Y p (rq N (U *ᵥ (m + m)))) 0)
      = 2 * a2 * ∑ p, (T.Nu i p : ℂ) * T.Y p (rq N (U *ᵥ (m + m))) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by linear_combination (2 * (T.Nu i p : ℂ)) * ha2 p
  have key : (2 * a - a2) * (2 * T.Y i (rq N (U *ᵥ m)) 0 ^ 4) = 0 := by
    linear_combination e4 - e2 + hs - 2 * a2 * e3 - 4 * T.Y i (rq N (U *ᵥ m)) 0 ^ 3 * ha i
  have hy : 2 * T.Y i (rq N (U *ᵥ m)) 0 ^ 4 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hi)
  have := (mul_eq_zero.mp key).resolve_right hy
  linear_combination -this

theorem ThetaSystem₂.law_deriv (T : ThetaSystem₂ X g ι) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ} (hN : N ≠ 0)
    {U : Matrix (Fin n) (Fin n) ℤ} (h : ∀ m i, γ (T.Y i (rq N m) 0) = T.Y i (rq N (U *ᵥ m)) 0)
    (m i k) : γ (pd k (T.Y i (rq N m)) 0) = pd k (T.Y i (rq N (U *ᵥ m))) 0 := by
  haveI : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 hN)⟩
  have hper : ∀ m m' : Fin n → ℤ, (∀ c, (m c : ZMod (8 * N ^ 2)) = m' c) → ∀ j,
      T.Y j (rq N m') = T.Y j (rq N m) ∧
        T.Y j (rq N (U *ᵥ m')) = T.Y j (rq N (U *ᵥ m)) := by
    intro m m' hmm j
    have hl : ∀ c, ∃ l : ℤ, m' c = m c + ((8 * N ^ 2 : ℕ) : ℤ) * l := fun c => by
      obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hmm c)
      exact ⟨l, by linarith⟩
    choose l hl using hl
    have hm' : m' = m + (8 * N ^ 2) • l := by
      funext c
      rw [hl c, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    subst hm'
    refine ⟨T.periodic hN j m l, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    exact T.periodic hN j _ _
  obtain ⟨a0, ha0⟩ := T.bDefect_a γ h k m
  have hj : ∀ j : ℕ, ∀ i, γ (pd k (T.Y i (rq N ((2 ^ j) • m))) 0) -
      pd k (T.Y i (rq N (U *ᵥ (2 ^ j) • m))) 0
        = 2 ^ j * a0 * T.Y i (rq N (U *ᵥ (2 ^ j) • m)) 0 := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_smul, one_mul]
      exact ha0
    | succ j ih =>
      obtain ⟨a2, ha2⟩ := T.bDefect_a γ h k ((2 ^ j) • m + (2 ^ j) • m)
      have hd := T.bDefect_double γ h k ((2 ^ j) • m) _ _ ih ha2
      have e : (2 ^ (j + 1)) • m = (2 ^ j) • m + (2 ^ j) • m := by
        rw [pow_succ, mul_two, add_smul]
      intro i
      rw [e, ha2 i, hd, pow_succ]
      ring
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => fun c => ((((2 ^ j) • m) c : ℤ) : ZMod (8 * N ^ 2)))
  have hres : ∀ c, ((((2 ^ x) • m) c : ℤ) : ZMod (8 * N ^ 2)) = (((2 ^ y) • m) c : ℤ) :=
    fun c => congrFun hf c
  obtain ⟨i0, hi0⟩ := T.nz (rq N (U *ᵥ (2 ^ x) • m))
  have ex := hj x i0
  have ey := hj y i0
  rw [(hper _ _ hres i0).1, (hper _ _ hres i0).2] at ey
  have h22 : (2 : ℂ) ^ x * a0 = 2 ^ y * a0 := mul_right_cancel₀ hi0 (ex.symm.trans ey)
  have h2ne : (2 : ℂ) ^ x ≠ 2 ^ y := by
    intro heq
    apply hxy
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast heq)
  have ha : a0 = 0 := by
    have : ((2 : ℂ) ^ x - 2 ^ y) * a0 = 0 := by linear_combination h22
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2ne)
  have := ha0 i
  rw [ha, zero_mul, sub_eq_zero] at this
  exact this

theorem ThetaSystem₂.fixed_of_ker (T : ThetaSystem₂ X g ι) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ} (hN : N ≠ 0)
    (h : X.r (8 * N ^ 2) γ = 1) (m i) : γ (T.Y i (rq N m) 0) = T.Y i (rq N m) 0 := by
  have hM : 8 * N ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hN)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨U, hU, hlaw⟩ := T.law γ (8 * N ^ 2) hM
  rw [h] at hU
  have hdiv : ∀ a c, ((8 * N ^ 2 : ℕ) : ℤ) ∣ U a c - (1 : Matrix (Fin n) (Fin n) ℤ) a c := by
    intro a c
    have e := congrFun (congrFun hU a) c
    rw [Matrix.map_apply] at e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, e]
    by_cases hac : a = c <;> simp [hac, Matrix.one_apply]
  choose V hV using hdiv
  have hU1 : U = 1 + ((8 * N ^ 2 : ℕ) : ℤ) • Matrix.of V := by
    ext a c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linarith [hV a c]
  have hUm : U *ᵥ m = m + (8 * N ^ 2) • (Matrix.of V *ᵥ m) := by
    rw [hU1, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Nat.cast_smul_eq_nsmul ℤ]
  have hrq : ∀ v : Fin n → ℤ, rq (8 * N ^ 2) ((8 * N) • v) = rq N v := by
    intro v
    funext c
    simp only [rq, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  have e1 := hlaw ((8 * N) • m) i
  rw [Matrix.mulVec_smul, hrq, hrq, hUm, T.periodic hN] at e1
  exact e1

theorem ThetaSystem₂.ker_of_fixed (T : ThetaSystem₂ X g ι) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ a i, γ (T.Y i (rq N (Pi.single a 1)) 0) = T.Y i (rq N (Pi.single a 1)) 0) :
    X.r N γ = 1 := by
  classical
  obtain ⟨U, hU, hlaw⟩ := T.law γ N hN
  rw [← hU]
  ext b a
  rw [Matrix.map_apply]
  have e := T.inj N hN (U *ᵥ Pi.single a 1) (Pi.single a 1) 1
    (fun i => by rw [one_mul]; exact (hlaw _ i).symm.trans (h a i)) b
  have hcol : (U *ᵥ Pi.single a 1) b = U b a := by simp
  rw [hcol] at e
  rw [e]
  by_cases hba : b = a
  · subst hba
    simp [Matrix.one_apply]
  · simp [hba, Matrix.one_apply, Pi.single_apply]

end MumfordTateTateForms
