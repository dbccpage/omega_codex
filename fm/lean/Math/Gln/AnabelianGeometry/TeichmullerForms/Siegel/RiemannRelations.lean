import Gln.AnabelianGeometry.TeichmullerForms.Siegel.HeckeTranslates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Series

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ} {τ : Matrix n n ℂ}
variable {ι K L : Type} [Fintype ι] [Fintype K] [Fintype L]

namespace Series

theorem hasSum_pi {X : Type} (f : ι → X → ℂ) (s : ι → ℂ) (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun v : ι → X => ∏ i, f i (v i)) (∏ i, s i) := by
  classical
  have ht : Tendsto (fun t : Finset X => Fintype.piFinset fun _ : ι => t) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => Fintype.piFinset_subset _ _ fun _ => h)
      fun v => ⟨Finset.univ.image v, by simp⟩
  have hs : Summable fun v : ι → X => ‖∏ i, f i (v i)‖ := by
    refine summable_of_sum_le (c := ∏ i, ∑' x, ‖f i x‖) (fun _ => norm_nonneg _) fun u => ?_
    obtain ⟨t, hu⟩ := (ht.eventually_ge_atTop u).exists
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => norm_nonneg _).trans ?_
    simp only [norm_prod]
    rw [← Finset.prod_univ_sum (fun _ => t) fun i x => ‖f i x‖]
    gcongr with i
    exact (h i).summable.norm.sum_le_tsum t fun _ _ => norm_nonneg _
  refine hs.of_norm.hasSum_iff.2 (tendsto_nhds_unique (Tendsto.comp hs.of_norm.hasSum ht) ?_)
  exact (tendsto_finsetProd _ fun i _ => h i).congr fun t => Finset.prod_univ_sum (fun _ => t) f

omit [Fact p.Prime] [DecidableEq n] in
theorem prod_weight (w : ι → ℕ) (v : n → ι → awayInt p) :
    ∏ i, weight ((w i : ℂ) • τ) (fun m => v m i) =
      e (∑ m, ∑ m', τ m m' / 2 * (∑ i, w i * (v m i : ℚ) * v m' i : ℚ)) := by
  simp only [weight, e, ← Complex.exp_sum, ← Finset.mul_sum]
  refine congrArg e ?_
  push_cast
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_div, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq n] in
theorem relation (hψ : IsUnramifiedChar ψ) (hτ : τ ∈ upperHalfSpace n) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {T : (ι → awayInt p) → ι → awayInt p} (hT : T.Bijective)
    (hTw : ∀ x y, ∑ i, w i * (T x i : ℚ) * T y i = ∑ i, w i * (x i : ℚ) * y i)
    (c : K → ℂ) (a b : K → ι → n → ℚ_[p]) (c' : L → ℂ) (a' b' : L → ι → n → ℚ_[p])
    (h : ∀ v : n → ι → awayInt p,
      ∑ k, c k * ∏ i, testFunction ψ (a k i) (b k i) (fun m => (v m i : ℚ)) =
        ∑ l, c' l * ∏ i, testFunction ψ (a' l i) (b' l i) fun m => (T (v m) i : ℚ)) :
    ∑ k, c k * ∏ i, withChar ψ (standardTheta ψ ((w i : ℂ) • τ)) (a k i) (b k i) =
      ∑ l, c' l * ∏ i, withChar ψ (standardTheta ψ ((w i : ℂ) • τ)) (a' l i) (b' l i) := by
  have key (a b : ι → n → ℚ_[p]) := (Equiv.piComm fun (_ : n) (_ : ι) => awayInt p).hasSum_iff.2
    (hasSum_pi _ _ fun i => hasSum_withChar hψ (smul_mem hτ (Nat.cast_pos.2 (hw i))) (a i) (b i))
  simp only [Function.comp_def, Equiv.piComm_apply, Function.swap, Complex.ofReal_natCast,
    Finset.prod_mul_distrib, prod_weight] at key
  refine (hasSum_sum fun k _ => (key _ _).mul_left (c k)).unique
    (((Equiv.piCongrRight fun _ : n => .ofBijective T hT).hasSum_iff.2
      (hasSum_sum fun l _ => (key _ _).mul_left (c' l))).congr_fun fun v => ?_)
  simp only [Function.comp_apply, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.ofBijective_apply, hTw,
    mul_left_comm _ (e _), ← Finset.mul_sum, h]

theorem sum_mul_sub_mul {R : Type} [CommRing R] (r x y : ι → R) (t : R) :
    ∑ i, y i * (x i - r i * t) = ∑ i, y i * x i - (∑ i, y i * r i) * t := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem relation_of_reflection (hψ : IsUnramifiedChar ψ) (hτ : τ ∈ upperHalfSpace n) (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (r : ι → ℤ) {Q N : ℕ} [NeZero Q] (hQ : Q = p ^ N)
    (hr : ∑ i, w i * r i * r i = 2 * Q) (c : n → K → ℂ) (a b : n → K → ι → ℚ_[p]) (c' : n → L → ℂ)
    (a' b' : n → L → ι → ℚ_[p]) (h : ∀ m x, ∑ k, c m k * testFunction ψ (a m k) (b m k) x =
      ∑ l, c' m l * testFunction ψ (a' m l) (b' m l) fun i => x i - r i * ((∑ j, w j * r j * x j) / Q)) :
    ∑ k : n → K, (∏ m, c m (k m)) * ∏ i, withChar ψ (standardTheta ψ ((w i : ℂ) • τ))
        (fun m => a m (k m) i) (fun m => b m (k m) i) =
      ∑ l : n → L, (∏ m, c' m (l m)) * ∏ i, withChar ψ (standardTheta ψ ((w i : ℂ) • τ))
        (fun m => a' m (l m) i) fun m => b' m (l m) i := by
  obtain ⟨T, hT⟩ : ∃ T : (ι → awayInt p) → ι → awayInt p,
      ∀ x i, (T x i : ℚ) = x i - r i * ((∑ j, w j * r j * (x j : ℚ)) / Q) :=
    ⟨fun x i => x i - r i * ((∑ j, w j * r j * x j) * ⟨_, inv_mem_awayInt hQ⟩), fun x i => by
      simp [div_eq_mul_inv]⟩
  have h0 : (Q : ℚ) ≠ 0 := NeZero.ne _
  have hneg (x) : ∑ j, w j * r j * (T x j : ℚ) = -∑ j, w j * r j * (x j : ℚ) := by
    simp only [hT, sum_mul_sub_mul, show ∑ i, (w i * r i * r i : ℚ) = 2 * Q from mod_cast hr]
    generalize ∑ j, w j * r j * (x j : ℚ) = s
    field_simp
    ring
  refine relation hψ hτ w hw (T := T) (Function.Involutive.bijective fun x => ?_) (fun x y => ?_)
    _ _ _ _ _ _ fun v => ?_
  · ext i
    rw [hT, hneg, hT]
    ring
  · have (z : ι → ℚ) (y) : ∑ i, w i * z i * T y i =
        ∑ i, w i * (y i : ℚ) * z i - (∑ i, w i * r i * z i) * ((∑ j, w j * r j * (y j : ℚ)) / Q) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hT]; ring
    rw [this, hneg, this]
    ring
  · have := Finset.prod_congr (s₁ := .univ) rfl fun m _ => h m fun i => (v m i : ℚ)
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib, testFunction_eq_prod hψ, hT,
      Finset.prod_comm (γ := ι) (α := n)] at this ⊢
    push_cast
    exact this

theorem testFunction_reflection (hψ : IsUnramifiedChar ψ) (r : ι → ℤ) {Q N : ℕ} [NeZero Q]
    (hQ : Q = p ^ N) (hr : ∑ i, r i * r i = 2 * Q) (a b x : ι → ℚ_[p]) :
    Q * testFunction ψ a b x = ∑ k : ZMod Q × ZMod Q, ψ (-(k.2.val * ((∑ j, r j * a j + k.1.val) / Q))) *
      testFunction ψ (fun i => a i - r i * ((∑ j, r j * a j + k.1.val) / Q))
        (fun i => b i - r i * ((∑ j, r j * b j + k.2.val) / Q))
        fun i => x i - r i * ((∑ j, r j * x j) / Q) := by
  have h0 : (Q : ℚ_[p]) ≠ 0 := NeZero.ne _
  replace hr : ∑ i, (r i * r i : ℚ_[p]) = 2 * Q := mod_cast hr
  have hint {x a : ι → ℚ_[p]} (h : ∀ i, ‖x i - a i‖ ≤ 1) : ‖∑ j, r j * x j - ∑ j, r j * a j‖ ≤ 1 := by
    simpa [mul_sub] using integral_sum fun i => integral_mul (Padic.norm_int_le_one (r i)) (h i)
  have hdot (s t : ℚ_[p]) : (fun i => x i - r i * s) ⬝ᵥ (fun i => b i - r i * t) =
      x ⬝ᵥ b - (∑ j, r j * b j) * s - (∑ j, r j * x j) * t + 2 * Q * s * t := by
    simp only [dotProduct, ← hr, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  trans if ‖∑ j, r j * x j - ∑ j, r j * a j‖ ≤ 1 then Q * testFunction ψ a b x else 0
  · exact (ite_eq_left_iff.2 fun h => by rw [testFunction, ite_eq_right (mt hint h), mul_zero]).symm
  rw [← sum_residues hQ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [testFunction, hdot, mul_ite_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, ← hψ.map_add]
  generalize hX : ∑ j, r j * x j = X, hA : ∑ j, r j * a j = A, ∑ j, r j * b j = B
  have hiff (h : ‖(X - A - j.val) / Q‖ ≤ 1) (i : ι) :
      ‖x i - a i‖ ≤ 1 ↔ ‖x i - r i * (X / Q) - (a i - r i * ((A + j.val) / Q))‖ ≤ 1 :=
    integral_congr (integral_of_eq (integral_mul (Padic.norm_int_le_one (r i)) h) (by ring))
  by_cases h : ∀ i, ‖x i - r i * (X / Q) - (a i - r i * ((A + j.val) / Q))‖ ≤ 1
  · have ht : ‖Q * ((X - A - j.val) / Q)‖ ≤ 1 := by
      refine integral_of_eq (integral_sub (integral_natCast j.val) (hint h)) ?_
      simp only [sum_mul_sub_mul, hr, hX, hA]
      field_simp
      ring
    simp +contextual only [hiff, h, implies_true, ite_true]
    rw [← ite_zero_mul, ← hψ.sum_eq ht, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (hψ.map_add _ _).symm.trans (congrArg ψ (by field_simp; ring))
  · simp +contextual only [hiff, h, ite_false, ite_self]

end Series

theorem IsThetaNull.riemann_relation [DecidableEq ι] (h : IsThetaNull ψ ϑ) (T : Matrix ι ι (awayInt p))
    (hT : Tᵀ * T = 1) (c : K → ℂ) (a b : K → ι → n → ℚ_[p]) (c' : L → ℂ) (a' b' : L → ι → n → ℚ_[p])
    (H : ∀ x : ι → n → ℚ_[p], ∑ k, c k * ∏ i, testFunction ψ (a k i) (b k i) (x i) =
      ∑ l, c' l * ∏ i, testFunction ψ (a' l i) (b' l i) fun m => ∑ j, (T i j : ℚ) * x j m) :
    ∑ k, c k * ∏ i, withChar ψ ϑ (a k i) (b k i) = ∑ l, c' l * ∏ i, withChar ψ ϑ (a' l i) (b' l i) := by
  refine standard_induction ϑ h (isClosed_eq ?_ ?_) fun τ hτ κ => ?_
  iterate 2 unfold withChar; fun_prop
  simp only [withChar_smul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _i, κ), ← Finset.mul_sum]
  have hdot (x y : ι → awayInt p) : T *ᵥ x ⬝ᵥ T *ᵥ y = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hT, one_mulVec]
  have := relation h.isUnramifiedChar hτ (fun _ => 1) (fun _ => one_pos) (T := T.mulVec)
    (Function.bijective_iff_has_inverse.2 ⟨Tᵀ.mulVec, fun x => by simp [hT],
      fun x => by simp [mul_eq_one_comm.1 hT]⟩)
    (fun x y => by simpa [dotProduct] using congrArg Subtype.val (hdot x y)) c a b c' a' b'
    fun v => by simpa [mulVec, dotProduct] using H fun i m => (v m i : ℚ)
  simp only [Nat.cast_one, one_smul] at this
  rw [this]

theorem IsThetaNull.riemann_reflection (h : IsThetaNull ψ ϑ) (r : ι → ℤ) {Q N : ℕ} [NeZero Q]
    (hQ : Q = p ^ N) (hr : ∑ i, r i * r i = 2 * Q) (a b : ι → n → ℚ_[p]) :
    Q ^ Fintype.card n * ∏ i, withChar ψ ϑ (a i) (b i) = ∑ k : n → ZMod Q × ZMod Q,
      (∏ m, ψ (-((k m).2.val * ((∑ j, r j * a j m + (k m).1.val) / Q)))) *
        ∏ i, withChar ψ ϑ (fun m => a i m - r i * ((∑ j, r j * a j m + (k m).1.val) / Q))
          fun m => b i m - r i * ((∑ j, r j * b j m + (k m).2.val) / Q) := by
  have hψ := h.isUnramifiedChar
  refine standard_induction ϑ h (isClosed_eq ?_ ?_) fun τ hτ κ => ?_
  iterate 2 unfold withChar; fun_prop
  simp only [withChar_smul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _i, κ), ← Finset.mul_sum]
  have := relation_of_reflection (K := Unit) (L := ZMod Q × ZMod Q) hψ hτ (fun _ => 1) (fun _ => one_pos)
    r hQ (by simpa using hr) (fun _ _ => Q) (fun m _ i => a i m) (fun m _ i => b i m)
    (fun m k => ψ (-(k.2.val * ((∑ j, r j * a j m + k.1.val) / Q))))
    (fun m k i => a i m - r i * ((∑ j, r j * a j m + k.1.val) / Q))
    (fun m k i => b i m - r i * ((∑ j, r j * b j m + k.2.val) / Q))
  simp only [Nat.cast_one, one_smul, one_mul, Fintype.sum_unique, Finset.prod_const, Finset.card_univ] at this
  rw [this fun m => testFunction_reflection hψ r hQ hr (a · m) (b · m)]

end MainClauses.AnabelianReciprocity.Forms.Siegel
