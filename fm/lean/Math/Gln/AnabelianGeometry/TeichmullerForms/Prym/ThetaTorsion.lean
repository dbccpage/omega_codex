import Gln.AnabelianGeometry.TeichmullerForms.Prym.ThetaFunctionExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Jacobian
open Complex Module AbcNumberFields.Torelli ComplexConjugate
open scoped InnerProductSpace Real

theorem eq_zero_of_powerSums_eq_zero {ι : Type*} {s : Finset ι} {z : ι → ℂ}
    (h : ∀ j, ∑ i ∈ s, z i ^ (j + 1) = 0) : ∀ i ∈ s, z i = 0 := by
  have (p : Polynomial ℂ) : ∑ i ∈ s, p.eval (z i) * z i = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
    | monomial j a => simp [mul_assoc, ← pow_succ, ← Finset.mul_sum, h]
  replace : ∑ i ∈ s, ‖z i‖ ^ 2 = 0 := ofReal_injective <| by
    push_cast
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (this (Lagrange.interpolate (s.image z) id conj))
    rw [← conj_mul']
    exact congrArg (· * _) (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (s.mem_image_of_mem z hi)).symm
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 this

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W} {s : W → ℂ}
  {a b : W} {n : ℕ}

variable (Λ) in
def secondOrderThetas : Submodule ℂ (W → ℂ) where
  carrier := {s | Sec Λ 2 1 s ∧ Hol 2 s}
  zero_mem' := by simp [Sec, Hol]
  add_mem' h h' := ⟨fun l hl => by simp [(h.1 l hl).2, (h'.1 l hl).2, mul_add],
    by simpa only [Hol, Pi.add_apply, mul_add] using Differentiable.fun_add h.2 h'.2⟩
  smul_mem' c _ h := ⟨fun l hl => by simp [(h.1 l hl).2, mul_left_comm c],
    by simpa only [Hol, Pi.smul_apply, smul_eq_mul, mul_left_comm c] using Differentiable.const_mul h.2 c⟩

def weyl (a : W) (s : W → ℂ) (y : W) : ℂ := exp (-(2 * π * I * sy a y)) * s (y + a)

@[simp] theorem weyl_zero (s : W → ℂ) : weyl 0 s = s := by
  ext
  simp [weyl, sy]

theorem weyl_weyl (hΛ : Principal Λ) (ha : a ∈ Λ) (hb : b ∈ Λ) (s : W → ℂ) :
    weyl a (weyl b s) = weyl (a + b) s := by
  obtain ⟨m, hm⟩ := (hΛ.2 b).1 hb a ha
  ext y
  rw [weyl, weyl, weyl, ← mul_assoc, ← exp_add, add_assoc]
  refine congrArg (· * _) (exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩)
  simp only [sy, inner_add_left, inner_add_right, add_im] at hm ⊢
  push_cast [hm]
  ring

def dilate (n : ℕ) (s : W → ℂ) (y : W) : ℂ := s ((n : ℂ)⁻¹ • y) ^ n ^ 2

theorem weyl_nsmul_dilate (hn : n ≠ 0) (hs : Sec Λ 2 1 s) (ha : a ∈ Λ) :
    weyl (n • a) (dilate n s) = dilate n s := by
  have h₀ : (n : ℂ) ≠ 0 := mod_cast hn
  ext y
  rw [weyl, dilate, dilate, ← Nat.cast_smul_eq_nsmul ℂ, smul_add, inv_smul_smul₀ h₀, (hs a ha).2,
    Pi.one_apply, one_mul, mul_pow, ← mul_assoc, ← exp_nat_mul, ← exp_add]
  refine (congrArg (a₂ := (0 : ℂ)) (exp · * _) ?_).trans (by simp)
  simp [sy]
  field_simp
  ring

theorem hol_weyl_dilate (hn : n ≠ 0) (a y : W) : hol 2 (weyl a (dilate n s)) y =
    exp (-(π * ⟪a, a⟫_ℂ + 2 * π * innerSL ℂ a y)) * hol 2 s ((n : ℂ)⁻¹ • (y + a)) ^ n ^ 2 := by
  have h₀ : (n : ℂ) ≠ 0 := mod_cast hn
  simp only [hol_apply, weyl, dilate, mul_pow, ← exp_nat_mul, ← mul_assoc, ← exp_add]
  congr 2
  simp only [mul_assoc _ I, I_mul_symplecticForm, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    innerSL_apply_apply, map_inv₀, map_natCast]
  push_cast
  field_simp
  ring

theorem sec_powerSum (hΛ : Principal Λ) {S : Finset (W → ℂ)} (hS : ∀ a ∈ Λ, ∀ w ∈ S, weyl a w ∈ S) (j : ℕ) :
    Sec Λ (2 * j) 1 fun y => ∑ w ∈ S, w y ^ j := fun a ha => ⟨by simp, fun y => by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (weyl a) (weyl (-a)) (hS a ha) (hS _ (neg_mem ha))
    (by simp [weyl_weyl hΛ (neg_mem ha) ha]) (by simp [weyl_weyl hΛ ha (neg_mem ha)]) fun w _ => ?_
  rw [Pi.one_apply, one_mul, weyl, mul_pow, ← exp_nat_mul, ← mul_assoc, ← exp_add]
  refine Eq.trans (by simp) (congrArg (a₁ := (0 : ℂ)) (exp · * _) ?_)
  push_cast
  ring⟩

omit [InnerProductSpace ℂ W] in
theorem hol_powerSum (S : Finset (W → ℂ)) (j : ℕ) :
    hol (2 * j) (fun y => ∑ w ∈ S, w y ^ j) = fun y => ∑ w ∈ S, hol 2 w y ^ j := by
  simp only [funext_iff, hol, mul_pow, ← exp_nat_mul, ← Finset.mul_sum]
  refine fun y => congrArg (exp · * _) ?_
  push_cast
  ring

variable [FiniteDimensional ℂ W] {c : Curve Λ}

theorem finite_weyl_dilate (hΛ : Principal Λ) (hn : n ≠ 0) (hs : Sec Λ 2 1 s) :
    ((weyl · (dilate n s)) '' Λ).Finite := by
  obtain ⟨fin, ⟨R, hR⟩, -⟩ := Theta.latticeLaws_proof W Λ hΛ
  refine ((fin (n * R + 1)).image (weyl · (dilate n s))).subset (Set.image_subset_iff.2 fun a ha => ?_)
  obtain ⟨l, hl, le⟩ := hR ((n : ℂ)⁻¹ • a)
  have mem : a - n • l ∈ Λ := sub_mem ha (nsmul_mem hl n)
  refine ⟨_, ⟨mem, mem_ball_zero_iff.2 ?_⟩, ?_⟩
  · rw [← smul_inv_smul₀ (a := (n : ℂ)) (mod_cast hn) a, ← Nat.cast_smul_eq_nsmul ℂ, ← smul_sub, norm_smul,
      Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left le n.cast_nonneg).trans_lt (lt_add_one _)
  · simpa [weyl_nsmul_dilate hn hs hl] using weyl_weyl hΛ mem (nsmul_mem hl n) (dilate n s)

theorem card_zeros [DiscreteTopology Λ] (hc : c.Minimal) (hs : Level Λ n s) {Z : Multiset c.C}
    (hZ : c.Zeros n s a Z) : Z.card = n * finrank ℂ W := by
  have := hZ.card hs
  rw [(c.minimal_iff.1 hc).deg, finrank_top] at this
  exact mod_cast this

theorem vanishes_along_curve (hΛ : Principal Λ) (hc : c.Minimal) (hn : 2 * finrank ℂ W < n ^ 2)
    (hs : s ∈ secondOrderThetas Λ) {e : W} {P : c.C} (h : ∀ a ∈ Λ, s ((n : ℂ)⁻¹ • (c.x P - e + a)) = 0)
    (Q : c.C) : ∀ a ∈ Λ, s ((n : ℂ)⁻¹ • (c.x Q - e + a)) = 0 := by
  classical
  obtain rfl | s₀ := eq_or_ne s 0
  · simp
  have := hΛ.1
  have n₀ : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨S, hS⟩ := (finite_weyl_dilate hΛ n₀ hs.1).exists_finset
  suffices ∀ w ∈ S, w (c.x Q - e) = 0 from fun a ha => by
    simpa [weyl, dilate, n₀] using this _ ((hS _).2 ⟨a, ha, rfl⟩)
  refine eq_zero_of_powerSums_eq_zero fun j => by_contra fun ne => ?_
  have level : Level Λ (2 * (j + 1)) fun y => ∑ w ∈ S, w y ^ (j + 1) := by
    refine ⟨⟨1, sec_powerSum hΛ (fun a ha w hw => ?_) _⟩, ?_, fun h => ne (congrFun h _)⟩
    · obtain ⟨b, hb, rfl⟩ := (hS w).1 hw
      exact (hS _).2 ⟨_, add_mem ha hb, (weyl_weyl hΛ ha hb _).symm⟩
    · rw [hol_iff, hol_powerSum]
      refine .fun_sum fun w hw => ?_
      obtain ⟨b, -, rfl⟩ := (hS w).1 hw
      have := hol_iff.1 hs.2
      simp only [hol_weyl_dilate n₀]
      fun_prop
  obtain ⟨Z, hZ⟩ := (c.exists_zeros level e).2 ⟨Q, ne⟩
  have : ((n ^ 2 * (j + 1) : ℕ) : ℕ∞) ≤ Z.count P := by
    rw [← hZ P, hol_powerSum, ← Finset.sum_fn]
    refine S.sum_induction _ (fun f : ℂ → ℂ => _ ≤ analyticOrderAt f (c.pt P))
      (fun _ _ h h' => (le_min h h').trans le_analyticOrderAt_add)
      (le_top.trans (analyticOrderAt_eq_top.2 (by simp)).ge) fun w hw => ?_
    obtain ⟨a, ha, rfl⟩ := (hS w).1 hw
    have lf := (c.an P).fun_sub (analyticAt_const (v := e))
    have an : AnalyticAt ℂ (fun z => hol 2 s ((n : ℂ)⁻¹ • (c.lf P z - e + a))) (c.pt P) :=
      (Level.analytic ⟨⟨1, hs.1⟩, hs.2, s₀⟩ _).fun_comp (lf.fun_add analyticAt_const).fun_const_smul
    have unit : AnalyticAt ℂ (fun z => exp (-(π * ⟪a, a⟫_ℂ + 2 * π * innerSL ℂ a (c.lf P z - e)))) (c.pt P) :=
      (analyticAt_const.add (analyticAt_const.mul (((innerSL ℂ a).analyticAt _).comp lf))).neg.cexp'
    have zero := Order.one_le_iff_ne_zero.2 (an.analyticOrderAt_ne_zero.2 (mul_eq_zero_of_right _ (h a ha)))
    simp only [hol_weyl_dilate n₀, mul_pow, ← pow_mul]
    refine le_of_le_of_eq (le_add_left ?_) (analyticOrderAt_mul (unit.pow (j + 1)) (an.pow _)).symm
    rw [analyticOrderAt_pow an, nsmul_eq_mul]
    exact le_mul_of_one_le_right' zero
  have := ((Nat.cast_le.1 this).trans (Z.count_le_card P)).trans_eq (card_zeros hc level hZ)
  nlinarith

theorem eq_zero_of_vanishes_on_torsion (hΛ : Principal Λ) (hc : c.Minimal) (hn : 2 * finrank ℂ W < n ^ 2)
    (hs : s ∈ secondOrderThetas Λ) (h : ∀ d, n • d - b ∈ Λ → s d = 0) : s = 0 := by
  have := hΛ.1
  have n₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hn)
  obtain ⟨P⟩ : Nonempty c.C := inferInstance
  have key (T : Multiset c.C) : ∀ a ∈ Λ, s ((n : ℂ)⁻¹ • (b + c.sum T - T.card • c.x P + a)) = 0 := by
    induction T using Multiset.induction_on with
    | empty => exact fun a ha => h _ (by simpa [← Nat.cast_smul_eq_nsmul ℂ, n₀, Curve.sum])
    | cons Q T ih =>
      convert vanishes_along_curve hΛ hc hn hs (e := c.x P - (b + c.sum T - T.card • c.x P)) (P := P)
        (by rwa [sub_sub_cancel]) Q using 6
      simp only [Curve.sum, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      module
  obtain ⟨θ, hθ⟩ := hasTheta W Λ hΛ
  ext y
  obtain ⟨T, card, hT⟩ := (Curve.onto hθ.level hc).2 ((n : ℂ) • y - b) trivial P
  refine (congrArg s ((eq_inv_smul_iff₀ n₀).2 ?_)).trans (key T _ (neg_mem hT))
  rw [card]
  abel

end MainClauses.AnabelianReciprocity.Forms.Prym.Jacobian
