import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.TraceMaps
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
open Filter

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
  {Ω : Type} [Field Ω] [Algebra Qbar Ω]

open Polynomial Function

theorem euler_of_tower {R E M : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field E] [Field M]
    [CharZero E] [Algebra R E] [IsFractionRing R E] [Algebra E M] [Algebra R M] [IsScalarTower R E M]
    [FiniteDimensional E M] (L : Type) [Field L] [Algebra E L] [Algebra R L] [Algebra L M]
    [IsScalarTower R E L] [IsScalarTower E L M] [IsScalarTower R L M] {y : L}
    (hL : Algebra.adjoin E {y} = ⊤) (hy : IsIntegral R (algebraMap L M y)) (δ : M) :
    (∀ r ∈ Algebra.adjoin R {algebraMap L M y}, ∃ a, algebraMap R E a = Algebra.trace E M (r * δ)) ↔
      aeval (algebraMap L M y) (minpoly R (algebraMap L M y)).derivative *
        algebraMap L M (Algebra.trace L M δ) ∈ Algebra.adjoin R {algebraMap L M y} := by
  have := FiniteDimensional.left E L M
  have := FiniteDimensional.right E L M
  have inj := (algebraMap L M).injective
  replace hy : IsIntegral R y := (isIntegral_algHom_iff (IsScalarTower.toAlgHom R L M) inj).1 hy
  have h := SetLike.ext_iff.1 (traceForm_dualSubmodule_adjoin R E hL hy) (Algebra.trace L M δ)
  have h₀ := (Algebra.IsSeparable.isSeparable E y).aeval_derivative_ne_zero (minpoly.aeval E y)
  rw [Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero h₀), inv_inv,
    minpoly.isIntegrallyClosed_eq_field_fractions' E hy, derivative_map, aeval_map_algebraMap,
    LinearMap.BilinForm.mem_dualSubmodule] at h
  have hm : Algebra.adjoin R {algebraMap L M y} =
      (Algebra.adjoin R {y}).map (IsScalarTower.toAlgHom R L M) := by simp
  have ht (r : L) : Algebra.trace E M (algebraMap L M r * δ) =
      Algebra.trace E L (Algebra.trace L M δ * r) := by
    rw [← Algebra.trace_trace (S := L), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [minpoly.algebraMap_eq inj, aeval_algebraMap_apply, ← map_mul, hm]
  simp only [Subalgebra.mem_map, IsScalarTower.coe_toAlgHom', inj.eq_iff, exists_eq_right,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ht]
  simpa using h

variable (C : Coordinates W d)

theorem isIntegrallyClosed_polynomials (hv : IsAbove v ℓ) : IsIntegrallyClosed (polynomials v C.x) := by
  have := HasAllRoots.isIntegrallyClosed (B := hv.ring)
  have h (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) hv.ring) := by
    induction n with
    | zero => exact .of_equiv (MvPolynomial.isEmptyRingEquiv hv.ring (Fin 0)).symm
    | succ n ih => exact .of_equiv (MvPolynomial.finSuccEquiv hv.ring n).symm.toRingEquiv
  let f := (MvPolynomial.aeval (R := Qbar) C.x).toRingHom.comp (MvPolynomial.map hv.ring.subtype)
  have hf : polynomials v C.x = f.range := by
    refine le_antisymm (polynomials_le_of (fun c hc => ⟨.C ⟨c, hc⟩, by simp [f]⟩)
      fun i => ⟨.X i, by simp [f]⟩) ?_
    rintro _ ⟨Q, rfl⟩
    exact (mem_polynomials_iff hv).2 ⟨Q.map hv.ring.subtype,
      fun α => by rw [MvPolynomial.coeff_map]; exact (Q.coeff α).2, rfl⟩
  rw [hf]
  exact .of_equiv (RingEquiv.ofBijective f.rangeRestrict ⟨fun a b h =>
    MvPolynomial.map_injective hv.ring.subtype Subtype.val_injective
      (algebraicIndependent C (congrArg Subtype.val h)), f.rangeRestrict_surjective⟩)

theorem exists_fraction (v : AbsoluteValue Qbar ℝ) {x : Fin d → W} {e : W}
    (he : e ∈ IntermediateField.adjoin Qbar (Set.range x)) :
    ∃ a ∈ polynomials v x, ∃ b ∈ polynomials v x, a / b = e := by
  refine Subfield.mem_closure_iff.1 ((Subfield.closure_le (s := Set.range (algebraMap Qbar W) ∪
    Set.range x)).2 ?_ he)
  rintro _ (⟨c, rfl⟩ | h)
  · rcases le_total (v c) 1 with h | h
    · exact Subfield.subset_closure (.inl ⟨c, h, rfl⟩)
    · rw [SetLike.mem_coe, ← inv_mem_iff]
      exact Subfield.subset_closure (.inl ⟨c⁻¹, by simpa using inv_le_one_of_one_le₀ h, by simp⟩)
  · exact Subfield.subset_closure (.inr h)

theorem euler [Algebra.EssFiniteType Qbar W] (hv : IsAbove v ℓ) {y : W} (hy : y ∈ integers v C.x)
    {L : IntermediateField Qbar W} (hL : L = .adjoin Qbar (Set.range C.x ∪ {y})) (δ : W) :
    (∀ r ∈ Algebra.adjoin (polynomials v C.x) {y}, trace C.x (r * δ) ∈ polynomials v C.x) ↔
      aeval y (minpoly (polynomials v C.x) y).derivative * Algebra.trace L W δ ∈
        Algebra.adjoin (polynomials v C.x) {y} := by
  rw [← IntermediateField.adjoin_adjoin_left] at hL
  subst hL
  have := finiteDimensional C
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  have := isIntegrallyClosed_polynomials C hv
  let E := IntermediateField.adjoin Qbar (Set.range C.x)
  let _ : Algebra (polynomials v C.x) E :=
    ((polynomials v C.x).subtype.codRestrict E fun a => rational_of_polynomial a.2).toAlgebra
  have : IsScalarTower (polynomials v C.x) E W := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (polynomials v C.x) E := .tower_bot _ E W
  have : IsFractionRing (polynomials v C.x) E := .of_field _ _ fun e =>
    have ⟨a, ha, b, hb, h⟩ := exists_fraction v e.2
    ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext h.symm⟩
  have : IsScalarTower (polynomials v C.x) (IntermediateField.adjoin E {y}) W :=
    .of_algebraMap_eq fun _ => rfl
  refine Iff.trans (forall₂_congr fun r _ => ?_) (euler_of_tower (R := polynomials v C.x) (E := E)
    (IntermediateField.adjoin E {y}) (y := IntermediateField.AdjoinSimple.gen E y)
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := E) y)).adjoin_gen_eq_top hy δ)
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨a, h⟩ => by rw [trace_eq, ← h]; exact a.2⟩

theorem exists_polynomial (i : Fin d) (y : W) {r : W} (hr : r ∈ polynomials v C.x) :
    ∃ h : (polynomials v (update C.x i y))[X],
      aeval (C.x i) h = r ∧ aeval (C.x i) h.derivative = C.D i r := by
  induction hr using Subring.closure_induction with
  | mem a ha =>
    obtain ⟨c, hc, rfl⟩ | ⟨j, rfl⟩ := ha
    · exact ⟨.C ⟨_, const_mem_polynomials hc⟩, aeval_C _ _, by simp⟩
    obtain rfl | hj := eq_or_ne j i
    · exact ⟨X, by simp [C.D_x]⟩
    · exact ⟨.C ⟨_, var_mem_polynomials j⟩, (aeval_C _ _).trans (update_of_ne (β := fun _ => W) hj y C.x),
        by simp [C.D_x, hj.symm]⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨⟨f, hf⟩, g, hg⟩ := ha, hb
    exact ⟨f + g, by simp [hf, hg]⟩
  | neg a _ ha =>
    obtain ⟨f, hf⟩ := ha
    exact ⟨-f, by simp [hf]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨⟨f, hf⟩, g, hg⟩ := ha, hb
    exact ⟨f * g, by simp [hf, hg], by simp [hf, hg]; ring⟩

theorem exists_swap (i : Fin d) (y : W) (f : (polynomials v C.x)[X]) :
    ∃ h : (polynomials v (update C.x i y))[X], aeval (C.x i) h = aeval y f ∧
      aeval (C.x i) h.derivative = C.D i (aeval y f) - aeval y f.derivative * C.D i y := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨⟨f, hf⟩, g, hg⟩ := ha, hb
    exact ⟨f + g, by simp [hf, hg], by simp [hf, hg]; ring⟩
  | monomial n a =>
    obtain ⟨f, hf⟩ := exists_polynomial C i y (r := algebraMap _ W a) a.2
    obtain ⟨y', hy⟩ : ∃ y' : polynomials v (update C.x i y), algebraMap _ W y' = y :=
      ⟨⟨_, var_mem_polynomials i⟩, update_self (β := fun _ => W) i y C.x⟩
    refine ⟨f * .C (y' ^ n), by simp [hf, hy], ?_⟩
    rw [derivative_mul, derivative_C]
    simp [hf, hy, derivative_monomial]
    ring

theorem jacobian_update (y : Fin d → W) (i : Fin d) (b : W) :
    C.jacobian (update y i b) = (Matrix.of fun k j => C.D k (y j)).cramer (fun k => C.D k b) i := by
  rw [Matrix.cramer_apply, Coordinates.jacobian]
  congr 1
  ext k j
  by_cases h : j = i <;> simp [h]

theorem jacobian_update_x (i : Fin d) (b : W) : C.jacobian (update C.x i b) = C.D i b := by
  rw [jacobian_update, show (Matrix.of fun k j => C.D k (C.x j)) = 1 from Matrix.ext C.D_x,
    Matrix.cramer_one]
  rfl

omit [Algebra Qbar W] in
theorem eventually_isIntegral {A B : Subring W} {a b : W} (hB : ∀ r ∈ B, ∃ P : A[X], aeval a P = r)
    (hb : IsIntegral B b) : ∀ᶠ N : ℕ in atTop, ∀ R : Subring W, A ≤ R → b - a ^ N ∈ R → IsIntegral R a := by
  obtain ⟨f, hf, hb⟩ := hb
  choose P hP using fun k => hB (algebraMap _ W (f.coeff k)) (f.coeff k).2
  filter_upwards [eventually_gt_atTop 0, (eventually_all_finset (Finset.range f.natDegree)).2
    fun k _ => eventually_gt_atTop (P k).natDegree] with N hN hPN R hle hR
  obtain ⟨y, hy⟩ : ∃ y : R, algebraMap _ W y = b - a ^ N := ⟨⟨_, hR⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : A →+* R, (algebraMap R W).comp j = algebraMap A W :=
    ⟨Subring.inclusion hle, RingHom.ext fun _ => rfl⟩
  have hm := (monic_X_pow_add_C y hN.ne').pow f.natDegree
  refine ⟨_, hm.add_of_left (q := ∑ k ∈ Finset.range f.natDegree,
    (P k).map j * (X ^ N + .C y) ^ k) ?_, ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.2
      (degree_ne_bot.2 hm.ne_zero))).2 fun k hk => degree_lt_degree (natDegree_mul_le.trans_lt ?_))
    rw [natDegree_pow, natDegree_pow, natDegree_X_pow_add_C]
    have h₁ := (natDegree_map_le (f := j)).trans_lt (hPN k hk)
    have h₂ := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
    rw [Nat.succ_mul] at h₂
    omega
  · have h k : aeval a ((P k).map j) = algebraMap _ W (f.coeff k) := by
      rw [← hP, aeval_def, eval₂_map, hj, aeval_def]
    rw [← aeval_def, hf.as_sum] at hb
    rw [← aeval_def]
    simpa [h, hy] using hb

theorem eventually_var_mem (i : Fin d) {b : W} (hb : b ∈ integers v C.x) :
    ∀ᶠ N : ℕ in atTop, C.x i ∈ integers v (update C.x i (b - C.x i ^ N)) := by
  filter_upwards [eventually_isIntegral (B := polynomials v C.x)
    (fun r hr => (exists_polynomial C i 0 hr).imp fun _ h => h.1) hb] with N h
  have hvar := var_mem_polynomials (v := v) (x := update C.x i (b - C.x i ^ N))
  refine h _ (polynomials_le_of (fun _ => const_mem_polynomials) fun j => ?_) (by simpa using hvar i)
  by_cases h : j = i
  · simp [h]
  · simpa [h] using hvar j

theorem eventually_deriv_ne_zero (i : Fin d) (b : W) : ∀ᶠ N : ℕ in atTop, C.D i (b - C.x i ^ N) ≠ 0 := by
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  have hx := (algebraicIndependent C).ne_zero i
  have hD (N : ℕ) : C.x i * C.D i (C.x i ^ N) = N * C.x i ^ N := by
    cases N <;> simp [C.D_x]
    ring
  have key (N : ℕ) (hN : 0 < N) (h : C.D i (b - C.x i ^ N) = 0) :
      (N : W) = C.x i * C.D i (C.x i * C.D i b) / (C.x i * C.D i b) := by
    rw [map_sub, sub_eq_zero] at h
    rw [h, hD, eq_div_iff (by simp [hx, hN.ne']), ← nsmul_eq_mul N (C.x i ^ N), map_nsmul, mul_smul_comm,
      mul_smul_comm, hD]
  by_contra h
  obtain ⟨N, hN, h₁⟩ := frequently_atTop'.1 h 0
  obtain ⟨M, hM, h₂⟩ := frequently_atTop'.1 h N
  exact hM.ne (Nat.cast_injective ((key N hN h₁).trans (key M (hN.trans hM) h₂).symm))

variable [Algebra W Ω]

variable (v Ω) in
structure SameModel (C C' : Coordinates W d) : Prop where
  mem : ∀ i, C'.x i ∈ integers v C.x
  mem' : ∀ i, C.x i ∈ integers v C'.x
  tendsto : Tendsto (C.jacobian C'.x • ·) (bounded v C'.x Ω) (bounded v C.x Ω)

theorem SameModel.trans {C C' C'' : Coordinates W d} (h : SameModel v Ω C C')
    (h' : SameModel v Ω C' C'') : SameModel v Ω C C'' :=
  ⟨fun i => integer_trans h.mem (h'.mem i), fun i => integer_trans h'.mem' (h.mem' i),
    (h.tendsto.comp h'.tendsto).congr fun ρ => by rw [C.jacobian_eq_mul C' C''.x, mul_smul]; rfl⟩

variable [IsScalarTower Qbar W Ω] [Algebra.EssFiniteType Qbar W]

theorem sameModel_update (hv : IsAbove v ℓ) {C' : Coordinates W d} {i : Fin d} {y : W}
    (hC : C'.x = update C.x i y) (hy : y ∈ integers v C.x) (hx : C.x i ∈ integers v C'.x) :
    SameModel v Ω C C' := by
  have hi : C'.x i = y := by simp [hC]
  have hne {j} (h : j ≠ i) : C'.x j = C.x j := by simp [hC, h]
  have hmem' j : C.x j ∈ integers v C'.x := by
    obtain rfl | h := eq_or_ne j i
    exacts [hx, hne h ▸ integer_var C'.x j]
  refine ⟨fun j => ?_, hmem', tendsto_bounded_of fun s hs => ?_⟩
  · obtain rfl | h := eq_or_ne j i
    exacts [hi ▸ hy, hne h ▸ integer_var C.x j]
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField Qbar W, L = .adjoin Qbar (Set.range C.x ∪ {y}) := ⟨_, rfl⟩
  have hset : Set.range C.x ∪ {y} = Set.range C'.x ∪ {C.x i} := by
    ext a
    constructor <;> rintro (⟨j, rfl⟩ | rfl)
    · obtain rfl | h := eq_or_ne j i
      exacts [.inr rfl, .inl ⟨j, hne h⟩]
    · exact .inl ⟨i, hi⟩
    · obtain rfl | h := eq_or_ne j i
      exacts [.inr hi, .inl ⟨j, (hne h).symm⟩]
    · exact .inl ⟨i, rfl⟩
  have hsub {r} (hr : r ∈ Algebra.adjoin (polynomials v C'.x) {C.x i}) :
      r ∈ Algebra.adjoin (polynomials v C.x) {y} := by
    rw [Algebra.mem_adjoin_iff] at hr ⊢
    have h (R : Subring W) : Set.range (algebraMap R W) = R := Subtype.range_val
    rw [h, Subring.closure_union, Subring.closure_eq, polynomials, ← Subring.closure_union,
      Set.union_assoc] at hr ⊢
    rwa [hset]
  have hx' : IsIntegral (polynomials v C'.x) (C.x i) := hx
  have := isIntegrallyClosed_polynomials C' hv
  have hswap := exists_swap C i y (minpoly (polynomials v C.x) y)
  rw [← hC, minpoly.aeval] at hswap
  obtain ⟨_, h₀, hq⟩ := hswap
  obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hx' h₀
  simp only [derivative_mul, map_add, map_mul, minpoly.aeval, map_zero] at hq
  obtain ⟨S, hS⟩ := hx'.fg_adjoin_singleton
  filter_upwards [(eventually_all_finset S).2 fun r hr => eventually_polynomial (v := v) (x := C'.x)
    (mul_mem (integer_algebraMap (adjoin_le_integralClosure hx' (hS.le (Submodule.subset_span hr))))
      (integer_trans (fun j => integer_algebraMap (hmem' j)) hs))] with ρ hρ
  have h₁ := (euler C' hv hx (hset ▸ hL) (ρ s)).1 fun r hr => by
    replace hr := hS.ge hr
    induction hr using Submodule.span_induction with
    | mem r hr => exact apply_mul ρ r s ▸ hρ r hr
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, map_add]; exact add_mem ha hb
    | smul a b _ hb =>
      rw [Subring.smul_def, smul_eq_mul, mul_assoc, trace_rational_mul (rational_of_polynomial a.2)]
      exact mul_mem a.2 hb
  have hJ : C.D i y ∈ L := hL ▸ C.D_mem (fun j => IntermediateField.subset_adjoin _ _ (.inl ⟨j, rfl⟩)) i
    (IntermediateField.subset_adjoin _ _ (.inr rfl))
  have hT : (Algebra.trace L W (C.D i y * ρ s) : W) = C.D i y * Algebra.trace L W (ρ s) :=
    congrArg Subtype.val ((Algebra.trace L W).map_smul ⟨_, hJ⟩ _)
  rw [hC, jacobian_update_x, LinearMap.smul_apply, smul_eq_mul, ← one_mul (_ * _)]
  refine (euler C hv hy hL _).2 (hsub ?_) 1 (one_mem _)
  convert neg_mem (mul_mem (aeval_mem_adjoin_singleton _ (C.x i) (p := q)) h₁) using 1
  rw [hT]
  linear_combination (Algebra.trace L W (ρ s) : W) * hq

variable (Ω) in
theorem jacobian_induction (hv : IsAbove v ℓ) {P : W → Prop}
    (base : ∀ C', SameModel v Ω C C' → P (C.jacobian C'.x)) (sub : ∀ a b, P a → P b → P (a - b))
    {y : Fin d → W} (hy : ∀ i, y i ∈ integers v C.x) : P (C.jacobian y) := by
  suffices h : ∀ (S : Finset (Fin d)) C', SameModel v Ω C C' → (∀ i ∉ S, y i = C'.x i) → P (C.jacobian y) from
    h .univ C ⟨integer_var _, integer_var _, tendsto_id.congr (by simp)⟩ (by simp)
  intro S
  induction S using Finset.induction_on generalizing y with
  | empty => exact fun C' h h' => (funext fun i => h' i (by simp) : y = C'.x) ▸ base C' h
  | insert i S _ ih =>
    intro C' h h'
    have key (b) (hb : b ∈ integers v C'.x) :
        ∀ᶠ N : ℕ in atTop, P (C.jacobian (update y i (b - C'.x i ^ N))) := by
      filter_upwards [eventually_var_mem C' i hb, eventually_deriv_ne_zero C' i b] with N h₁ h₂
      obtain ⟨C'', hC⟩ := C'.exists_of_jacobian_ne_zero ((jacobian_update_x C' i _).trans_ne h₂)
      have hmem := sub_mem hb (pow_mem (integer_var C'.x i) N)
      refine ih (fun j => ?_) C'' (h.trans (sameModel_update C' hv hC hmem (hC ▸ h₁))) fun j hj => ?_ <;>
        by_cases e : j = i
      · simpa [e] using integer_trans h.mem hmem
      · simpa [e] using hy j
      · simp [hC, e]
      · simpa [hC, e] using h' j (by simp [e, hj])
    obtain ⟨N, h₁, h₂⟩ := ((key _ (integer_trans h.mem' (hy i))).and (key 0 (zero_mem _))).exists
    convert sub _ _ h₁ h₂ using 1
    conv_lhs => rw [← update_eq_self i y]
    rw [jacobian_update, jacobian_update, jacobian_update, ← Pi.sub_apply, ← map_sub]
    refine congrFun (congrArg _ (_root_.funext fun k => ?_)) i
    simp

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
