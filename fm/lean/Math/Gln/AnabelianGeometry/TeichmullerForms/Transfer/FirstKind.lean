import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Coordinates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.FirstKind
open Polynomial

variable {F : Type} [Field F] [Algebra Qbar F] {A : Subalgebra Qbar F} {V : ValuationSubring F} {b γ : F} {d : ℕ}

theorem eval_mem {S : Type*} [SetLike S F] [SubringClass S F] {B : S} (h : ∀ a ∈ A, a ∈ B) {P : F[X]}
    (hP : ∀ n, P.coeff n ∈ A) (hb : b ∈ B) : P.eval b ∈ B := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (h _ (hP n)) (pow_mem hb n)

theorem isIntegral_eval (hA : A.FG) {P : F[X]} (hP : ∀ n, P.coeff n ∈ A) (h : IsIntegral A (P.eval b * b)) :
    IsIntegral A (P.eval b) := by
  obtain ⟨S, rfl⟩ := hA
  rw [Point.isIntegral_iff S.finite_toSet] at h ⊢
  intro z hz
  by_cases hb : b ∈ z.ring
  · exact eval_mem (B := z.subalgebra) (Algebra.adjoin_le (S := z.subalgebra) hz) hP hb
  · simpa [show b ≠ 0 by rintro rfl; simp at hb] using mul_mem (h z hz) ((z.ring.mem_or_inv_mem b).resolve_left hb)

omit [Algebra Qbar F] in
theorem eval_divX_mul (P : F[X]) (b : F) : P.divX.eval b * b = P.eval b - P.coeff 0 :=
  eq_sub_of_add_eq (by simpa only [eval_add, eval_mul, eval_X, eval_C] using congr(eval b $P.divX_mul_X_add))

omit [Algebra Qbar F] in
theorem valuation_mul_le (a : F) (hb : b ∈ V) : V.valuation (a * b) ≤ V.valuation a := by
  rw [map_mul]
  exact mul_le_of_le_one_right' ((V.valuation_le_one_iff b).2 hb)

section valuation
variable (hV : ∀ a ∈ A, a ∈ V)
include hV

theorem mem_of_isIntegral (h : IsIntegral A b) : b ∈ V := by
  obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (x := b)).1
    (h.map_of_comp_eq (A.val.toRingHom.codRestrict V fun a => hV a a.2) (RingHom.id F) rfl)
  exact a.2

theorem valuation_intCast {n : ℤ} (hn : n ≠ 0) : V.valuation (n : F) = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  refine le_antisymm ((V.valuation_le_one_iff _).2 (intCast_mem V n)) ?_
  simpa [hn] using valuation_mul_le (n : F) (hV _ (A.algebraMap_mem (n : Qbar)⁻¹))

theorem exists_denominator (hA : A.FG) (hb : b ∈ V) (n : ℕ) {P : F[X]} (hP : ∀ n, P.coeff n ∈ A)
    (hn : V.valuation (P.coeff n) = 1) (hi : IsIntegral A (P.eval b)) (hlt : V.valuation (P.eval b) < 1) :
    ∃ Q : F[X], (∀ n, Q.coeff n ∈ A) ∧ V.valuation (Q.eval b) = 1 ∧ IsIntegral A (Q.eval b * b) := by
  induction n using Nat.strong_induction_on generalizing P with | _ n ih
  have hQ (n) : P.divX.coeff n ∈ A := coeff_divX (p := P) ▸ hP _
  have hi' : IsIntegral A (P.divX.eval b * b) :=
    eval_divX_mul P b ▸ hi.sub (isIntegral_algebraMap (x := (⟨_, hP 0⟩ : A)))
  rcases ((V.valuation_le_one_iff _).2 (eval_mem hV hQ hb)).eq_or_lt with h | h
  · exact ⟨_, hQ, h, hi'⟩
  cases n with
  | zero => simpa [eval_divX_mul, hn] using V.valuation.map_sub_lt hlt ((valuation_mul_le _ hb).trans_lt h)
  | succ n => exact ih n n.lt_succ_self hQ (by rwa [coeff_divX]) (isIntegral_eval hA hQ hi') h

theorem exists_simple_root (hb : b ∈ V) {n : ℕ} {P : F[X]} (hP : ∀ n, P.coeff n ∈ A)
    (hn : V.valuation (P.coeff n) = 1) (hlt : V.valuation (P.eval b) < 1) :
    ∃ Q : F[X], (∀ n, Q.coeff n ∈ A) ∧ V.valuation (Q.eval b) < 1 ∧ V.valuation (Q.derivative.eval b) = 1 := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P n with | _ k ih
  have hQ (n) : P.derivative.coeff n ∈ A :=
    coeff_derivative P n ▸ mul_mem (hP _) (add_mem (natCast_mem _ _) (one_mem _))
  rcases ((V.valuation_le_one_iff _).2 (eval_mem hV hQ hb)).eq_or_lt with h | h
  · exact ⟨P, hP, hlt, h⟩
  obtain ⟨m, hm⟩ : ∃ m, V.valuation (P.coeff (m + 1)) = 1 := by
    cases n with
    | succ n => exact ⟨n, hn⟩
    | zero =>
      by_contra! hne
      have h : V.valuation (P.divX.eval b) < 1 := by
        rw [eval_eq_sum_range]
        refine V.valuation.map_sum_lt one_ne_zero fun i _ => (valuation_mul_le _ (pow_mem hb i)).trans_lt ?_
        rw [coeff_divX]
        exact ((V.valuation_le_one_iff _).2 (hV _ (hP _))).lt_of_ne (hne i)
      simpa [eval_divX_mul, hn] using V.valuation.map_sub_lt hlt ((valuation_mul_le _ hb).trans_lt h)
  have hdeg : P.natDegree ≠ 0 := fun h => by simp [coeff_eq_zero_of_natDegree_lt (h.trans_lt m.succ_pos)] at hm
  refine ih _ (hd ▸ natDegree_derivative_lt hdeg) (n := m) hQ ?_ h rfl
  simpa [coeff_derivative, hm] using valuation_intCast hV (n := m + 1) (by omega)

omit hV [Algebra Qbar F] in
theorem exists_equal_terms {P : F[X]} (hP : P ≠ 0) (h : P.eval b = 0) (hb : b ≠ 0) :
    ∃ i ∈ P.support, ∃ j ∈ P.support, i ≠ j ∧
      V.valuation (P.coeff i * b ^ i) = V.valuation (P.coeff j * b ^ j) := by
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image (fun i => V.valuation (P.coeff i * b ^ i))
    (support_nonempty.2 hP)
  by_contra! hne
  have := V.valuation.map_sum_eq_of_lt (f := fun i => P.coeff i * b ^ i) hj fun i hi => by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    exact (hmax i hi.1).lt_of_ne (hne i hi.1 j hj hi.2)
  rw [eval_eq_sum, sum_def] at h
  rw [h, map_zero, eq_comm, Valuation.zero_iff] at this
  exact mul_ne_zero (mem_support_iff.1 hj) (pow_ne_zero _ hb) this

theorem valuation_derivation_lt (hA : A.FG)
    (hrel : ∀ b : F, ∃ (P : F[X]) (n : ℕ), (∀ n, P.coeff n ∈ A) ∧ V.valuation (P.coeff n) = 1 ∧ P.eval b = 0)
    (E : Derivation Qbar F F) (hlog : ∀ a ∈ A, E a / a ∈ V) {c : V.ValueGroup} (hc : 1 ≤ c)
    (hE : ∀ a ∈ A, V.valuation (E a) < c) (hb : b ∈ V) : V.valuation (E b) < c := by
  classical
  obtain ⟨L, hL, hAL, hbL⟩ : ∃ L : IntermediateField Qbar F, L.FG ∧ A ≤ L.toSubalgebra ∧ b ∈ L := by
    obtain ⟨S, rfl⟩ := hA
    exact ⟨_, ⟨insert b S, rfl⟩, Algebra.adjoin_le fun a ha => IntermediateField.subset_adjoin _ _
      (Finset.mem_insert_of_mem ha), IntermediateField.subset_adjoin _ _ (by simp)⟩
  obtain ⟨S, hS⟩ := integralClosure_fg hA hL hAL
  have hmem (a) : a ∈ Algebra.adjoin Qbar (S : Set F) ↔ a ∈ L ∧ IsIntegral A a := by rw [hS]; rfl
  obtain ⟨b₀, hb₀, hmax⟩ := (insert b S).exists_max_image (fun a => V.valuation (E a)) (by simp)
  replace hb₀ : b₀ ∈ L ∧ b₀ ∈ V := by
    rcases Finset.mem_insert.1 hb₀ with rfl | h
    exacts [⟨hbL, hb⟩, ((hmem _).1 (Algebra.subset_adjoin h)).imp_right (mem_of_isIntegral hV)]
  have hB (a) (ha : a ∈ Algebra.adjoin Qbar (S : Set F)) : V.valuation (E a) ≤ V.valuation (E b₀) := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hmax a (Finset.mem_insert_of_mem ha)
    | algebraMap r => simp
    | add a a' _ _ h h' => exact map_add E a a' ▸ V.valuation.map_add_le h h'
    | mul a a' ha ha' h h' =>
      rw [E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm a']
      exact V.valuation.map_add_le ((valuation_mul_le _ (mem_of_isIntegral hV ((hmem _).1 ha).2)).trans h')
        ((valuation_mul_le _ (mem_of_isIntegral hV ((hmem _).1 ha').2)).trans h)
  have hbound (a) (haL : a ∈ L) (ha : a ∈ V) : V.valuation (E a) ≤ V.valuation (E b₀) := by
    obtain ⟨P, n, hP, hn, h₀⟩ := hrel a
    obtain ⟨Q, hQ, hu, hi⟩ := exists_denominator hV hA ha n hP hn (h₀ ▸ isIntegral_zero) (by simp [h₀])
    have hQL := eval_mem (B := L) hAL hQ haL
    simpa [mul_comm a, hu] using V.valuation.map_sub_le (hB _ ((hmem _).2 ⟨mul_mem hQL haL, hi⟩))
      ((valuation_mul_le _ ha).trans (hB _ ((hmem _).2 ⟨hQL, isIntegral_eval hA hQ hi⟩)))
  refine (hbound b hbL hb).trans_lt (not_le.1 fun hle => ?_)
  have hpos := zero_lt_one.trans_le (hc.trans hle)
  have hsmall (m) (hmL : m ∈ L) (hm : V.valuation m < 1) : V.valuation (E m) < V.valuation (E b₀) := by
    rcases eq_or_ne m 0 with rfl | hm₀
    · simpa using hpos
    obtain ⟨P, n, hP, hn, h₀⟩ := hrel m
    obtain ⟨i, hi, j, hj, hij, h⟩ := exists_equal_terms (V := V) (by rintro rfl; simp at hn) h₀ hm₀
    rw [mem_support_iff] at hi hj
    set u := P.coeff i * m ^ i / (P.coeff j * m ^ j)
    have hu : V.valuation u = 1 := by rw [map_div₀, h, div_self (by simp [hj, hm₀])]
    have hpow (k : ℕ) : E (m ^ k) = k * m ^ k * (E m / m) := by
      cases k with
      | zero => simp
      | succ k => rw [E.leibniz_pow]; simp; field_simp; ring
    have : ((i - j : ℤ) : F) * (E m / m) = E u / u - (E (P.coeff i) / P.coeff i - E (P.coeff j) / P.coeff j) := by
      simp only [u, E.leibniz_div, E.leibniz, hpow, smul_eq_mul]
      push_cast
      field_simp
      ring
    have hq : V.valuation (E m / m) ≤ V.valuation (E b₀) := by
      rw [← one_mul (V.valuation _), ← valuation_intCast hV (n := i - j) (by omega), ← map_mul, this]
      refine V.valuation.map_sub_le ?_
        (((V.valuation_le_one_iff _).2 (sub_mem (hlog _ (hP i)) (hlog _ (hP j)))).trans (hc.trans hle))
      rw [map_div₀, hu, div_one]
      exact hbound u (L.div_mem (L.mul_mem (hAL (hP i)) (pow_mem hmL _)) (L.mul_mem (hAL (hP j)) (pow_mem hmL _)))
        ((V.valuation_le_one_iff _).1 hu.le)
    rw [← div_mul_cancel₀ (E m) hm₀, map_mul]
    exact (mul_le_mul' hq le_rfl).trans_lt (mul_lt_of_lt_one_right hpos hm)
  obtain ⟨P, n, hP, hn, h₀⟩ := hrel b₀
  obtain ⟨Q, hQ, hlt, hu⟩ := exists_simple_root hV hb₀.2 hP hn (by simp [h₀])
  have := V.valuation.map_sub_lt (hsmall _ (eval_mem (B := L) hAL hQ hb₀.1) hlt)
    (V.valuation.map_sum_lt (s := Q.support) hpos.ne' fun n _ =>
      (valuation_mul_le _ (pow_mem hb₀.2 n)).trans_lt ((hE _ (hQ n)).trans_le hle))
  rw [← coe_aeval_eq_eval, derivation_eval] at this
  simp [sum_def, hu] at this

theorem valuation_jacobian_lt (C : Coordinates F d) (hA : A.FG) (hx : ∀ i, C.x i ∈ A)
    (hD : ∀ i, ∀ a ∈ A, C.D i a ∈ V) (hγ : 1 < V.valuation γ) (hDγ : ∀ i, C.D i γ⁻¹ ∈ V)
    (hmul : ∀ a ∈ A, V.valuation a < 1 → γ * a ∈ A) {y : Fin d → F} (hy : ∀ i, y i ∈ V) :
    V.valuation (C.jacobian y) < V.valuation γ := by
  have hpos := zero_lt_one.trans hγ
  have hγ₀ : γ ≠ 0 := by rintro rfl; simp at hγ
  have hle (a) (ha : a ∈ V) := (V.valuation_le_one_iff a).2 ha
  have hpow (a) (ha : a ∈ A) (h₀ : a ≠ 0) : ∃ n, γ ^ n * a ∈ A ∧ V.valuation (γ ^ n * a) = 1 := by
    by_contra! h
    have hall (n) : γ ^ n * a ∈ A := by
      induction n with
      | zero => simpa
      | succ n ih => simpa [pow_succ', mul_assoc] using hmul _ ih ((hle _ (hV _ ih)).lt_of_ne (h n ih))
    have := isNoetherianRing_of_fg hA
    refine (hle γ (mem_of_isIntegral hV ?_)).not_gt hγ
    exact IsAlmostIntegral.isIntegral_of_nonZeroDivisors_le_comap
      ⟨⟨a, ha⟩, mem_nonZeroDivisors_of_ne_zero fun h => h₀ congr($h.1), fun n => ⟨⟨_, hall n⟩, mul_comm (γ ^ n) a⟩⟩
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ Subtype.val_injective)
  have hrel (b : F) : ∃ (P : F[X]) (n : ℕ), (∀ n, P.coeff n ∈ A) ∧ V.valuation (P.coeff n) = 1 ∧ P.eval b = 0 := by
    obtain ⟨P, hP, h₀⟩ := (C.isAlgebraic_of_mem hx).1 b
    by_contra! h
    have hroot (n : ℕ) : (γ ^ n • P.map (algebraMap A F)).eval b = 0 := by simp [h₀]
    have hall (n k : ℕ) : (γ ^ n • P.map (algebraMap A F)).coeff k ∈ A := by
      induction n generalizing k with
      | zero => simp
      | succ n ih =>
        simpa [pow_succ', mul_assoc] using
          hmul _ (ih k) ((hle _ (hV _ (ih k))).lt_of_ne fun hk => h _ k ih hk (hroot n))
    obtain ⟨n, -, hn⟩ := hpow _ P.leadingCoeff.2 (by simpa using hP)
    exact h _ P.natDegree (hall n) (by simpa using hn) (hroot n)
  have hlog (E : Derivation Qbar F F) (hE : ∀ a ∈ A, E a ∈ V) (hπ : γ * E γ⁻¹ ∈ V) (a) (ha : a ∈ A) :
      E a / a ∈ V := by
    rcases eq_or_ne a 0 with rfl | h₀
    · simp
    obtain ⟨n, hn, hu⟩ := hpow a ha h₀
    have : E (γ ^ n * a) / (γ ^ n * a) ∈ V := by
      rw [← V.valuation_le_one_iff, map_div₀, hu, div_one]
      exact hle _ (hE _ hn)
    convert add_mem this (mul_mem (natCast_mem V n) hπ) using 1
    cases n with
    | zero => simp
    | succ n => simp [E.leibniz_inv]; field_simp; ring
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · simpa [Coordinates.jacobian] using hγ
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => V.valuation (C.D i γ⁻¹)
  have hnormal (k) : V.valuation (C.D j (y k)) < V.valuation γ := by
    have hE (a) (ha : a ∈ A) : V.valuation ((γ⁻¹ • C.D j) a) < 1 :=
      (valuation_mul_le γ⁻¹ (hD j a ha)).trans_lt (by rwa [map_inv₀, inv_lt_one₀ hpos])
    simpa [inv_mul_lt_one₀ hpos] using valuation_derivation_lt hV hA hrel (γ⁻¹ • C.D j)
      (hlog _ (fun a ha => (V.valuation_le_one_iff _).1 (hE a ha).le) (by simpa [hγ₀] using hDγ j)) le_rfl hE (hy k)
  have htangent (i k) : C.D i (y k) - C.D i γ⁻¹ / C.D j γ⁻¹ * C.D j (y k) ∈ V := by
    let E := C.D i - (C.D i γ⁻¹ / C.D j γ⁻¹) • C.D j
    have hE (a) (ha : a ∈ A) : E a ∈ V := sub_mem (hD i a ha) (mul_mem ((V.valuation_le_one_iff _).1
      (by rw [map_div₀]; exact div_le_one_of_le₀ (hj i) zero_le)) (hD j a ha))
    have hπ : E γ⁻¹ = 0 := sub_eq_zero.2 (div_mul_cancel_of_imp fun h => by
      have := hj i
      rwa [show C.D j γ⁻¹ = 0 from h, map_zero, le_zero_iff, Valuation.zero_iff] at this).symm
    exact (V.valuation_le_one_iff _).1 (le_of_forall_gt fun c hc => valuation_derivation_lt hV hA hrel E
      (hlog E hE (by simp [hπ])) hc.le (fun a ha => (hle _ (hE a ha)).trans_lt hc) (hy k))
  let c (i) := if i = j then 0 else C.D i γ⁻¹ / C.D j γ⁻¹
  rw [Coordinates.jacobian, Matrix.det_eq_of_forall_row_eq_smul_add_const
    (B := .of fun i k => C.D i (y k) - c i * C.D j (y k)) c j (by simp [c]) (by simp [c]),
    ← Matrix.det_transpose, Matrix.det_apply']
  refine V.valuation.map_sum_lt hpos.ne' fun σ _ => ?_
  rw [mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_assoc]
  refine (valuation_mul_le _ (mul_mem (prod_mem fun i hi => ?_) (intCast_mem _ _))).trans_lt ?_
  · simpa [c, Finset.ne_of_mem_erase hi] using htangent i (σ i)
  · simpa [c] using hnormal (σ j)

end valuation

theorem exists_valuationSubring (I : Ideal A) [I.IsPrime] :
    ∃ V : ValuationSubring F, (∀ a ∈ A, a ∈ V) ∧ ∀ a : A, V.valuation a = 1 ↔ a ∉ I := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Localization.AtPrime I →+* F, ∀ a : A, φ (algebraMap A _ a) = a :=
    ⟨IsLocalization.lift (M := I.primeCompl) (g := algebraMap A F) fun a => Ne.isUnit fun h =>
      a.2 ((Subtype.ext h : a.1 = 0) ▸ I.zero_mem), IsLocalization.lift_eq _⟩
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing φ
  refine ⟨V, fun a ha => (congrArg (· ∈ V) (hφ ⟨a, ha⟩)).mp (hV _), fun a => ?_⟩
  rw [← hφ]
  exact (V.valuation_eq_one_iff ⟨_, hV _⟩).symm.trans ((isUnit_map_iff (φ.codRestrict V.toSubring hV) _).trans
    (IsLocalization.AtPrime.isUnit_to_map_iff _ I a))

theorem mem_of_forall_valuation (C : Coordinates F d) (hA : A.FG) (hx : ∀ i, C.x i ∈ A)
    (hD : ∀ i, ∀ a ∈ A, C.D i a ∈ A) {g : F} (hg : ∀ a ∈ A, IsIntegral A (a * g) → a * g ∈ A)
    (h : ∀ V : ValuationSubring F, (∀ a ∈ A, a ∈ V) →
      ∃ y : Fin d → F, (∀ i, y i ∈ V) ∧ ∃ h ∈ V, g = C.jacobian y * h) : g ∈ A := by
  by_contra hgA
  have := isNoetherianRing_of_fg hA
  obtain ⟨I, hI⟩ : ∃ I : A → Ideal A, ∀ r a, a ∈ I r ↔ r * g * a ∈ A :=
    ⟨fun r => (LinearMap.range (Algebra.linearMap A F)).comap (LinearMap.toSpanSingleton A F (r * g)),
      fun r a => by simp [Algebra.smul_def, mul_comm]⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 this (I '' {r | (r : F) * g ∉ A})
    ⟨_, 1, by simpa, rfl⟩
  have : (I r).IsPrime := by
    refine ⟨fun h => hr (by simpa using (hI r 1).1 (h ▸ trivial)), fun {a b} hab => or_iff_not_imp_left.2 fun ha => ?_⟩
    have hle : I r ≤ I (r * a) := fun c hc => (hI _ _).2 (by
      convert mul_mem a.2 ((hI _ _).1 hc) using 1; push_cast; ring)
    rw [eq_of_le_of_not_lt hle (hmax _ ⟨_, by simpa [hI, mul_right_comm] using ha, rfl⟩), hI]
    convert (hI _ _).1 hab using 1; push_cast; ring
  obtain ⟨π, hπ, hu⟩ : ∃ π, ∃ hπ : π ∈ I r, (⟨_, (hI r π).1 hπ⟩ : A) ∉ I r := by
    by_contra! hall
    obtain ⟨b, hb, hi⟩ := ((C.isAlgebraic_of_mem hx).1 g).exists_integral_multiple
    refine hr (hg r r.2 (isIntegral_of_smul_mem_submodule (Submodule.map (Algebra.linearMap A F) (I r))
      ((Submodule.ne_bot_iff _).2 ⟨b, ⟨b, (hI _ _).2 ?_, rfl⟩, by simpa using hb⟩)
      ((IsNoetherian.noetherian _).map _) _ ?_))
    · convert mul_mem r.2 (hg b b.2 hi) using 1; ring
    · rintro _ ⟨π, hπ, rfl⟩
      exact ⟨_, hall π hπ, rfl⟩
  obtain ⟨V, hV, hc⟩ := exists_valuationSubring (I r)
  replace hu : V.valuation (r * g * π) = 1 := (hc _).2 hu
  have hπ₁ : V.valuation π < 1 := ((V.valuation_le_one_iff _).2 (hV _ π.2)).lt_of_ne fun h => (hc _).1 h hπ
  obtain ⟨y, hy, k, hk, hgk⟩ := h V hV
  refine (valuation_jacobian_lt (γ := r * g) hV C hA hx (fun i a ha => hV _ (hD i a ha)) ?_ (fun i => ?_)
    (fun a ha h => (hI r ⟨a, ha⟩).1 (by_contra fun hn => h.ne ((hc _).2 hn))) hy).not_ge ?_
  · exact not_le.1 fun h => ((mul_le_of_le_one_left' h).trans_lt hπ₁).ne (by rwa [← map_mul])
  · have h₀ : (π : F) ≠ 0 := fun h => by simp [h] at hu
    have hm := (hI r π).1 hπ
    rw [← div_mul_cancel_right₀ h₀, Derivation.leibniz_div]
    exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])) _)
      (hV _ (sub_mem (mul_mem hm (hD i _ π.2)) (mul_mem π.2 (hD i _ hm))))
  · rw [mul_comm, hgk, mul_assoc]
    exact valuation_mul_le _ (mul_mem hk (hV _ r.2))

end MainClauses.AnabelianReciprocity.Forms.Transfer.FirstKind
