import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A
abbrev hasValueAt₃ {k F : Type} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F) (a : F) (c : k) : Prop := V.valuation (a - algebraMap k F c) < 1
variable {k F : Type} [Field k] [Field F] [Algebra k F] [Algebra k[X] F] {u a : F} {V V₀ : ValuationSubring F} {c e : k} {L : IntermediateField k F}
omit [Algebra k F] in
theorem aeval_bivariate_mem_subring {S : Type} [SetLike S F] [SubringClass S F] {W : S} (h : ∀ q, algebraMap k[X] F q ∈ W) (m : a ∈ W) (P : k[X][X]) : aeval a P ∈ W := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (h _) (pow_mem m i)
omit [Algebra k F] in
theorem isIntegral_of_forall_mem_valuationSubring (h : ∀ W : ValuationSubring F, (∀ q, algebraMap k[X] F q ∈ W) → a ∈ W) : IsIntegral k[X] a := by
  by_contra n
  have : IsIntegrallyClosedIn (integralClosure k[X] F).toSubring F := Subring.isIntegrallyClosedIn_iff.2 fun x i => isIntegral_trans (A := integralClosure k[X] F) x i
  obtain ⟨W, l, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k[X] F).toSubring) (x := a) n
  exact m (h W fun q => l (isIntegral_algebraMap (x := q)))
omit [Algebra k[X] F] in
theorem hasValueAt_aeval (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (q : k[X]) : hasValueAt₃ V (aeval u q) (q.eval c) := by
  induction q using Polynomial.induction_on with
  | C a => simp [hasValueAt₃]
  | add p q a b => rw [map_add, eval_add]; exact place_valuation_add_sub_lt_one a b
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, eval_mul, aeval_X, eval_X]; exact place_valuation_mul_sub_lt_one h i E
omit [Algebra k[X] F] in
theorem valuation_eq_one_of_hasValueAt (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V a c) (n : c ≠ 0) : V.valuation a = 1 :=
  ((V.valuation_le_one_iff _).2 (mem_place_of_valuation_sub_lt_one₃ h E)).eq_of_not_lt fun l => n (place_residue_unique h E (by simpa using l))
omit [Algebra k[X] F] in
theorem aeval_mem_intermediateField (m : u ∈ L) (q : k[X]) : aeval u q ∈ L := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => L.smul_mem (pow_mem m i)
theorem div_mem_of_valuation_eq_one (m : a ∈ V) (h : V.valuation u = 1) : a / u ∈ V := by
  rwa [← V.valuation_le_one_iff, map_div₀, h, div_one, V.valuation_le_one_iff]
theorem div_mem_of_valuation_le₃ (h : V.valuation a ≤ V.valuation u) : a / u ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ h zero_le
theorem valuation_mul_lt_one_of_mem₄ (m : a ∈ V) (h : V.valuation u < 1) : V.valuation (a * u) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 m)).trans_lt h
variable (hu : ∀ q, algebraMap k[X] F q = aeval u q)
include hu
theorem mem_valuationSubring_of_isIntegral₁₄ (h : IsPlaceTrivialOnConstants k V) (m : u ∈ V) (i : IsIntegral k[X] a) : a ∈ V := by
  have hi : IsIntegral V a := i.map_of_comp_eq ((algebraMap k[X] F).codRestrict V fun q => hu q ▸ place_aeval_mem h m q) (RingHom.id F) (RingHom.ext fun _ => rfl)
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact w.2
theorem isIntegral_polynomial_algebraMap_const (c : k) : IsIntegral k[X] (algebraMap k F c) := by
  simpa [hu] using isIntegral_algebraMap (A := F) (x := C c)
theorem hasValueAt_aeval₂ (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (E' : hasValueAt₃ V a e) (P : k[X][X]) : hasValueAt₃ V (aeval a P) ((P.map (evalRingHom c)).eval e) := by
  induction P using Polynomial.induction_on with
  | C a => simpa [hu] using hasValueAt_aeval h E a
  | add p q a b => rw [map_add, Polynomial.map_add, eval_add]; exact place_valuation_add_sub_lt_one a b
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.map_mul, eval_mul, aeval_X, map_X, eval_X]; exact place_valuation_mul_sub_lt_one h i E'
theorem eval_map_eq_zero_of_hasValueAt (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (E' : hasValueAt₃ V a e) {P : k[X][X]} (z : aeval a P = 0) : (P.map (evalRingHom c)).eval e = 0 :=
  place_residue_unique h (hasValueAt_aeval₂ hu h E E' P) (by simp [z])
variable (ut : Transcendental k u) [Algebra.IsAlgebraic k[X] F]
include ut
theorem exists_integral_unit_denominator₃ (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (uL : u ∈ L) (aL : a ∈ L) (m : a ∈ V) : ∃ t ∈ L, IsIntegral k[X] t ∧ IsIntegral k[X] (t * a) ∧ V.valuation t = 1 := by
  classical
  have : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective _ _).2 (funext hu ▸ transcendental_iff_injective.1 ut)
  obtain ⟨P, P0, z⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k[X]) a
  have z' := aeval_primPart_eq_zero P0 z
  have pr := P.isPrimitive_primPart
  generalize P.primPart = Q at z' pr
  have cf : ∀ j n, (divX^[j] Q).coeff n = Q.coeff (n + j) := fun j => by
    induction j with
    | zero => simp
    | succ j i => intro n; rw [Function.iterate_succ_apply', coeff_divX, i, add_assoc, add_comm 1]
  have st : ∀ j, aeval a (divX^[j + 1] Q) * a = aeval a (divX^[j] Q) - algebraMap _ F (Q.coeff j) := fun j => by
    have := congrArg (aeval a) (divX_mul_X_add (divX^[j] Q))
    rw [map_add, map_mul, aeval_X, aeval_C, cf, zero_add] at this
    rw [Function.iterate_succ_apply', ← this, add_sub_cancel_right]
  have it : ∀ j, IsIntegral k[X] (aeval a (divX^[j] Q)) := fun j => isIntegral_of_forall_mem_valuationSubring fun W w => by
    by_cases aW : a ∈ W
    · exact aeval_bivariate_mem_subring w aW _
    induction j with
    | zero => simp [z']
    | succ j i =>
      rw [← mul_inv_cancel_right₀ (show a ≠ 0 by rintro rfl; exact aW (zero_mem _)) (aeval _ _), st]
      exact mul_mem (sub_mem i (w _)) ((W.mem_or_inv_mem a).resolve_left aW)
  by_contra! n
  have lt : ∀ j, V.valuation (aeval a (divX^[j] Q)) < 1 := fun j => by
    rcases j with _ | j
    · simp [z']
    exact ((V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (it _))).lt_of_ne
      (n _ (aeval_bivariate_mem_subring (fun q => hu q ▸ aeval_mem_intermediateField uL q) aL _) (it _) (st j ▸ (it j).sub isIntegral_algebraMap))
  refine not_isUnit_X_sub_C c (pr _ ((C_dvd_iff_dvd_coeff _ _).2 fun j => dvd_iff_isRoot.2 (place_residue_unique h (hasValueAt_aeval h E _) ?_)))
  rw [map_zero, sub_zero, ← hu, ← sub_sub_cancel (aeval a (divX^[j] Q)) (algebraMap _ _ _), ← st, mul_comm]
  exact Valuation.map_sub_lt _ (lt j) (valuation_mul_lt_one_of_mem₄ m (lt _))
theorem mem_of_mem_of_integral_valuation_lt_one (h : IsPlaceTrivialOnConstants k V) (h₀ : IsPlaceTrivialOnConstants k V₀) (m : u ∈ V) (E : hasValueAt₃ V₀ u c) (uL : u ∈ L) (s : ∀ a ∈ L, IsIntegral k[X] a → V.valuation a < 1 → V₀.valuation a < 1) (aL : a ∈ L) (n : a ∈ V₀) : a ∈ V := by
  obtain ⟨t, tL, i, j, o⟩ := exists_integral_unit_denominator₃ hu ut h₀ E uL aL n
  have : V.valuation t = 1 := ((V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₁₄ hu h m i)).eq_of_not_lt fun l => (s t tL i l).ne o
  simpa [show t ≠ 0 by rintro rfl; simp at o] using div_mem_of_valuation_eq_one (mem_valuationSubring_of_isIntegral₁₄ hu h m j) this
theorem mem_of_hasValueAt_generators (h : IsPlaceTrivialOnConstants k V) (h₀ : IsPlaceTrivialOnConstants k V₀) (E : hasValueAt₃ V u c) (E₀ : hasValueAt₃ V₀ u c) (uL : u ∈ L) {S : Set F} {δ : k[X]} (n : δ.eval c ≠ 0) (g : ∀ a ∈ L, IsIntegral k[X] a → aeval u δ * a ∈ Algebra.adjoin k[X] S)
    (s : ∀ z ∈ S, ∃ e : k, hasValueAt₃ V z e ∧ hasValueAt₃ V₀ z e) (aL : a ∈ L) (m : a ∈ V₀) : a ∈ V := by
  refine mem_of_mem_of_integral_valuation_lt_one hu ut h h₀ (mem_place_of_valuation_sub_lt_one₃ h E) E₀ uL (fun b bL i l => ?_) aL m
  have : ∀ y ∈ Algebra.adjoin k[X] S, ∃ e : k, hasValueAt₃ V y e ∧ hasValueAt₃ V₀ y e := fun y m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact s x m
    | algebraMap q => exact ⟨_, hu q ▸ hasValueAt_aeval h E q, hu q ▸ hasValueAt_aeval h₀ E₀ q⟩
    | add x y _ _ a b => obtain ⟨_, a, a'⟩ := a; obtain ⟨_, b, b'⟩ := b; exact ⟨_, place_valuation_add_sub_lt_one a b, place_valuation_add_sub_lt_one a' b'⟩
    | mul x y _ _ a b => obtain ⟨_, a, a'⟩ := a; obtain ⟨_, b, b'⟩ := b; exact ⟨_, place_valuation_mul_sub_lt_one h a b, place_valuation_mul_sub_lt_one h₀ a' b'⟩
  obtain ⟨e, x, y⟩ := this _ (g b bL i)
  obtain rfl := place_residue_unique h (d := 0) x (by simpa using valuation_mul_lt_one_of_mem₄ (place_aeval_mem h (mem_place_of_valuation_sub_lt_one₃ h E) δ) l)
  simpa [hasValueAt₃, valuation_eq_one_of_hasValueAt h₀ (hasValueAt_aeval h₀ E₀ δ) n] using y
variable {θ : Derivation k F F} (θ1 : θ u = 1) {δ : k[X]} (hδ : ∀ a ∈ V, aeval u δ * θ a ∈ V)
include θ1 hδ
omit ut hu [Algebra k[X] F] [Algebra.IsAlgebraic k[X] F] in
theorem valuation_le_valuation_sub_of_eval_ne_zero (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (n : δ.eval c ≠ 0) (l : V.valuation a < 1) : V.valuation a ≤ V.valuation (u - algebraMap k F c) := by
  by_contra! o
  have a0 : a ≠ 0 := by rintro rfl; simp at o
  have b : V.valuation ((u - algebraMap k F c) / a) < 1 := by rw [map_div₀]; exact (div_lt_one₀ (zero_le.trans_lt o)).2 o
  have := θ.leibniz ((u - algebraMap k F c) / a) a
  rw [div_mul_cancel₀ _ a0, map_sub, θ1, θ.map_algebraMap, sub_zero, smul_eq_mul, smul_eq_mul] at this
  have x := V.valuation.map_add_lt (valuation_mul_lt_one_of_mem₄ (hδ a ((V.valuation_le_one_iff _).1 l.le)) b) (valuation_mul_lt_one_of_mem₄ (hδ _ ((V.valuation_le_one_iff _).1 b.le)) l)
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (θ a), mul_comm _ a, ← this, mul_one] at x
  exact x.ne (valuation_eq_one_of_hasValueAt h (hasValueAt_aeval h E δ) n)
omit θ1 hδ ut hu [Algebra k[X] F] [Algebra.IsAlgebraic k[X] F] in
theorem valuation_aeval_le_valuation_sub_of_root (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (n : δ.eval c = 0) : V.valuation (aeval u δ) ≤ V.valuation (u - algebraMap k F c) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 n
  simpa using mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (place_aeval_mem h (mem_place_of_valuation_sub_lt_one₃ h E) q))
theorem exists_int_residue_logDeriv₂ (h : IsPlaceTrivialOnConstants k V) (E : hasValueAt₃ V u c) (y : F) : ∃ N : ℤ, aeval u δ ^ 2 * (θ y / y - N / (u - algebraMap k F c)) ∈ V := by
  obtain rfl | y0 := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  wlog m : y ∈ V generalizing y
  · obtain ⟨N, n⟩ := this y⁻¹ (inv_ne_zero y0) ((V.mem_or_inv_mem y).resolve_left m)
    refine ⟨-N, ?_⟩
    convert neg_mem n using 1
    rw [θ.leibniz_inv, smul_eq_mul]; push_cast; field_simp; ring
  have t0 : u - algebraMap k F c ≠ 0 := fun e => ut (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, V.valuation (u - algebraMap k F c) ^ M ≤ V.valuation y := by
    obtain ⟨β, β0, i⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) y⁻¹).exists_integral_multiple
    obtain ⟨q, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd β β0 c
    have := (V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) i)
    rw [Algebra.smul_def, hu, e, map_mul, map_mul, map_mul, valuation_eq_one_of_hasValueAt h (hasValueAt_aeval h E q) (mt dvd_iff_isRoot.2 n), mul_one, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 y0)), one_mul] at this
    exact ⟨_, by simpa using this⟩
  have k0 : ∀ y ∈ V, V.valuation (u - algebraMap k F c) < V.valuation y → ∃ N : ℤ, aeval u δ ^ 2 * (θ y / y - N / (u - algebraMap k F c)) ∈ V := fun y m l => ⟨0, by
    have : aeval u δ / y ∈ V := by
      by_cases n : δ.eval c = 0
      · exact div_mem_of_valuation_le₃ ((valuation_aeval_le_valuation_sub_of_root h E n).trans l.le)
      · exact div_mem_of_valuation_eq_one (place_aeval_mem h (mem_place_of_valuation_sub_lt_one₃ h E) δ) (((V.valuation_le_one_iff _).2 m).eq_of_not_lt fun o => (valuation_le_valuation_sub_of_eval_ne_zero θ1 hδ h E n o).not_gt l)
    convert mul_mem this (hδ y m) using 1
    simp; ring⟩
  induction M generalizing y with
  | zero => exact k0 y m (E.trans_le (by simpa using hM))
  | succ M i =>
    rcases lt_or_ge (V.valuation (u - algebraMap k F c)) (V.valuation y) with l | l
    · exact k0 y m l
    obtain ⟨N, n⟩ := i _ (div_ne_zero y0 t0) (div_mem_of_valuation_le₃ l) (by rwa [map_div₀, le_div_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 t0)), ← pow_succ])
    refine ⟨N + 1, ?_⟩
    convert n using 2
    rw [θ.leibniz_div, map_sub, θ1, θ.map_algebraMap]
    simp only [smul_eq_mul]; push_cast; field_simp; ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
