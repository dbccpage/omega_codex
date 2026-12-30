import Gln.ForMathlib.Circuit.Defs
later_mathlib

open Finset Circuit AddMonoidAlgebra
open Fintype (card)
open Matrix (vecCons vecTail)

namespace PlaneNet

abbrev Exponent (c : ℕ) := Fin (c + 1) → ℤ

abbrev Weight (c : ℕ) := AddMonoidAlgebra ℝ (Exponent c)

variable {c m X : ℕ} {q a : ℤ} {cap τ : Exponent c}

variable (q τ) in
noncomputable def dyadic : Weight c := single τ ((-2) ^ (-q))

variable (τ) in
noncomputable abbrev term : Weight c := dyadic (τ 0) τ

theorem dyadic_mul {q' τ'} : dyadic q τ * dyadic q' τ' = dyadic (q + q') (τ + τ') := by
  simp [dyadic, zpow_add₀, -neg_add_rev, neg_add]

theorem prod_term {J : Type} (s : Finset J) (τ : J → Exponent c) :
    ∏ j ∈ s, term (τ j) = term (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp only [prod_cons, sum_cons, term, dyadic_mul, Pi.add_apply, *]

theorem neg_two_pow_mul_smul_dyadic : ((-2) ^ m * a) • dyadic q τ = a • dyadic (q - m) τ := by
  simp [dyadic, zpow_sub₀, div_eq_mul_inv, mul_assoc, mul_left_comm]

variable (c X) in
noncomputable def exponentBox : Finset (Exponent c) := Fintype.piFinset fun _ => Icc (-X) X

theorem mem_exponentBox : τ ∈ exponentBox c X ↔ ∀ i, |τ i| ≤ X := by simp [exponentBox, abs_le]

theorem card_exponentBox_le {t : ℕ} (h : X < 2 ^ t) :
    #(exponentBox c X) ≤ 2 ^ ((t + 1) * (c + 1)) := by
  simpa [exponentBox, pow_mul] using Nat.pow_le_pow_left (by omega) _

namespace Weight

variable (cap) in
noncomputable def read : Weight c →+ UnitAddCircle :=
  .mk' (·.coeff.sum fun τ x => (propIndicator (τ ∈ Set.Icc 0 cap) : ℤ) • (x : UnitAddCircle))
    (by simp [Finsupp.sum_add_index'])

theorem mem_Icc_cons {τ : Exponent (c + 1)} :
    τ ∈ Set.Icc 0 (vecCons a cap) ↔ τ 0 ∈ Set.Icc 0 a ∧ vecTail τ ∈ Set.Icc 0 cap := by
  simp [Pi.le_def, vecTail, Fin.forall_fin_succ (n := c + 1), and_and_and_comm]

noncomputable def forget : Weight (c + 1) →+* Weight c :=
  mapDomainRingHom ℝ (.mk' (· ∘ .succ) fun _ _ => rfl)

@[simp] theorem read_dyadic : read cap (dyadic q τ) =
    (propIndicator (τ ∈ Set.Icc 0 cap) : ℤ) • (((-2) ^ (-q) : ℝ) : UnitAddCircle) := by
  simp [read, dyadic]

@[simp] theorem forget_dyadic {τ : Exponent (c + 1)} :
    forget (dyadic q τ) = dyadic q (vecTail τ) :=
  mapDomain_single

theorem coe_neg_two_zpow_eq_zero (ha : 0 ≤ a) : (((-2) ^ a : ℝ) : UnitAddCircle) = 0 := by
  lift a to ℕ using ha
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨(-2) ^ a, by simp⟩

theorem read_cons_dyadic {τ : Exponent (c + 1)}
    (kept : vecTail τ ∈ Set.Icc 0 cap → τ 0 ∈ Set.Icc 0 a ∨ q ≤ 0) :
    read (vecCons a cap) (dyadic q τ) = read cap (dyadic q (vecTail τ)) := by
  obtain integer | pos := le_or_gt q 0
  · simp [coe_neg_two_zpow_eq_zero (neg_nonneg.2 integer), -zpow_neg]
  · rw [read_dyadic, read_dyadic, mem_Icc_cons,
      and_iff_right_of_imp fun within => (kept within).resolve_right pos.not_ge]

theorem norm_read_dyadic_le (le : m ≤ q) : ‖read cap (dyadic q τ)‖ ≤ (2 ^ m)⁻¹ := by
  rw [read_dyadic, propIndicator]
  split_ifs
  · grw [one_smul, QuotientAddGroup.norm_mk_le_norm]
    simpa using inv_anti₀ (by positivity) (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) le)
  · simp

theorem read_prod_term {J : Type} [Fintype J] {a : J → ℕ} {n V : ℕ} (ha : ∀ j, a j ≤ m) (hn : 0 < n)
    (hV : card J * m ≤ V) :
    read ![(n * V : ℕ), V] (∏ j, term ![a j, m]) = (∏ j, ((-2) ^ a j)⁻¹ : ℝ) := by
  have halves : ∑ j, a j ≤ n * V := by
    grw [ha, sum_const, card_univ, smul_eq_mul, hV, ← Nat.le_mul_of_pos_left V hn]
  have total : ∑ j, ![(a j : ℤ), m] = ![(∑ j, a j : ℕ).cast, (card J * m : ℕ).cast] := by
    simp [funext_iff]
  simp [prod_term, total, Pi.le_def, halves, hV, prod_pow_eq_pow_sum, -Nat.cast_sum, -Nat.cast_mul,
    -Int.natCast_mul]

variable (X) in
def smallTerms : Set (Weight c) :=
  {w | ∃ (p : Prop) (τ : Exponent c),
    (∀ i, |τ i| ≤ X) ∧ 1 ≤ τ 1 ∧ (propIndicator p : ℤ) • term τ = w}

noncomputable def extend : Weight c →+* Weight (c + 1) :=
  mapDomainRingHom ℝ (.mk' (vecCons 0) (by simp))

noncomputable def firstVariable : Weight (c + 1) := dyadic 0 (vecCons 1 0)

theorem extend_dyadic_mul_firstVariable_pow :
    extend (dyadic q τ) * firstVariable ^ m = dyadic q (vecCons m τ) := by
  simp [extend, dyadic, firstVariable, single_pow, -nsmul_eq_mul]

noncomputable def twoAdic : Subsemiring (Weight (c + 2)) := Submonoid.subsemiringClosure
  { carrier := {w | ∃ (p a : ℤ) (τ : _), a • dyadic p τ = w ∧ 0 ≤ τ 0 ∧ p + τ 0 ≤ τ 2}
    one_mem' := ⟨0, 1, 0, by simp [dyadic, one_def]⟩
    mul_mem' := by
      rintro _ _ ⟨p, a, τ, rfl, nonneg, le⟩ ⟨p', a', τ', rfl, nonneg', le'⟩
      exact ⟨_, _, _, by rw [smul_mul_smul_comm, dyadic_mul], add_nonneg nonneg nonneg',
        by simp; linarith⟩ }

variable (β M : ℕ)

noncomputable def fewVertices : Subalgebra ℝ (Weight (c + 4)) :=
  Submodule.toSubalgebra
    (supported ℝ ℝ {τ : Exponent _ | 2 * β * τ 1 ≤ τ 0 - τ 4 + 2 * M * τ 2 + 3 * β * τ 3})
    (by simp [mem_supported, one_def]) fun x y hx hy τ mem => by
      obtain ⟨σ, hσ, σ', hσ', rfl⟩ := mem_add.1 (support_coeff_mul_subset x y mem)
      simpa [mul_add] using (add_le_add (hx hσ) (hy hσ')).trans_eq (by ring)

structure Rewrites (w : Weight (c + 1)) (w' : Weight (c + 4)) : Prop where
  forget_eq : forget (forget (forget w')) = w
  counted : forget (forget w') ∈ twoAdic
  few : w' ∈ fewVertices β M

variable {β M}

theorem le_of_sum_term_mem_fewVertices {J : Type} {s : Finset J} {τ : J → Exponent (c + 4)}
    (mem : ∑ j ∈ s, term (τ j) ∈ fewVertices β M) {j} (hj : j ∈ s) :
    2 * β * τ j 1 ≤ τ j 0 - τ j 4 + 2 * M * τ j 2 + 3 * β * τ j 3 := by
  classical
  have count : (∑ i ∈ s, term (τ i)).coeff (τ j) = #{i ∈ s | τ i = τ j} * (-2) ^ (-τ j 0) := by
    simp +contextual [dyadic, Finsupp.single_apply, sum_ite]
  exact mem_supported.1 mem (by simpa [count, zpow_ne_zero, -coeff_sum] using ⟨j, hj, rfl⟩)

section
variable {I : Type} {s : Finset I} {w : I → Weight (c + 1)} {w' : I → _}
    (h : ∀ i, Rewrites β M (w i) (w' i))
include h

theorem Rewrites.prod : Rewrites β M (∏ i ∈ s, w i) (∏ i ∈ s, w' i) :=
  ⟨by simp [(h _).1], by simp [prod_mem, (h _).2], prod_mem fun i _ => (h i).3⟩

theorem Rewrites.sum : Rewrites β M (∑ i ∈ s, w i) (∑ i ∈ s, w' i) :=
  ⟨by simp [(h _).1], by simp [sum_mem, (h _).2], sum_mem fun i _ => (h i).3⟩

end

theorem read_cons_of_mem_twoAdic {w} {cap : Exponent (c + 1)} (mem : w ∈ twoAdic) (le : cap 1 ≤ a) :
    read (vecCons a cap) w = read cap (forget w) := by
  induction mem using AddSubmonoid.closure_induction with
  | mem _ monomial =>
    obtain ⟨p, b, τ, rfl, nonneg, counted : p + τ 0 ≤ τ 2⟩ := monomial
    have kept (within : vecTail τ ∈ Set.Icc 0 cap) : τ 0 ∈ Set.Icc 0 a ∨ p ≤ 0 := by
      grind [show τ 2 ≤ cap 1 from within.2 1]
    rw [map_zsmul, map_zsmul, map_zsmul, forget_dyadic, read_cons_dyadic kept]
  | _ => simp [*]

end Weight

open Weight
open scoped Fin.CommRing Fin.IntCast

variable {k : ℕ}

abbrev Residue (k : ℕ) := Fin (2 ^ (4 * k + 2))

abbrev TermCode (k c : ℕ) := Fin (c + 1) → Residue k

variable (k) in
def Exponent.code (τ : Exponent c) : TermCode k c := fun v => τ v

variable (cap) in
noncomputable def TermCode.read (m : TermCode k c) : UnitAddCircle :=
  Weight.read cap (term fun v => Int.bmod (m v).1 (2 ^ (4 * k + 2)))

theorem read_prod_eq {I : Type} {K : Finset I} (few : #K ≤ 2 ^ (2 * k)) {u : I → Exponent c}
    (bounded : ∀ i v, |u i v| ≤ (2 ^ k : ℕ)) :
    read cap (∏ i ∈ K, term (u i)) = TermCode.read cap (∑ i ∈ K, (u i).code k) := by
  set T := ∑ i ∈ K, u i with hT
  have small (v) : |T v| ≤ (2 ^ (4 * k) : ℕ) := by
    grw [hT, Finset.sum_apply, abs_sum_le_sum_abs, bounded, sum_const, few,
      nsmul_eq_mul, ← Nat.cast_mul,
      ← pow_add, show 2 * k + k ≤ 4 * k by omega]
  have cast (v) : (∑ i ∈ K, (u i).code k) v = T v := by simp [Exponent.code, hT]
  have least (v) : Int.bmod (T v) (2 ^ (4 * k + 2)) = T v :=
    Int.bmod_eq_of_le (by grind [small v]) (by grind [small v])
  rw [prod_term, ← hT, TermCode.read]
  congr 2 with v
  rw [cast, Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_bmod,
    least]

end PlaneNet
