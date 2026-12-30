import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity IntermediateField
open Polynomial hiding derivative

variable (K : Type) {F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

def IsGauss (ν : Valuation F Γ) (x : F) : Prop :=
  ∀ a : K, ν (x - algebraMap K F a) = max 1 (ν (algebraMap K F a))

variable {K} {ν : Valuation F Γ} {x : F}

theorem valuation_sub_eq_max {a : F} (hx : ν x ≤ 1) (h : 1 ≤ ν (x - a)) : ν (x - a) = max 1 (ν a) := by
  rcases le_or_gt (ν a) 1 with ha | ha
  · rw [max_eq_left ha]; exact le_antisymm (ν.map_sub_le hx ha) h
  · rw [max_eq_right ha.le, ν.map_sub_eq_of_lt_right (hx.trans_lt ha)]

theorem valuation_coeff_X_sub_C_mul {p : F[X]} {M : Γ} (h : ∀ i, ν (p.coeff i) ≤ M) (a : F) (i : ℕ) :
    ν (((X - C a) * p).coeff i) ≤ max 1 (ν a) * M := by
  rw [sub_mul, coeff_sub, coeff_C_mul]
  refine ν.map_sub_le ?_ (by rw [map_mul]; exact mul_le_mul' le_sup_right (h i))
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul]; exact le_mul_of_one_le_of_le le_sup_left (h i)

variable (ν) in
theorem valuation_coeff_prod {ι : Type} (s : Finset ι) (a : ι → F) (i : ℕ) :
    ν ((∏ l ∈ s, (X - C (a l))).coeff i) ≤ ∏ l ∈ s, max 1 (ν (a l)) := by
  induction s using Finset.cons_induction generalizing i with
  | empty => by_cases h : i = 0 <;> simp [coeff_one, h]
  | cons l s _ ih => simpa only [Finset.prod_cons] using valuation_coeff_X_sub_C_mul ih _ i

@[elab_as_elim] theorem linear_induction [IsAlgClosed K] {P : K[X] → Prop} (const : ∀ a, P (C a))
    (linear : ∀ a p, P p → P ((X - C a) * p)) (p : K[X]) : P p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => simpa using const _
  | cons a s ih => simpa [mul_left_comm] using linear a _ ih

variable (ν) in
theorem exists_valuation_extension {E : Type} [Field E] (φ : F →+* E) :
    ∃ A : ValuationSubring E, (A.valuation.comap φ).IsEquiv ν := by
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing (φ.comp ν.valuationSubring.subtype)
  refine ⟨A, Valuation.isEquiv_of_val_le_one fun f => ?_⟩
  rw [Valuation.comap_apply, A.valuation_le_one_iff]
  refine ⟨fun h => ?_, fun h => hA ⟨f, h⟩⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  refine (ν.valuationSubring.mem_or_inv_mem f).elim id fun h' => ?_
  have := hl.1 ⟨f⁻¹, h'⟩ (.of_mul_eq_one ⟨φ f, h⟩ (Subtype.ext (by
    change φ f⁻¹ * φ f = 1
    simp [hf])))
  simpa using Submonoid.inv_mem_of_isUnit this

section galois
variable {B : Type} [Field B] [Algebra B F] [FiniteDimensional B F]

theorem exists_le_valuation_sub (hν : ∀ m : ℕ, m ≠ 0 → ν m = 1) (hB : ∀ f, ∃ b, ν (algebraMap B F b) = ν f)
    {σ : F ≃ₐ[B] F} (hσ : σ ≠ 1) : ∃ r, ν r ≤ 1 ∧ 1 ≤ ν (r - σ r) := by
  by_contra! H
  obtain ⟨a, ha⟩ : ∃ a, ν (σ a - a) = 1 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hσ
    obtain ⟨b, hb⟩ := hB (σ a - a)
    refine ⟨a / algebraMap B F b, ?_⟩
    rw [map_div₀, σ.commutes, ← sub_div, map_div₀, hb, div_self (by simpa [sub_eq_zero] using ha)]
  have key (m : ℕ) : ν ((σ ^ m) (σ a - a) - (σ a - a)) < 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := ν.map_sub_lt ih (H _ ((ν.map_eq_of_sub_lt (ih.trans_eq ha.symm)).trans ha).le)
      rwa [sub_sub_sub_cancel_left, ← AlgEquiv.mul_apply, ← pow_succ'] at this
  have := ν.map_sum_lt (s := .range (orderOf σ)) one_ne_zero fun m _ => key m
  have e : ∑ m ∈ Finset.range (orderOf σ), (σ ^ m) (σ a - a) = 0 := by
    simp only [map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub fun m => (σ ^ m) a, pow_orderOf_eq_one, pow_zero, sub_self]
  rw [Finset.sum_sub_distrib, e, zero_sub, ν.map_neg, Finset.sum_const, nsmul_eq_mul, map_mul, ha,
    Finset.card_range, hν _ (orderOf_pos σ).ne'] at this
  simp at this

variable [IsGalois B F] (D : Derivation K F F) (hD : ∀ b, ν (D (algebraMap B F b)) ≤ ν (algebraMap B F b))
include hD

theorem valuation_derivation_le_one {r : F} (hr : ν r ≤ 1) (h : ∀ σ : F ≃ₐ[B] F, σ ≠ 1 → 1 ≤ ν (r - σ r)) :
    ν (D r) ≤ 1 := by
  classical
  set p : F[X] := ∏ σ : F ≃ₐ[B] F, (X - C (σ r))
  set M := ∏ σ : F ≃ₐ[B] F, max 1 (ν (σ r))
  have hp : p = (X - C r) * ∏ σ ∈ Finset.univ.erase (1 : F ≃ₐ[B] F), (X - C (σ r)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ 1)).symm
  have h₁ : ν (p.derivative.eval r) = M := by
    rw [hp]
    simp only [derivative_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      derivative_X_sub_C, one_mul, eval_prod, map_prod]
    rw [Finset.prod_congr rfl fun σ hσ => valuation_sub_eq_max hr (h σ (Finset.ne_of_mem_erase hσ))]
    exact Finset.prod_erase _ (max_eq_left hr)
  have h₂ (i) : ν (D (p.coeff i)) ≤ M := by
    obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := B) (p.coeff i)).2 fun σ =>
      MulSemiringAction.smul_coeff_charpoly r i σ
    exact (hb ▸ hD b).trans (valuation_coeff_prod ν _ _ i)
  have h₃ : D (p.eval r) = p.derivative.eval r * D r + ∑ i ∈ p.support, r ^ i * D (p.coeff i) := by
    rw [derivative_eval, eval_eq_sum]
    simp [Polynomial.sum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]
  rw [show p.eval r = 0 by simp [hp], map_zero, eq_comm, add_eq_zero_iff_eq_neg] at h₃
  refine (mul_le_iff_le_one_right (a := M) (zero_lt_one.trans_le (Finset.one_le_prod (by simp)))).1 ?_
  nth_rw 1 [← h₁, ← map_mul, h₃, ν.map_neg]
  exact ν.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_of_le_one_of_le (pow_le_one' hr i) (h₂ i)

theorem valuation_derivation_le [CharZero F] (hν : ∀ m : ℕ, m ≠ 0 → ν m = 1)
    (hB : ∀ f, ∃ b, ν (algebraMap B F b) = ν f) (f : F) : ν (D f) ≤ ν f := by
  classical
  have hq (q : ℚ) (f : F) : ν (q • f) ≤ ν f := by
    rw [Rat.smul_def, map_mul, Rat.cast_def, map_div₀, hν _ q.den_nz, div_one]
    exact mul_le_of_le_one_left' (intCast_mem ν.integer _)
  let R : Submodule ℚ F := ⟨ν.integer.toAddSubmonoid, fun q f h => (hq q f).trans h⟩
  let I : Submodule ℚ F := ⟨⟨⟨{f | ν f < 1}, ν.map_add_lt⟩, by simp⟩, fun q f h => (hq q f).trans_lt h⟩
  have key (r : F) (hr : ν r ≤ 1) : ν (D r) ≤ 1 := by
    by_contra H
    obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun σ : F ≃ₐ[B] F =>
      (if σ = 1 then R.comap (D : F →+ F).toRatLinearMap
        else I.comap (.id - (σ : F →+ F).toRatLinearMap)).comap R.subtype) fun σ e => by
      rw [Submodule.comap_subtype_eq_top] at e
      split_ifs at e with hσ
      · exact H (e hr)
      · obtain ⟨r, h₁, h₂⟩ := exists_le_valuation_sub hν hB hσ
        exact h₂.not_gt (e h₁)
    refine hr 1 ?_
    rw [ite_eq_left rfl]
    exact valuation_derivation_le_one D hD r.2 fun σ hσ => not_lt.1 fun h => hr σ (by rwa [ite_eq_right hσ])
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨b, hb⟩ := hB f
  have h₁ : ν (f / algebraMap B F b) = 1 := by simp [hb, hf]
  nth_rw 1 [← div_mul_cancel₀ f (ν.ne_zero_iff.1 (hb ▸ ν.ne_zero_iff.2 hf)), D.leibniz]
  refine ν.map_add_le ?_ ?_ <;> rw [smul_eq_mul, map_mul, ← hb]
  · rw [h₁, one_mul]; exact hD b
  · exact mul_le_of_le_one_right' (key _ h₁.le)

end galois

namespace IsGauss

theorem of_le (hx : ν x ≤ 1) (h : ∀ a : K, 1 ≤ ν (x - algebraMap K F a)) : IsGauss K ν x :=
  fun a => valuation_sub_eq_max hx (h a)

theorem eq_one (h : IsGauss K ν x) : ν x = 1 := by simpa using h 0

theorem one_le (h : IsGauss K ν x) (a : K) : 1 ≤ ν (x - algebraMap K F a) := h a ▸ le_sup_left

variable [IsAlgClosed K]

theorem transcendental (h : IsGauss K ν x) : Transcendental K x :=
  transcendental_iff_notMem_range.2 fun ⟨a, ha⟩ => by simpa [ha] using h.one_le a

theorem coeff_le (h : IsGauss K ν x) (p : K[X]) (i : ℕ) : ν (algebraMap K F (p.coeff i)) ≤ ν (aeval x p) := by
  induction p using linear_induction generalizing i with
  | const a => by_cases hi : i = 0 <;> simp [coeff_C, hi]
  | linear a p ih =>
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, h]
    exact valuation_coeff_X_sub_C_mul (ν := ν.comap (algebraMap K F)) ih a i

theorem exists_eq_of_mem (h : IsGauss K ν x) {f : F} (hf : f ∈ K⟮x⟯) : ∃ c, ν (algebraMap K F c) = ν f := by
  have (p : K[X]) : ∃ c, ν (algebraMap K F c) = ν (aeval x p) := by
    induction p using linear_induction with
    | const a => exact ⟨a, by simp⟩
    | linear a p ih =>
      obtain ⟨c, hc⟩ := ih
      rcases max_choice 1 (ν (algebraMap K F a)) with e | e
      exacts [⟨c, by simp [h a, e, hc]⟩, ⟨a * c, by simp [h a, e, hc]⟩]
  choose c hc using this
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K f).1 hf
  exact ⟨c p / c q, by simp [hc]⟩

variable [IsFunctionField K F]

theorem exists_eq (h : IsGauss K ν x) (f : F) : ∃ c, ν (algebraMap K F c) = ν f := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by simp⟩
  have := IsFunctionField.finiteDimensional_adjoin h.transcendental
  obtain ⟨p, hp, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮x⟯) f
  by_contra! H
  have key {i j : ℕ} (hij : i < j) (hj : j ∈ p.support) : ν (p.coeff i * f ^ i) ≠ ν (p.coeff j * f ^ j) := fun e => by
    obtain ⟨c, hc⟩ := h.exists_eq_of_mem (p.coeff i / p.coeff j).2
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.sub_pos_of_lt hij)
    refine H c ((pow_left_inj₀ zero_le zero_le (Nat.sub_pos_of_lt hij).ne').1 ?_)
    rw [← map_pow, ← map_pow, hc, ← map_pow, pow_sub₀ _ hf hij.le, ← div_eq_mul_inv, IntermediateField.coe_div,
      map_div₀, map_div₀, div_eq_div_iff (by simpa using hj) (by simp [hf]), ← map_mul, e, map_mul, mul_comm]
  obtain ⟨i, hi, hm⟩ := p.support.exists_max_image (fun i => ν (p.coeff i * f ^ i)) (by simpa)
  have := ν.map_sum_eq_of_lt (f := fun i => (p.coeff i * f ^ i : F)) hi fun j hj => by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact (hm j hj.1).lt_of_ne ((Ne.lt_or_gt hj.2).elim (key · hi) fun e => (key e hj.1).symm)
  rw [aeval_def, eval₂_eq_sum] at e
  have := this.symm.trans (congrArg ν e)
  simp [hf, mem_support_iff.1 hi] at this

theorem exists_smul_eq_one (h : IsGauss K ν x) {f : F} (hf : f ≠ 0) : ∃ c : K, ν (c • f) = 1 :=
  (h.exists_eq f⁻¹).imp fun c hc => by simp [Algebra.smul_def, hc, hf]

open scoped algebraAdjoinAdjoin in
theorem exists_nearest (h : IsGauss K ν x) (f : F) :
    ∃ a : K, ∀ b : K, ν (f - algebraMap K F a) ≤ ν (f - algebraMap K F b) := by
  by_contra! H
  have hf : Transcendental K f := transcendental_iff_notMem_range.2 fun ⟨a, ha⟩ => by simpa [ha] using H a
  have key (p : K[X]) (hp : p ≠ 0) : ∃ c, ν (algebraMap K F c - aeval f p) < ν (aeval f p) := by
    induction p using linear_induction with
    | const a => exact ⟨a, by simpa [zero_lt_iff] using hp⟩
    | linear a p ih =>
      obtain ⟨c, hc⟩ := ih (right_ne_zero_of_mul hp)
      obtain ⟨b, hb⟩ := H a
      refine ⟨(b - a) * c, ?_⟩
      simp only [map_mul, map_sub, aeval_X, aeval_C]
      rw [show ∀ a b c p : F, (b - a) * c - (f - a) * p = (f - a) * (c - p) - (f - b) * c by intros; ring]
      refine ν.map_sub_lt ?_ ?_ <;> rw [map_mul]
      · exact mul_lt_mul_of_pos_left hc (zero_le.trans_lt hb)
      · rw [ν.map_eq_of_sub_lt hc]; exact mul_lt_mul_of_pos_right hb (zero_le.trans_lt hc)
  have := IsFunctionField.finiteDimensional_adjoin hf
  obtain ⟨p, hp, e⟩ := (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K {f}) K⟮f⟯ F).2
    (Algebra.IsAlgebraic.isAlgebraic x)
  have (i) (hi : i ∈ p.support) : ∃ c, ν (algebraMap K F c - p.coeff i) < ν (p.coeff i) := by
    obtain ⟨q, hq⟩ := Algebra.adjoin_eq_exists_aeval K f (p.coeff i)
    exact hq ▸ key q fun e => mem_support_iff.1 hi (Subtype.ext (by simp [← hq, e]))
  choose! c hc using this
  set q : K[X] := ∑ i ∈ p.support, monomial i (c i)
  have hlt (i) (hi : i ∈ p.support) : ν ((algebraMap K F (c i) - p.coeff i) * x ^ i) < ν (aeval x q) := by
    rw [map_mul, map_pow, h.eq_one, one_pow, mul_one]
    refine (hc i hi).trans_le (le_trans ?_ (h.coeff_le q i))
    simp [q, coeff_monomial, mem_support_iff.1 hi, ν.map_eq_of_sub_lt (hc i hi)]
  obtain ⟨i, hi⟩ := support_nonempty.2 hp
  refine (ν.map_sum_lt (hlt i hi).ne_zero hlt).ne (congrArg ν ?_)
  rw [aeval_def, eval₂_eq_sum] at e
  simpa [q, sub_mul, Polynomial.sum] using e

omit [IsFunctionField K F] in
theorem derivation_le_of_mem (h : IsGauss K ν x) {D : Derivation K F F} (hD : D x = 1) {f : F} (hf : f ∈ K⟮x⟯) :
    ν (D f) ≤ ν f := by
  have mul {a b : F} (ha : ν (D a) ≤ ν a) (hb : ν (D b) ≤ ν b) : ν (D (a * b)) ≤ ν (a * b) := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
    refine ν.map_add_le ?_ ?_ <;> simp only [map_mul] <;> gcongr
  have (p : K[X]) : ν (D (aeval x p)) ≤ ν (aeval x p) := by
    induction p using linear_induction with
    | const a => simp
    | linear a p ih => rw [map_mul]; exact mul (by simpa [hD] using h.one_le a) ih
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K f).1 hf
  rw [div_eq_mul_inv]
  refine mul (this p) ?_
  rw [D.leibniz_inv, smul_eq_mul, map_mul, ν.map_neg, map_pow, sq, mul_assoc, map_inv₀]
  exact mul_le_of_le_one_right' (inv_mul_le_one_of_le₀ (this q) zero_le)

variable [CharZero K]

omit [IsAlgClosed K] [IsFunctionField K F] in
variable (K F) in
private theorem exists_galoisClosure (B : Type) [Field B] [Algebra K B] [Algebra B F] [IsScalarTower K B F]
    [FiniteDimensional B F] : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra B E)
      (_ : IsScalarTower K B E) (_ : F →ₐ[B] E), FiniteDimensional B E ∧ IsGalois B E := by
  have := Algebra.charZero_of_charZero K B
  let N := normalClosure B F (AlgebraicClosure B)
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    (normalClosure.algHomEquiv B F _).symm IsAlgClosed.lift, inferInstance, {}⟩

theorem derivative_le (h : IsGauss K ν x) (hν : ∀ m : ℕ, m ≠ 0 → ν m = 1) (f : F) :
    ν (derivative K x f) ≤ ν f := by
  have := IsFunctionField.finiteDimensional_adjoin h.transcendental
  obtain ⟨E, _, _, _, _, φ, _, _⟩ := exists_galoisClosure K F K⟮x⟯
  have := IsFunctionField.of_isAlgebraic K K⟮x⟯ F
  have := IsFunctionField.of_finite K K⟮x⟯ E
  have := Algebra.charZero_of_charZero K E
  let ψ := φ.restrictScalars K
  obtain ⟨A, hA⟩ := exists_valuation_extension ν (ψ : F →+* E)
  have le {a b : F} : A.valuation (ψ a) ≤ A.valuation (ψ b) ↔ ν a ≤ ν b := hA a b
  have h' : IsGauss K A.valuation (ψ x) := .of_le (hA.le_one_iff_le_one.2 h.eq_one.le) fun a => by
    simpa using hA.one_le_iff_one_le.2 (h.one_le a)
  rw [← le, map_derivative]
  refine valuation_derivation_le (B := K⟮x⟯) _ (fun b => ?_)
    (fun m hm => by simpa using hA.eq_one_iff_eq_one.2 (hν m hm)) (fun f => ?_) _
  · rw [show algebraMap K⟮x⟯ E b = ψ b from (φ.commutes b).symm, ← map_derivative, le]
    exact h.derivation_le_of_mem (derivative_self h.transcendental) b.2
  · obtain ⟨c, hc⟩ := h'.exists_eq f
    exact ⟨algebraMap K _ c, by rwa [← IsScalarTower.algebraMap_apply]⟩

theorem exists_sub_le_derivative (h : IsGauss K ν x) (hν : ∀ m : ℕ, m ≠ 0 → ν m = 1) (f : F) :
    ∃ a : K, ν (f - algebraMap K F a) ≤ ν (derivative K x f) := by
  obtain ⟨a, ha⟩ := h.exists_nearest f
  refine ⟨a, ?_⟩
  rcases eq_or_ne (f - algebraMap K F a) 0 with e | e
  · simp [e]
  obtain ⟨c, hc⟩ := h.exists_smul_eq_one e
  have h₀ : c ≠ 0 := by rintro rfl; simp at hc
  have hy : IsGauss K ν (c • (f - algebraMap K F a)) := .of_le hc.le fun b => by
    obtain ⟨b, rfl⟩ : c ∣ b := h₀.isUnit.dvd
    rw [← hc, Algebra.smul_def, map_mul (algebraMap K F), ← mul_sub, map_mul, map_mul, sub_sub, ← map_add]
    exact mul_le_mul' le_rfl (ha _)
  have := congrArg ν ((derivative_mul_derivative h.transcendental _ _).trans (derivative_self hy.transcendental))
  rw [map_mul, map_one] at this
  have := (hc.trans this.symm).trans_le (mul_le_of_le_one_right' ((hy.derivative_le hν x).trans h.eq_one.le))
  rw [Derivation.map_smul, map_sub, Derivation.map_algebraMap, sub_zero] at this
  simpa [Algebra.smul_def, zero_lt_iff, h₀] using this

end IsGauss
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
