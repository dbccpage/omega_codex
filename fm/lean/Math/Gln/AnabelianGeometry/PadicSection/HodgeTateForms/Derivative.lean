import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.Basic.Genus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} {z : ValuationSubring X.Ω} {t u f g : X.Ω}

open Classical in
def derivation (t : X.Ω) : Derivation X.k X.Ω X.Ω :=
  if h : ∃ d : Derivation X.k X.Ω X.Ω, d t = 1 then h.choose else 0

theorem derivation_self (ht : Transcendental X.k t) : derivation t t = 1 := by
  have := X.isCurve.isAlgebraic_adjoin ht
  obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential ht
  have h : ∃ d : Derivation X.k X.Ω X.Ω, d t = 1 :=
    ⟨e.symm.toLinearMap.compDer (KaehlerDifferential.D _ _), e.symm_apply_eq.2 he.symm⟩
  simpa only [derivation, h, dite_true] using h.choose_spec

theorem eq_derivation_mul (ht : Transcendental X.k t) (d : Derivation X.k X.Ω X.Ω) (f : X.Ω) :
    d f = derivation t f * d t := by
  have := X.isCurve.isAlgebraic_adjoin ht
  obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential ht
  obtain ⟨a, ha⟩ := e.surjective (KaehlerDifferential.D _ _ f)
  rw [← mul_one a, ← smul_eq_mul, map_smul, he] at ha
  have h (d : Derivation X.k X.Ω X.Ω) : a * d t = d f := by
    simpa using congrArg d.liftKaehlerDifferential ha
  rw [← h, ← h, derivation_self ht, mul_one]

private theorem eq_zero_of_isAlgebraic (d : Derivation X.k X.Ω X.Ω) (hf : IsAlgebraic X.k f) :
    d f = 0 := by
  have h := d.map_aeval (minpoly X.k f) f
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at h
  exact h.resolve_left
    ((minpoly.irreducible hf.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))

theorem derivation_of_isAlgebraic (t : X.Ω) (hf : IsAlgebraic X.k f) : derivation t f = 0 :=
  eq_zero_of_isAlgebraic _ hf

theorem derivation_coe_constants (t : X.Ω) (a : X.constants) : derivation t a = 0 :=
  derivation_of_isAlgebraic t (mem_algebraicClosure_iff.1 a.2)

theorem derivation_chain (ht : Transcendental X.k t) (u f : X.Ω) :
    derivation u f = derivation t f * derivation u t :=
  eq_derivation_mul ht _ f

theorem apply_derivation (σ : X.Galois) (t f : X.Ω) :
    σ (derivation t f) = derivation (σ t) (σ f) := by
  by_cases ht : IsAlgebraic X.k t
  · simp [derivation, eq_zero_of_isAlgebraic _ ht,
      eq_zero_of_isAlgebraic _ ((isAlgebraic_apply_iff σ).2 ht)]
  let d : Derivation X.k X.Ω X.Ω := .mk' ((σ.symm.restrictScalars X.k).toLinearMap ∘ₗ
    (derivation (σ t)).toLinearMap ∘ₗ (σ.restrictScalars X.k).toLinearMap) (by simp)
  have h : σ.symm (derivation (σ t) (σ f)) = derivation t f * σ.symm (derivation (σ t) (σ t)) :=
    eq_derivation_mul ht d f
  rw [derivation_self (mt (isAlgebraic_apply_iff σ).1 ht), map_one, mul_one] at h
  rw [← h, σ.apply_symm_apply]

theorem derivation_mem (ht : t ∈ Z) (hf : f ∈ Z) : derivation t f ∈ Z := by
  rw [mem_iff_forall_fixed] at *
  intro σ hσ
  rw [apply_derivation, ht σ hσ, hf σ hσ]

def logDerivative (t f : X.Ω) : X.Ω := derivation t f / f

theorem logDerivative_mul (t : X.Ω) (hf : f ≠ 0) (hg : g ≠ 0) :
    logDerivative t (f * g) = logDerivative t f + logDerivative t g := by
  simp only [logDerivative, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem logDerivative_div (t : X.Ω) (hf : f ≠ 0) (hg : g ≠ 0) :
    logDerivative t (f / g) = logDerivative t f - logDerivative t g := by
  rw [eq_sub_iff_add_eq, ← logDerivative_mul t (div_ne_zero hf hg) hg, div_mul_cancel₀ _ hg]

theorem logDerivative_pow (t f : X.Ω) (n : ℕ) :
    logDerivative t (f ^ n) = n * logDerivative t f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [logDerivative]
  induction n with
  | zero => simp [logDerivative]
  | succ n ih =>
    rw [pow_succ, logDerivative_mul t (pow_ne_zero n hf) hf, ih, Nat.cast_succ, add_one_mul]

theorem logDerivative_mem {n : ℕ} (ht : t ∈ Z) (hn : n ≠ 0) (hf : f ^ n ∈ Z) :
    logDerivative t f ∈ Z := by
  have h : logDerivative t (f ^ n) / n ∈ Z :=
    div_mem (div_mem (derivation_mem ht hf) hf) (natCast_mem Z n)
  rwa [logDerivative_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)] at h

def germs (z : ValuationSubring X.Ω) : Subring X.Ω := X.universalCover.toSubring ⊓ z.toSubring

theorem mem_germs : f ∈ germs z ↔ f ∈ X.universalCover ∧ f ∈ z := Iff.rfl

theorem constant_mem_germs (hz : IsPlace X.k z) (a : X.constants) : (a : X.Ω) ∈ germs z :=
  have ha := mem_algebraicClosure_iff.1 a.2
  ⟨X.geometric_le_universalCover (mem_geometric_of_isAlgebraic ha), hz.mem_of_isAlgebraic ha⟩

open Classical in
def value (z : ValuationSubring X.Ω) (f : X.Ω) : X.constants :=
  if h : ∃ a : X.constants, f - a ∈ z.nonunits then h.choose else 0

theorem value_eq (hz : IsPlace X.k z) {a : X.constants} (h : f - a ∈ z.nonunits) :
    value z f = a := by
  have h' : ∃ a : X.constants, f - a ∈ z.nonunits := ⟨a, h⟩
  simp only [value, h', dite_true]
  exact Subtype.ext (value_unique hz (mem_algebraicClosure_iff.1 h'.choose.2)
    (mem_algebraicClosure_iff.1 a.2) h'.choose_spec h)

theorem sub_value_mem (hz : IsPlace X.k z) (hf : f ∈ z) : f - value z f ∈ z.nonunits := by
  obtain ⟨a, ha, h⟩ := exists_value hz hf
  rwa [value_eq hz (a := ⟨a, mem_algebraicClosure_iff.2 ha⟩) h]

theorem value_of_notMem (hz : IsPlace X.k z) (hf : f ∉ z) : value z f = 0 := by
  have h : ¬ ∃ a : X.constants, f - a ∈ z.nonunits := fun ⟨a, ha⟩ =>
    hf (sub_add_cancel f a ▸ z.add_mem _ _ (z.nonunits_subset ha) (constant_mem_germs hz a).2)
  simp only [value, h, dite_false]

theorem value_add (hz : IsPlace X.k z) (hf : f ∈ z) (hg : g ∈ z) :
    value z (f + g) = value z f + value z g := by
  refine value_eq hz ?_
  rw [IntermediateField.coe_add, add_sub_add_comm]
  exact add_mem (sub_value_mem hz hf) (sub_value_mem hz hg)

theorem value_mul (hz : IsPlace X.k z) (hf : f ∈ z) (hg : g ∈ z) :
    value z (f * g) = value z f * value z g := by
  have h {a b : X.Ω} (ha : a ∈ z) (hb : b ∈ z.nonunits) : a * b ∈ z.nonunits := by
    rw [z.mem_nonunits_iff, map_mul]
    exact (mul_le_of_le_one_left' ((z.valuation_le_one_iff a).2 ha)).trans_lt hb
  refine value_eq hz ?_
  convert add_mem (h hf (sub_value_mem hz hg))
    (h (constant_mem_germs hz (value z g)).2 (sub_value_mem hz hf)) using 1
  push_cast
  ring

theorem value_apply (hz : IsPlace X.k z) {σ : X.Galois} (hσ : σ • z = z) (f : X.Ω) :
    value z (σ f) = X.restrictConstants σ (value z f) := by
  by_cases hf : f ∈ z
  · refine value_eq hz ?_
    rw [coe_restrictConstants, ← map_sub, z.mem_nonunits_iff, valuation_apply_of_smul_eq hσ]
    exact sub_value_mem hz hf
  · rw [value_of_notMem hz hf, value_of_notMem hz (mt (smul_eq_iff_forall.1 hσ f).1 hf), map_zero]

theorem exists_value_mem (hz : IsPlace X.k z) (Z : X.Cover) [FiniteDimensional X.F Z] :
    ∃ K : IntermediateField X.k X.constants, FiniteDimensional X.k K ∧ ∀ f ∈ Z, value z f ∈ K := by
  obtain ⟨K, hK, _, hle, hr, -⟩ := exists_residue_cover Z hz
  obtain ⟨k', rfl⟩ := exists_baseChange_eq hK
  refine ⟨k', .of_finrank_pos (finrank_baseChange k' ▸ Module.finrank_pos), fun f hf => ?_⟩
  by_cases hfz : f ∈ z
  · obtain ⟨a, haZ, ha, h⟩ := hr.value f (le_sup_left (a := Z) hf) hfz
    rw [value_eq hz (a := ⟨a, mem_algebraicClosure_iff.2 ha⟩) h, ← coe_mem_baseChange,
      ← sup_eq_right.2 hle, ← sup_inf_normal hK]
    exact ⟨haZ, mem_geometric_of_isAlgebraic ha⟩
  · rw [value_of_notMem hz hfz]
    exact zero_mem _

section Approximation
open Polynomial (aeval derivative)
variable {k L : Type} [Field k] [Field L] [Algebra k L] {A : Subalgebra k L} {w : ValuationSubring L}

private theorem exists_simple_root [CharZero L] {x : L} (hx : IsAlgebraic A x) :
    ∃ P : Polynomial A, aeval x P = 0 ∧ aeval x (derivative P) ≠ 0 := by
  obtain ⟨P, ⟨h₀, hP⟩, hmin⟩ := Polynomial.degree_lt_wf.has_min
    {P : Polynomial A | P ≠ 0 ∧ aeval x P = 0} hx
  refine ⟨P, hP, fun h => hmin _ ⟨fun h' => h₀ ?_, h⟩ (Polynomial.degree_derivative_lt h₀)⟩
  rw [Polynomial.eq_C_of_derivative_eq_zero h'] at hP ⊢
  simpa using hP

private theorem valuation_aeval_sub_le (hA : ∀ a ∈ A, a ∈ w) (P : Polynomial A) {x y : L} (hx : x ∈ w)
    (hy : y ∈ w) : w.valuation (aeval x P - aeval y P) ≤ w.valuation (x - y) := by
  let φ : A →+* w := (algebraMap A L).codRestrict w fun a => hA _ a.2
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub ⟨x, hx⟩ ⟨y, hy⟩ (P.map φ)
  have h := congrArg w.subtype hc
  simp only [map_sub, Polynomial.eval_map, Polynomial.hom_eval₂] at h
  exact (w.valuation_le_iff _ _).2 ⟨c, (mul_comm _ _).trans h.symm⟩

private theorem mem_of_approximation [CharZero L] (d : Derivation k L L) (hA : ∀ a ∈ A, a ∈ w)
    (hd : ∀ a ∈ A, d a ∈ A) {π x : L} (hπ₀ : π ≠ 0) (hπ : π ∈ w)
    (hb : ∀ a ∈ A, w.valuation (π * d a) ≤ w.valuation a) (hx : x ∈ w) (halg : IsAlgebraic A x)
    (h : ∀ ε ≠ 0, ∃ q ∈ A, w.valuation (x - q) ≤ w.valuation ε) : d x ∈ w := by
  have chain (P : Polynomial A) :
      ∃ Q : Polynomial A, ∀ y : L, d (aeval y P) = aeval y Q + aeval y (derivative P) * d y := by
    induction P using Polynomial.induction_on' with
    | add P P' hP hP' =>
      obtain ⟨Q, hQ⟩ := hP
      obtain ⟨Q', hQ'⟩ := hP'
      exact ⟨Q + Q', fun y => by simp only [map_add, hQ, hQ']; ring⟩
    | monomial n a =>
      refine ⟨.monomial n ⟨_, hd _ a.2⟩, fun y => ?_⟩
      simp [Polynomial.derivative_monomial]
      ring
  obtain ⟨P, hP, hP'⟩ := exists_simple_root halg
  obtain ⟨Q, hQ⟩ := chain P
  obtain ⟨q, hq, hxq⟩ := h _ (mul_ne_zero hπ₀ hP')
  have hdq := hA _ (hd q hq)
  have close (R : Polynomial A) {c : L} (hc : c ∈ w) :
      w.valuation (c * (aeval q R - aeval x R)) ≤ w.valuation (π * aeval x (derivative P)) := by
    rw [map_mul, Valuation.map_sub_swap]
    exact mul_le_of_le_one_of_le ((w.valuation_le_one_iff c).2 hc)
      ((valuation_aeval_sub_le hA R hx (hA q hq)).trans hxq)
  have hPq : aeval q P ∈ A := by
    rw [show q = algebraMap A L ⟨q, hq⟩ from rfl, Polynomial.aeval_algebraMap_apply]
    exact Subtype.prop _
  have key := w.valuation.map_sub_le
    (w.valuation.map_add_le (close Q hπ) (close (derivative P) (mul_mem hπ hdq)))
    ((hb _ hPq).trans (by simpa only [hP, sub_zero, one_mul] using close P (one_mem w)))
  obtain ⟨c, hc⟩ := (w.valuation_le_iff _ _).1 key
  have hx' := hQ x
  rw [hP, map_zero] at hx'
  have e : d x = c + d q := mul_left_cancel₀ (mul_ne_zero hπ₀ hP') (by
    linear_combination π * hQ q - π * hx' - hc)
  exact e ▸ add_mem c.2 hdq

end Approximation

structure IsParameter (z : ValuationSubring X.Ω) (t : X.Ω) : Prop where
  isPlace : IsPlace X.k z
  mem : t ∈ X.universalCover
  hasOrder : X.HasOrder z t 1

namespace IsParameter
open Polynomial (aeval derivative)
variable (ht : IsParameter z t)
include ht

theorem ne_zero : t ≠ 0 := ht.hasOrder.ne_zero ht.isPlace

theorem mem_nonunits : t ∈ z.nonunits := (ht.hasOrder.mem_nonunits_iff ht.isPlace).2 one_pos

theorem transcendental : Transcendental X.k t := fun h =>
  ht.ne_zero (eq_zero_of_mem_nonunits ht.isPlace h ht.mem_nonunits)

theorem mem_germs : t ∈ germs z := ⟨ht.mem, z.nonunits_subset ht.mem_nonunits⟩

theorem div_constant {r : X.constants} (hr : r ≠ 0) : IsParameter z (t / r) :=
  ⟨ht.isPlace, div_mem ht.mem (constant_mem_germs ht.isPlace r).1, ht.hasOrder.div
    (hasOrder_of_isAlgebraic ht.isPlace (mem_algebraicClosure_iff.1 r.2) (by simpa)) ht.isPlace⟩

theorem div_mem_germs (hf : f ∈ X.universalCover) (h : f ∈ z.nonunits) : f / t ∈ germs z := by
  rcases eq_or_ne f 0 with rfl | h₀
  · simp
  obtain ⟨m, hm⟩ := exists_hasOrder ht.isPlace hf h₀
  have := (hm.mem_nonunits_iff ht.isPlace).1 h
  exact ⟨X.universalCover.div_mem hf ht.mem,
    ((hm.div ht.hasOrder ht.isPlace).mem_iff ht.isPlace).2 (by omega)⟩

theorem exists_eq_add_mul (hf : f ∈ germs z) : ∃ a : X.constants, ∃ g ∈ germs z, f = a + t * g :=
  ⟨value z f, _, ht.div_mem_germs (sub_mem hf (constant_mem_germs ht.isPlace _)).1
    (sub_value_mem ht.isPlace hf.2), by rw [mul_div_cancel₀ _ ht.ne_zero, add_sub_cancel]⟩

theorem exists_valuation_pow_lt (hf : f ≠ 0) : ∃ n : ℕ, z.valuation (t ^ n) < z.valuation f := by
  obtain ⟨n, m, hn, h⟩ := exists_hasOrder_pow ht.isPlace hf
  refine ⟨m.toNat + 1, lt_of_pow_lt_pow_left' n ?_⟩
  rw [← map_pow, ← map_pow, ← not_le, h.le_iff ((ht.hasOrder.pow _).pow n) ht.isPlace, not_le]
  exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_left (by omega) (by omega))

private theorem aeval_mem (P : Polynomial X.constants) : aeval t P ∈ z := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ =>
    z.mul_mem _ _ (constant_mem_germs ht.isPlace (P.coeff i)).2 (pow_mem ht.mem_germs i).2

private theorem derivation_aeval (P : Polynomial X.constants) :
    derivation t (aeval t P) = aeval t (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n a =>
    simp [Polynomial.derivative_monomial, derivation_coe_constants,
      derivation_self ht.transcendental, mul_assoc]

private theorem valuation_derivative_le (P : Polynomial X.constants) :
    z.valuation (t * aeval t (derivative P)) ≤ z.valuation (aeval t P) := by
  have small (Q : Polynomial X.constants) : z.valuation (t * aeval t Q) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((z.valuation_le_one_iff _).2 (ht.aeval_mem Q))).trans_lt
      ht.mem_nonunits
  induction P using Polynomial.recOnHorner with
  | M0 => simp
  | MC P a h₀ ha _ =>
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h₀
    have h : z.valuation (algebraMap _ X.Ω a) = 1 :=
      valuation_eq_one_of_isAlgebraic ht.isPlace (mem_algebraicClosure_iff.1 a.2) (by simpa)
    refine (small _).le.trans ?_
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Valuation.map_add_eq_of_lt_right _ (h ▸ small Q), h]
  | MX P _ ih =>
    have h := mul_le_mul' (le_refl (z.valuation t)) (z.valuation.map_add_le ih le_rfl)
    simpa [mul_comm, add_comm] using h

private theorem exists_approximation (hf : f ∈ germs z) (n : ℕ) :
    ∃ P : Polynomial X.constants, z.valuation (f - aeval t P) ≤ z.valuation (t ^ n) := by
  induction n generalizing f with
  | zero => exact ⟨0, by simpa using (z.valuation_le_one_iff f).2 hf.2⟩
  | succ n ih =>
    obtain ⟨a, g, hg, rfl⟩ := ht.exists_eq_add_mul hf
    obtain ⟨P, hP⟩ := ih hg
    exact ⟨.C a + .X * P, by
      simpa [← mul_sub, pow_succ'] using mul_le_mul' (le_refl (z.valuation t)) hP⟩

theorem derivation_mem_germs (hf : f ∈ germs z) : derivation t f ∈ germs z := by
  refine ⟨derivation_mem ht.mem hf.1, mem_of_approximation
    (A := (aeval (R := X.constants) t).range.restrictScalars X.k) _ ?_ ?_ ht.ne_zero ht.mem_germs.2 ?_
    hf.2 ?_ fun ε hε => ?_⟩
  · rintro _ ⟨P, rfl⟩
    exact ht.aeval_mem P
  · rintro _ ⟨P, rfl⟩
    exact ⟨_, (ht.derivation_aeval P).symm⟩
  · rintro _ ⟨P, rfl⟩
    exact ht.derivation_aeval P ▸ ht.valuation_derivative_le P
  · refine (IntermediateField.isAlgebraic_adjoin_iff.1
      ((X.isCurve.isAlgebraic_adjoin ht.transcendental).1 f)).tower_top_of_subalgebra_le ?_
    exact Algebra.adjoin_singleton_le ⟨.X, Polynomial.aeval_X t⟩
  · obtain ⟨n, hn⟩ := ht.exists_valuation_pow_lt hε
    obtain ⟨P, hP⟩ := ht.exists_approximation hf n
    exact ⟨_, ⟨P, rfl⟩, hP.trans hn.le⟩

end IsParameter

end MainClauses.AnabelianReciprocity.PadicSection.Forms
