import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace V

open B Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsRegularFunctionAtZero (x a : F) : Prop :=
  ∃ p q : Polynomial k, q.eval 0 ≠ 0 ∧ Polynomial.aeval x q * a = Polynomial.aeval x p

variable {x : F}

theorem isRegularFunctionAtZero_const (c : k) : IsRegularFunctionAtZero (k := k) x (algebraMap k F c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem isRegularFunctionAtZero_x : IsRegularFunctionAtZero (k := k) x x := ⟨X, 1, by simp, by simp⟩

theorem isRegularFunctionAtZero_add {a b : F} (ha : IsRegularFunctionAtZero (k := k) x a)
    (hb : IsRegularFunctionAtZero (k := k) x b) : IsRegularFunctionAtZero (k := k) x (a + b) := by
  obtain ⟨p, q, hq, h⟩ := ha
  obtain ⟨p', q', hq', h'⟩ := hb
  refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_⟩
  simp only [map_mul, map_add]
  rw [← h, ← h']; ring

theorem isRegularFunctionAtZero_mul {a b : F} (ha : IsRegularFunctionAtZero (k := k) x a)
    (hb : IsRegularFunctionAtZero (k := k) x b) : IsRegularFunctionAtZero (k := k) x (a * b) := by
  obtain ⟨p, q, hq, h⟩ := ha
  obtain ⟨p', q', hq', h'⟩ := hb
  refine ⟨p * p', q * q', by simp [hq, hq'], ?_⟩
  simp only [map_mul]
  rw [← h, ← h']; ring

theorem isRegularFunctionAtZero_neg {a : F} (ha : IsRegularFunctionAtZero (k := k) x a) :
    IsRegularFunctionAtZero (k := k) x (-a) := by
  obtain ⟨p, q, hq, h⟩ := ha
  exact ⟨-p, q, hq, by rw [map_neg, ← h]; ring⟩

theorem isRegularFunctionAtZero_sub {a b : F} (ha : IsRegularFunctionAtZero (k := k) x a)
    (hb : IsRegularFunctionAtZero (k := k) x b) : IsRegularFunctionAtZero (k := k) x (a - b) := by
  rw [sub_eq_add_neg]; exact isRegularFunctionAtZero_add ha (isRegularFunctionAtZero_neg hb)

theorem isRegularFunctionAtZero_sum {ι : Type} (s : Finset ι) (a : ι → F)
    (ha : ∀ i ∈ s, IsRegularFunctionAtZero (k := k) x (a i)) : IsRegularFunctionAtZero (k := k) x (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularFunctionAtZero_const (x := x) (0 : k)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isRegularFunctionAtZero_add (ha i (Finset.mem_insert_self _ _))
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem isRegularFunctionAtZero_aeval (p : k[X]) : IsRegularFunctionAtZero (k := k) x (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

noncomputable def RegularValueAtZero (x a : F) : k := by
  classical
  exact if h : IsRegularFunctionAtZero (k := k) x a then (Classical.choose h).eval 0 /
    (Classical.choose (Classical.choose_spec h)).eval 0 else 0

theorem regularValueAtZero_eq (hx : Transcendental k x) {a : F} {p q : k[X]} (hq : q.eval 0 ≠ 0)
    (h : aeval x q * a = aeval x p) : RegularValueAtZero (k := k) x a = p.eval 0 / q.eval 0 := by
  classical
  have hL : IsRegularFunctionAtZero (k := k) x a := ⟨p, q, hq, h⟩
  unfold RegularValueAtZero
  rw [dif_pos hL]
  obtain ⟨hq', h'⟩ := Classical.choose_spec (Classical.choose_spec hL)
  set p' := Classical.choose hL
  set q' := Classical.choose (Classical.choose_spec hL)
  have hpq : q * p' = q' * p := by
    apply (transcendental_iff_injective.1 hx)
    rw [map_mul, map_mul, ← h, ← h']; ring
  have := congrArg (eval 0) hpq
  simp only [eval_mul] at this
  rw [div_eq_div_iff hq' hq]
  linear_combination this

theorem regularValueAtZero_add (hx : Transcendental k x) {a b : F} (ha : IsRegularFunctionAtZero (k := k) x a)
    (hb : IsRegularFunctionAtZero (k := k) x b) :
    RegularValueAtZero (k := k) x (a + b) = RegularValueAtZero (k := k) x a + RegularValueAtZero (k := k) x b := by
  obtain ⟨p, q, hq, h⟩ := ha
  obtain ⟨p', q', hq', h'⟩ := hb
  rw [regularValueAtZero_eq hx hq h, regularValueAtZero_eq hx hq' h',
    regularValueAtZero_eq hx (p := p * q' + p' * q) (q := q * q') (by simp [hq, hq'])
      (by simp only [map_mul, map_add]; rw [← h, ← h']; ring)]
  simp only [eval_add, eval_mul]
  field_simp

theorem regularValueAtZero_mul (hx : Transcendental k x) {a b : F} (ha : IsRegularFunctionAtZero (k := k) x a)
    (hb : IsRegularFunctionAtZero (k := k) x b) :
    RegularValueAtZero (k := k) x (a * b) = RegularValueAtZero (k := k) x a * RegularValueAtZero (k := k) x b := by
  obtain ⟨p, q, hq, h⟩ := ha
  obtain ⟨p', q', hq', h'⟩ := hb
  rw [regularValueAtZero_eq hx hq h, regularValueAtZero_eq hx hq' h',
    regularValueAtZero_eq hx (p := p * p') (q := q * q') (by simp [hq, hq'])
      (by simp only [map_mul]; rw [← h, ← h']; ring)]
  simp only [eval_mul]
  field_simp

theorem regularValueAtZero_const (hx : Transcendental k x) (c : k) :
    RegularValueAtZero (k := k) x (algebraMap k F c) = c := by
  rw [regularValueAtZero_eq hx (p := C c) (q := 1) (by simp) (by simp)]; simp

theorem regularValueAtZero_x (hx : Transcendental k x) : RegularValueAtZero (k := k) x x = 0 := by
  rw [regularValueAtZero_eq hx (p := X) (q := 1) (by simp) (by simp)]; simp

theorem regularAtZero_value_x_mul (hx : Transcendental k x) {b : F} (hb : IsRegularFunctionAtZero (k := k) x b) :
    RegularValueAtZero (k := k) x (x * b) = 0 := by
  rw [regularValueAtZero_mul hx isRegularFunctionAtZero_x hb, regularValueAtZero_x hx, zero_mul]

theorem regularValueAtZero_sum (hx : Transcendental k x) {ι : Type} (s : Finset ι) (a : ι → F)
    (ha : ∀ i ∈ s, IsRegularFunctionAtZero (k := k) x (a i)) :
    RegularValueAtZero (k := k) x (∑ i ∈ s, a i) = ∑ i ∈ s, RegularValueAtZero (k := k) x (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regularValueAtZero_const (F := F) hx (0 : k)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      regularValueAtZero_add hx (ha i (Finset.mem_insert_self _ _))
        (isRegularFunctionAtZero_sum s a fun j hj => ha j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]

theorem isRegularFunctionAtZero_sub_value_eq_mul (hx : Transcendental k x) {a : F} (ha : IsRegularFunctionAtZero (k := k) x a) :
    IsRegularFunctionAtZero (k := k) x ((a - algebraMap k F (RegularValueAtZero (k := k) x a)) / x) := by
  obtain ⟨p, q, hq, h⟩ := ha
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  rw [regularValueAtZero_eq hx hq h]
  set e := p.eval 0 / q.eval 0
  have hdvd : X ∣ p - C e * q := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
    show eval 0 p - eval 0 p / eval 0 q * eval 0 q = 0
    rw [div_mul_cancel₀ _ hq, sub_self]
  obtain ⟨p1, hp1⟩ := hdvd
  refine ⟨p1, q, hq, ?_⟩
  have h2 := congrArg (aeval x) hp1
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h2
  field_simp
  rw [mul_sub, h, mul_comm, ← h2]

theorem regular_at_place_of_isRegularFunctionAtZero {V : HPlace k F} (hV : V.1.valuation x < 1) {a : F}
    (ha : IsRegularFunctionAtZero (k := k) x a) : a ∈ V.1 := by
  obtain ⟨p, q, hq, h⟩ := ha
  have hxV : x ∈ V.1 := (V.1.valuation_le_one_iff x).1 hV.le
  have polarization_condition : ∀ f : k[X], aeval x f ∈ V.1 := by
    intro f
    induction f using Polynomial.induction_on with
    | C c => simpa using V.2.1 c
    | add f g hf hg => rw [map_add]; exact V.1.add_mem _ _ hf hg
    | monomial n c _ => rw [map_mul, map_pow, aeval_C, aeval_X]
                        exact V.1.mul_mem _ _ (V.2.1 c) (V.1.pow_mem hxV _)
  have hdvd : X ∣ q - C (q.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨q1, hq1⟩ := hdvd
  have hqx : aeval x q = algebraMap k F (q.eval 0) + x * aeval x q1 := by
    have := congrArg (aeval x) hq1
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    rw [← this]; ring
  have hv1 : V.1.valuation (aeval x q) = 1 := by
    rw [hqx, Valuation.map_add_eq_of_lt_left, CPDeg1_vconst V hq]
    rw [CPDeg1_vconst V hq, map_mul]
    exact mul_lt_one_of_lt_of_le hV ((V.1.valuation_le_one_iff _).2 (polarization_condition q1))
  have hq0 : aeval x q ≠ 0 := by intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1
  have : a = (aeval x q)⁻¹ * aeval x p := by rw [← h]; field_simp
  rw [this]
  refine V.1.mul_mem _ _ ?_ (polarization_condition p)
  rw [← V.1.valuation_le_one_iff, map_inv₀, hv1, inv_one]

end

end V
end PadicSections
