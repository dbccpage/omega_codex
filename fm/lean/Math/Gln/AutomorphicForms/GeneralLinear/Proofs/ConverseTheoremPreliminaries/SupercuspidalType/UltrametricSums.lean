import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeCharacterMultiplicative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] (hB : AdeleComponentProperties k) (v : Pl k)
include hB

theorem ev_add' (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  refine hB.ext _ _ ?_ fun w => ?_
  · rw [map_add, (hB.ev v _).1, (hB.ev v _).1, (hB.ev v _).1, add_zero]
  · by_cases h : w = v
    · subst h; rw [map_add, (hB.ev w _).2.1, (hB.ev w _).2.1, (hB.ev w _).2.1]
    · rw [map_add, (hB.ev v _).2.2 w h, (hB.ev v _).2.2 w h, (hB.ev v _).2.2 w h, add_zero]

theorem um (x y : v.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((hB.nrm v x).2.2 y).2

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → v.adicCompletion k) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (um hB v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sum_lt {ι : Type*} (s : Finset ι) (f : ι → v.adicCompletion k) (r : ℝ) (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (um hB v _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem disc {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {z : v.adicCompletion k} (hz : ‖z‖ < 1) :
    ‖z‖ ≤ ‖ϖ.val‖ := by
  by_cases h0 : z = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have h1 : Valued.v z < 1 := by
    have e := ((hB.nrm v (1 : v.adicCompletion k)).2.2 z).1
    have : ¬ (Valued.v (1 : v.adicCompletion k) ≤ Valued.v z) := fun h =>
      absurd (e.2 h) (by rw [norm_one]; exact not_le.2 hz)
    simpa using not_le.1 this
  have hv0 : Valued.v z ≠ 0 := by simpa using h0
  have hl : WithZero.log (Valued.v z) ≤ -1 := by
    have : WithZero.exp (WithZero.log (Valued.v z)) < WithZero.exp 0 := by
      rw [WithZero.exp_log hv0]; simpa using h1
    rw [WithZero.exp_lt_exp] at this; omega
  exact (((hB.nrm v z).2.2 ϖ.val).1).2 (by
    rw [hϖ, ← WithZero.exp_log hv0, WithZero.exp_le_exp]; exact hl)

theorem pi_lt {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) : ‖ϖ.val‖ < 1 := by
  refine lt_of_not_ge fun h => ?_
  rw [← (norm_one : ‖(1 : v.adicCompletion k)‖ = 1)] at h
  have := ((hB.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1.1 h
  rw [hϖ, map_one] at this
  exact absurd this (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)

theorem norm_le_uniformizer_mul_of_lt_zpow {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (δ : (v.adicCompletion k)ˣ) (e : ℤ)
    {z : v.adicCompletion k} (hz : ‖z‖ < ‖δ.val‖ ^ e) : ‖z‖ ≤ ‖ϖ.val‖ * ‖δ.val‖ ^ e := by
  have hd : 0 < ‖δ.val‖ ^ e := zpow_pos (norm_pos_iff.2 δ.ne_zero) e
  have h := disc hB v hϖ (z := z * δ.val ^ (-e)) (by
    rw [norm_mul, norm_zpow, _root_.zpow_neg, ← div_eq_mul_inv, div_lt_one hd]; exact hz)
  rw [norm_mul, norm_zpow, _root_.zpow_neg, ← div_eq_mul_inv, div_le_iff₀ hd] at h
  exact h

omit hB in
theorem psi_small {δ : (v.adicCompletion k)ˣ} (hL : HasAddCharConductorMaximalIdeal v δ) {z : v.adicCompletion k}
    (hz : ‖z‖ < ‖δ.val‖) : psi (ev v z) = 1 := by
  have hd : (δ.val) ≠ 0 := δ.ne_zero
  have := hL.1 (z / δ.val) (by rw [norm_div, div_lt_one (norm_pos_iff.2 hd)]; exact hz)
  have e : δ.val * (z / δ.val) = z := by field_simp
  rwa [e] at this

section
omit hB
variable {v} {δ : (v.adicCompletion k)ˣ} {m : ℕ} {u : v.adicCompletion k} {x : GL (Fin m) (v.adicCompletion k)}

theorem ent_le (h : InJ v δ u x) {a b : Fin m} (hab : a ≠ b) :
    ‖x.val a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by
  have := h.2 a b
  rcases lt_trichotomy a b with hl | he | hg
  · rw [if_pos hl] at this; exact this
  · exact absurd he hab
  · rw [if_neg (not_lt.2 hg.le), if_neg hab] at this; exact this.le

theorem ent_lt (h : InJ v δ u x) {a b : Fin m} (hab : b < a) :
    ‖x.val a b‖ < ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by
  have := h.2 a b
  rw [if_neg (not_lt.2 hab.le), if_neg (ne_of_gt hab)] at this; exact this

theorem dg (h : InJ v δ u x) (a : Fin m) : ‖x.val a a - u‖ < 1 := by
  have := h.2 a a
  rw [if_neg (lt_irrefl a), if_pos rfl] at this; exact this
end

omit hB in
theorem mul_lt_mul_of_lt_of_le_of_pos {p q A B : ℝ} (hp0 : 0 ≤ p) (hp : p < A) (hq : q ≤ B) (hB : 0 < B) : p * q < A * B :=
  (mul_le_mul_of_nonneg_left hq hp0).trans_lt (mul_lt_mul_of_pos_right hp hB)

omit hB in
theorem mul_lt_mul_of_le_of_lt_of_pos {p q A B : ℝ} (hq0 : 0 ≤ q) (hp : p ≤ A) (hq : q < B) (hA : 0 < A) : p * q < A * B :=
  (mul_le_mul_of_nonneg_right hp hq0).trans_lt (mul_lt_mul_of_pos_left hq hA)

end GeneralLinearForms.Proofs₂.TypeCharacterMultiplicative
