import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] {ι : k →+* C} {V : ValuationSubring Ω}
def ReadsValuesAtPlace (ι : k →+* C) (V : ValuationSubring Ω) (φ : V →+* k) : Prop :=
  (∀ x : V, vl ι x.1 V = ι (φ x)) ∧ ∀ c : k, algebraMap k Ω c ∈ V ∧ vl ι (algebraMap k Ω c) V = ι c
theorem exists_readsValuesAtPlace (a : ∃ φ : V →+* k, ∀ x : V, V.valuation (x.1 - algebraMap k Ω (φ x)) < 1 ∧ vl ι x.1 V = ι (φ x))
    (b : ∀ (x : Ω) (c : k), V.valuation (x - algebraMap k Ω c) < 1 → x ∈ V ∧ vl ι x V = ι c) : ∃ φ, ReadsValuesAtPlace ι V φ := by
  obtain ⟨φ, a⟩ := a
  exact ⟨φ, fun x => (a x).2, fun c => b _ c (by simp)⟩
variable {φ : V →+* k} {x y : Ω}
theorem readsValuesAtPlace_add (h : ReadsValuesAtPlace ι V φ) (a : x ∈ V) (b : y ∈ V) : vl ι (x + y) V = vl ι x V + vl ι y V := by
  rw [h.1 ⟨x, a⟩, h.1 ⟨y, b⟩, ← map_add, ← map_add]; exact h.1 (⟨x, a⟩ + ⟨y, b⟩)
theorem readsValuesAtPlace_sub (h : ReadsValuesAtPlace ι V φ) (a : x ∈ V) (b : y ∈ V) : vl ι (x - y) V = vl ι x V - vl ι y V := by
  rw [h.1 ⟨x, a⟩, h.1 ⟨y, b⟩, ← map_sub, ← map_sub]; exact h.1 (⟨x, a⟩ - ⟨y, b⟩)
theorem placeValue_mul_of_readsValuesAtPlace (h : ReadsValuesAtPlace ι V φ) (a : x ∈ V) (b : y ∈ V) : vl ι (x * y) V = vl ι x V * vl ι y V := by
  rw [h.1 ⟨x, a⟩, h.1 ⟨y, b⟩, ← map_mul, ← map_mul]; exact h.1 (⟨x, a⟩ * ⟨y, b⟩)
theorem placeValue_pow_of_readsValuesAtPlace (h : ReadsValuesAtPlace ι V φ) (a : x ∈ V) (n : ℕ) : vl ι (x ^ n) V = vl ι x V ^ n := by
  rw [h.1 ⟨x, a⟩, ← map_pow, ← map_pow]; exact h.1 (⟨x, a⟩ ^ n)
theorem readsValuesAtPlace_zero (h : ReadsValuesAtPlace ι V φ) : vl ι (0 : Ω) V = 0 := by simpa using (h.2 0).2
theorem placeValue_one_of_readsValuesAtPlace (h : ReadsValuesAtPlace ι V φ) : vl ι (1 : Ω) V = 1 := by simpa using (h.2 1).2
theorem readsValuesAtPlace_neg_one (h : ReadsValuesAtPlace ι V φ) : vl ι (-1 : Ω) V = -1 := by simpa using (h.2 (-1)).2
theorem readsValuesAtPlace_sum (h : ReadsValuesAtPlace ι V φ) {J : Type} (s : Finset J) {f : J → Ω} (a : ∀ j ∈ s, f j ∈ V) : vl ι (∑ j ∈ s, f j) V = ∑ j ∈ s, vl ι (f j) V := by
  induction s using Finset.induction_on with
  | empty => simpa using readsValuesAtPlace_zero h
  | insert j s n ih =>
    simp only [Finset.sum_insert n]
    rw [readsValuesAtPlace_add h (a j (by simp)) (sum_mem fun i m => a i (by simp [m])), ih fun i m => a i (by simp [m])]
theorem readsValuesAtPlace_aeval (h : ReadsValuesAtPlace ι V φ) (a : x ∈ V) (p : k[X]) : aeval x p ∈ V ∧ vl ι (aeval x p) V = (p.map ι).eval (vl ι x V) := by
  induction p using Polynomial.induction_on' with
  | add p q u v => exact ⟨by rw [map_add]; exact add_mem u.1 v.1, by rw [map_add, readsValuesAtPlace_add h u.1 v.1, u.2, v.2, Polynomial.map_add, eval_add]⟩
  | monomial n c =>
    rw [aeval_monomial]
    exact ⟨mul_mem (h.2 c).1 (pow_mem a n), by rw [placeValue_mul_of_readsValuesAtPlace h (h.2 c).1 (pow_mem a n), (h.2 c).2, placeValue_pow_of_readsValuesAtPlace h a]; simp⟩
end
end ProPGrothendieck.SurfaceActionLimitTower.A
