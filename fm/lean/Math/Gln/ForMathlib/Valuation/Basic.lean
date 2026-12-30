import Gln.ForMathlib.Valuation.Polynomial.Basic

theorem Valuation.exists_ne_zero_forall_le {K Γ ι : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [Finite ι] {c : ι → K} (hc : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, v (c i) ≤ v (c j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, largest⟩ := Finite.exists_max fun i ↦ v (c i)
  exact ⟨j, v.pos_iff.1 ((v.pos_iff.2 hi).trans_le (largest i)), largest⟩

namespace ValuationSubring

variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}

abbrev IsOver (O : ValuationSubring K) (k : Type*) [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O

theorem isOver_top : (⊤ : ValuationSubring K).IsOver k := fun _ => mem_top _

theorem IsOver.of_subalgebra_subset {A : Subalgebra k K} (hA : (A : Set K) ⊆ O) : O.IsOver k :=
  fun a => hA (A.algebraMap_mem a)

def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }

theorem IsOver.comap (hO : O.IsOver k) (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] : (O.comap (algebraMap F K)).IsOver k := fun a => by
  simpa [← IsScalarTower.algebraMap_apply] using hO a

theorem IsOver.valuation_algebraMap {k : Type*} [Field k] [Algebra k K] (hO : O.IsOver k) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  (O.valuation_eq_one_iff _).1 (hc.isUnit.map ((algebraMap k K).codRestrict O hO))

theorem IsOver.trans {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {V : ValuationSubring F} (hV : V.IsOver k) (hO : O.IsOver V) : O.IsOver k := fun a =>
  IsScalarTower.algebraMap_apply k F K a ▸ hO ⟨_, hV a⟩

theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le

end ValuationSubring

namespace FunctionField

open MvPolynomial

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

structure IsDivisorial (O : ValuationSubring K) : Prop where
  isOver : O.IsOver k
  ne_top : O ≠ ⊤
  exists_curve : ∃ F : IntermediateField k K, O.IsOver F ∧ Algebra.trdeg F K ≤ 1

variable {k} in
noncomputable def jacobian {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K)
    (u : σ → K) : K :=
  (Matrix.of fun i j => D j (u i)).det

variable {k} in
noncomputable def logJacobian {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K)
    (u : σ → K) : K :=
  (Matrix.of fun i j => D j (u i) / u i).det

variable {k} in
theorem logJacobian_eq_jacobian_div_prod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : σ → Derivation k K K) (u : σ → K) : logJacobian D u = jacobian D u / ∏ i, u i := by
  simpa [logJacobian, jacobian, div_eq_inv_mul] using
    Matrix.det_mul_column (fun i => (u i)⁻¹) (Matrix.of fun i j => D j (u i))

def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K) (O : ValuationSubring K) :
    Subalgebra R K where
  carrier := {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
  mul_mem' := by
    rintro x y ⟨s, hs, hs', hx⟩ ⟨t, ht, ht', hy⟩
    exact ⟨s * t, mul_mem hs ht, by simp [hs', ht'], by
      simpa only [mul_mul_mul_comm s t] using mul_mem hx hy⟩
  add_mem' := by
    rintro x y ⟨s, hs, hs', hx⟩ ⟨t, ht, ht', hy⟩
    refine ⟨s * t, mul_mem hs ht, by simp [hs', ht'], ?_⟩
    convert add_mem (mul_mem ht hx) (mul_mem hs hy) using 1
    ring
  algebraMap_mem' a := ⟨1, one_mem A, map_one _, by simp⟩

def chart (k : Type*) [CommRing k] [Algebra k K] {ι : Type*} (x : ι → K) (b : ι) :
    Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => x i / x b)

variable {k}

structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  subset : (R : Set K) ⊆ O
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R

def normalization {k : Type*} [CommRing k] [Algebra k K] (A : Subalgebra k K) : Subalgebra k K :=
  (integralClosure A K).restrictScalars k

end FunctionField
