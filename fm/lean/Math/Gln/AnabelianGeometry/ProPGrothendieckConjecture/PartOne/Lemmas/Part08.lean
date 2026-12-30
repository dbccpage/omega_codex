import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open scoped Classical
section
variable {K k E : Type} [Field K] [Field k] [Field E]
theorem valuation_eq_one_iff_mem_and_inv_mem₃ (V : ValuationSubring K) {a : K} (a0 : a ≠ 0) : V.valuation a = 1 ↔ a ∈ V ∧ a⁻¹ ∈ V := by
  rw [le_antisymm_iff, V.valuation_le_one_iff, ← V.valuation_le_one_iff a⁻¹, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0))]
theorem valuation_lt_one_iff_inv_notMem (V : ValuationSubring K) {a : K} (a0 : a ≠ 0) : V.valuation a < 1 ↔ a⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0)), not_le]
theorem valuation_isEquiv_comap_of_mem_iff {e : K →+* E} {U : ValuationSubring K} {V : ValuationSubring E} (h : ∀ z, e z ∈ V ↔ z ∈ U) : U.valuation.IsEquiv (V.valuation.comap e) := by
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem valuation_eq_one_of_le_valuationSubring {A U : ValuationSubring K} (l : A ≤ U) {a : K} (h : A.valuation a = 1) : U.valuation a = 1 := by
  have a0 : a ≠ 0 := fun o => by simp [o] at h
  exact (valuation_eq_one_iff_mem_and_inv_mem₃ U a0).2 (((valuation_eq_one_iff_mem_and_inv_mem₃ A a0).1 h).imp (fun x => l x) fun x => l x)
def absoluteValueValuationSubring₂ (v : AbsoluteValue K ℝ) (h : IsNonarchimedean v) : ValuationSubring K where
  carrier := {a | v a ≤ 1}
  mul_mem' := fun {a c} x y => by
    show v (a * c) ≤ 1
    rw [map_mul]; exact mul_le_one₀ x (v.nonneg _) y
  one_mem' := (map_one v).le
  add_mem' := fun {a c} x y => (h a c).trans (max_le x y)
  zero_mem' := by
    show v 0 ≤ 1
    rw [map_zero]; exact zero_le_one
  neg_mem' := fun {a} x => by
    show v (-a) ≤ 1
    rwa [v.map_neg]
  mem_or_inv_mem' := fun a => by
    show v a ≤ 1 ∨ v a⁻¹ ≤ 1
    rw [map_inv₀]
    exact (le_total (v a) 1).imp_right inv_le_one_of_one_le₀
section
variable {e : K →+* E} {v : AbsoluteValue E ℝ} {U : ValuationSubring K} (hm : ∀ a, a ∈ U ↔ v (e a) ≤ 1)
include hm
theorem valuation_eq_one_iff_abs_eq_one (a : K) : U.valuation a = 1 ↔ v (e a) = 1 := by
  by_cases a0 : a = 0
  · simp [a0]
  rw [valuation_eq_one_iff_mem_and_inv_mem₃ U a0, hm, hm, map_inv₀, map_inv₀, inv_le_one₀ (v.pos ((map_ne_zero e).2 a0)), le_antisymm_iff]
theorem valuation_lt_one_iff_abs_lt_one (a : K) : U.valuation a < 1 ↔ v (e a) < 1 := by
  by_cases a0 : a = 0
  · simp [a0]
  rw [valuation_lt_one_iff_inv_notMem U a0, hm, map_inv₀, map_inv₀, inv_le_one₀ (v.pos ((map_ne_zero e).2 a0)), not_le]
end
variable (U A : ValuationSubring K) (R : U →+* k)
def residueExtendedByZero₂ (a : K) : k := if h : a ∈ U then R ⟨a, h⟩ else 0
variable {U R}
theorem extendedReduction_of_mem {a : K} (h : a ∈ U) : residueExtendedByZero₂ U R a = R ⟨a, h⟩ := dif_pos h
theorem residueExtendedByZero_mul {a c : K} (h : a ∈ U) (h' : c ∈ U) : residueExtendedByZero₂ U R (a * c) = residueExtendedByZero₂ U R a * residueExtendedByZero₂ U R c := by
  rw [extendedReduction_of_mem h, extendedReduction_of_mem h', extendedReduction_of_mem (U.mul_mem _ _ h h'), ← map_mul]; rfl
theorem residueExtendedByZero_inv {a : K} (h : U.valuation a = 1) : residueExtendedByZero₂ U R a⁻¹ = (residueExtendedByZero₂ U R a)⁻¹ := by
  have a0 : a ≠ 0 := fun o => by simp [o] at h
  obtain ⟨x, y⟩ := (valuation_eq_one_iff_mem_and_inv_mem₃ U a0).1 h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← residueExtendedByZero_mul y x, inv_mul_cancel₀ a0, extendedReduction_of_mem U.one_mem]; exact map_one R
theorem residueExtendedByZero_ne_zero {a : K} (h : U.valuation a = 1) : residueExtendedByZero₂ U R a ≠ 0 := by
  have a0 : a ≠ 0 := fun o => by simp [o] at h
  obtain ⟨x, y⟩ := (valuation_eq_one_iff_mem_and_inv_mem₃ U a0).1 h
  refine right_ne_zero_of_mul_eq_one (a := residueExtendedByZero₂ U R a⁻¹) ?_
  rw [← residueExtendedByZero_mul y x, inv_mul_cancel₀ a0, extendedReduction_of_mem U.one_mem]; exact map_one R
theorem residueExtendedByZero_zpow {a : K} (h : U.valuation a = 1) (m : ℤ) : residueExtendedByZero₂ U R (a ^ m) = residueExtendedByZero₂ U R a ^ m := by
  have a0 : a ≠ 0 := fun o => by simp [o] at h
  have x := ((valuation_eq_one_iff_mem_and_inv_mem₃ U a0).1 h).1
  have n : ∀ m : ℕ, residueExtendedByZero₂ U R (a ^ m) = residueExtendedByZero₂ U R a ^ m := fun m => by
    rw [extendedReduction_of_mem x, extendedReduction_of_mem (pow_mem x m), ← map_pow]; rfl
  cases m with
  | ofNat m => simpa using n m
  | negSucc m => rw [zpow_negSucc, zpow_negSucc, residueExtendedByZero_inv (by rw [map_pow, h, one_pow]), n]
variable {A}
def imageValuationSubring (s : Function.Surjective R) (l : A ≤ U) : ValuationSubring k :=
  { (A.toSubring.comap U.subtype).map R with
    mem_or_inv_mem' := fun y => by
      obtain ⟨x, rfl⟩ := s y
      by_cases o : x.1 ∈ A
      · exact .inl ⟨x, o, rfl⟩
      · have i := (A.mem_or_inv_mem x.1).resolve_left o
        have x0 : x.1 ≠ 0 := fun z => o (z ▸ A.zero_mem)
        refine .inr ⟨⟨x.1⁻¹, l i⟩, i, eq_inv_of_mul_eq_one_left ?_⟩
        rw [← map_mul, show (⟨x.1⁻¹, l i⟩ : U) * x = 1 from Subtype.ext (inv_mul_cancel₀ x0), map_one] }
theorem residueExtendedByZero_mem_imageValuationSubring_iff (s : Function.Surjective R) (l : A ≤ U) (m : ∀ a, U.valuation a < 1 → a ∈ A) {a : K} (h : a ∈ U) : residueExtendedByZero₂ U R a ∈ imageValuationSubring s l ↔ a ∈ A := by
  rw [extendedReduction_of_mem h]
  refine ⟨?_, fun o => ⟨⟨a, h⟩, o, rfl⟩⟩
  rintro ⟨x, o, e⟩
  have z : R (⟨a, h⟩ - x) = 0 := by rw [map_sub, e, sub_self]
  rcases U.valuation_lt_one_or_eq_one (⟨a, h⟩ - x) with q | q
  · have := A.add_mem _ _ (m _ q) o
    simpa using this
  · exact absurd z (((U.valuation_eq_one_iff _).2 q).map R).ne_zero
variable {P : ValuationSubring k} (hP : ∀ a ∈ U, (residueExtendedByZero₂ U R a ∈ P ↔ a ∈ A))
include hP
theorem valuation_reduction_eq_one_iff {a : K} (h : U.valuation a = 1) : P.valuation (residueExtendedByZero₂ U R a) = 1 ↔ A.valuation a = 1 := by
  have a0 : a ≠ 0 := fun o => by simp [o] at h
  obtain ⟨x, y⟩ := (valuation_eq_one_iff_mem_and_inv_mem₃ U a0).1 h
  rw [valuation_eq_one_iff_mem_and_inv_mem₃ _ (residueExtendedByZero_ne_zero h), valuation_eq_one_iff_mem_and_inv_mem₃ _ a0, ← residueExtendedByZero_inv h, hP _ x, hP _ y]
theorem valuation_residue_eq_zpow_iff {a t : K} (h : U.valuation a = 1) (h' : U.valuation t = 1) (j : ℤ) :
    P.valuation (residueExtendedByZero₂ U R a) = P.valuation (residueExtendedByZero₂ U R t) ^ j ↔ A.valuation a = A.valuation t ^ j := by
  have t0 : t ≠ 0 := fun o => by simp [o] at h'
  have a0 : a ≠ 0 := fun o => by simp [o] at h
  have tj : U.valuation (t ^ j) = 1 := by rw [map_zpow₀, h', one_zpow]
  have u : U.valuation (a * (t ^ j)⁻¹) = 1 := by rw [map_mul, map_inv₀, tj, h, inv_one, mul_one]
  have := valuation_reduction_eq_one_iff hP u
  rw [residueExtendedByZero_mul ((valuation_eq_one_iff_mem_and_inv_mem₃ U a0).1 h).1 ((valuation_eq_one_iff_mem_and_inv_mem₃ U (zpow_ne_zero _ t0)).1 tj).2, residueExtendedByZero_inv tj, residueExtendedByZero_zpow h', map_mul, map_inv₀, map_zpow₀, map_mul, map_inv₀, map_zpow₀,
    mul_inv_eq_one₀ (zpow_ne_zero _ ((map_ne_zero _).2 (residueExtendedByZero_ne_zero h'))), mul_inv_eq_one₀ (zpow_ne_zero _ ((map_ne_zero _).2 t0))] at this
  exact this
theorem residue_uniformizer_of_uniformizer (s : Function.Surjective R) (loc : IsLocalHom R) {t : K} (h' : U.valuation t = 1) (t1 : A.valuation t < 1) (t2 : ∀ a, A.valuation a < 1 → A.valuation a ≤ A.valuation t) :
    P.valuation (residueExtendedByZero₂ U R t) < 1 ∧ ∀ y, P.valuation y < 1 → P.valuation y ≤ P.valuation (residueExtendedByZero₂ U R t) := by
  have t0 : t ≠ 0 := fun o => by simp [o] at h'
  obtain ⟨tU, iU⟩ := (valuation_eq_one_iff_mem_and_inv_mem₃ U t0).1 h'
  refine ⟨by rwa [valuation_lt_one_iff_inv_notMem _ (residueExtendedByZero_ne_zero h'), ← residueExtendedByZero_inv h', hP _ iU, ← valuation_lt_one_iff_inv_notMem _ t0], fun y o => ?_⟩
  obtain ⟨x, rfl⟩ := s y
  by_cases y0 : R x = 0
  · rw [y0, map_zero]; exact zero_le'
  have ux : U.valuation x.1 = 1 := (U.valuation_eq_one_iff _).1 (loc.map_nonunit x (isUnit_iff_ne_zero.2 y0))
  have x0 : x.1 ≠ 0 := fun o => by simp [o] at ux
  have e : R x = residueExtendedByZero₂ U R x.1 := (extendedReduction_of_mem x.2).symm
  rw [e] at o ⊢
  rw [valuation_lt_one_iff_inv_notMem _ (residueExtendedByZero_ne_zero ux), ← residueExtendedByZero_inv ux, hP _ ((valuation_eq_one_iff_mem_and_inv_mem₃ U x0).1 ux).2, ← valuation_lt_one_iff_inv_notMem _ x0] at o
  have q : x.1 * t⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (t2 _ o) zero_le'
  rw [← hP _ (U.mul_mem _ _ x.2 iU), residueExtendedByZero_mul x.2 iU, residueExtendedByZero_inv h', ← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (residueExtendedByZero_ne_zero h')))] at q
  exact q
end
end ProPGrothendieck.PlaceModelReduction.L
