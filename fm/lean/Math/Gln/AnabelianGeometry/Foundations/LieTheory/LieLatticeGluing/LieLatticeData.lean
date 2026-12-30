import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure PadicLieLatticePair (p : ℕ) [Fact p.Prime] (F F0 AA : Type) [Field F] [Algebra ℤ_[p] F]
    [Field F0] [Algebra ℤ_[p] F0] [Ring AA] [Algebra ℤ_[p] AA] (n : ℕ) where
  L : Set AA
  zero : (0 : AA) ∈ L
  add : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L
  lie : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L
  smul : ∀ a : ℤ_[p], ∀ x ∈ L, a • x ∈ L
  f1 : AA →+* Matrix (Fin n) (Fin n) F
  f2 : AA →+* Matrix (Fin 2) (Fin 2) F0
  h1 : ∀ (c : ℤ_[p]) (x : AA), f1 (c • x) = algebraMap ℤ_[p] F c • f1 x
  h2 : ∀ (c : ℤ_[p]) (x : AA), f2 (c • x) = algebraMap ℤ_[p] F0 c • f2 x
  inj : ∀ x ∈ L, f1 x = 0 → f2 x = 0

section
variable {p : ℕ} [Fact p.Prime] {F F0 AA : Type} [Field F] [Algebra ℤ_[p] F] [Algebra ℚ_[p] F]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [Field F0] [Algebra ℤ_[p] F0] [Algebra ℚ_[p] F0]
    [IsScalarTower ℤ_[p] ℚ_[p] F0] [Ring AA] [Algebra ℤ_[p] AA] {n : ℕ}

theorem algebraMap_padicInt_ne_zero {K : Type} [Field K] [Algebra ℤ_[p] K] [Algebra ℚ_[p] K]
    [IsScalarTower ℤ_[p] ℚ_[p] K] {s : ℤ_[p]} (hs : s ≠ 0) : algebraMap ℤ_[p] K s ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K]
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).2 hs)

theorem padicLieLatticePair_smul_sub_smul_mem (D : PadicLieLatticePair p F F0 AA n) {x y : AA} (hx : x ∈ D.L) (hy : y ∈ D.L)
    (s t : ℤ_[p]) : t • x - s • y ∈ D.L := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact D.add _ (D.smul _ _ hx) _ (D.smul _ _ hy)

def PadicLieLatticeSpan (D : PadicLieLatticePair p F F0 AA n) : LieSubalgebra ℚ_[p] (Matrix (Fin n) (Fin n) F) where
  carrier := {v | ∃ s : ℤ_[p], s ≠ 0 ∧ ∃ x ∈ D.L, algebraMap ℤ_[p] F s • v = D.f1 x}
  zero_mem' := ⟨1, one_ne_zero, 0, D.zero, by simp⟩
  add_mem' := by
    rintro v w ⟨s, hs, x, hx, hv⟩ ⟨t, ht, y, hy, hw⟩
    refine ⟨s * t, mul_ne_zero hs ht, t • x + s • y, D.add _ (D.smul _ _ hx) _ (D.smul _ _ hy), ?_⟩
    rw [map_add, D.h1, D.h1, ← hv, ← hw, map_mul]
    module
  smul_mem' := by
    rintro a v ⟨s, hs, x, hx, hv⟩
    obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective ℤ_[p] a
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨c * s, mul_ne_zero hc0 hs, b • x, D.smul _ _ hx, ?_⟩
    rw [show a • v = algebraMap ℚ_[p] F a • v from (algebraMap_smul F a v).symm, ← hbc, map_div₀,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, D.h1, ← hv, smul_smul,
      smul_smul, map_mul]
    congr 1
    have := algebraMap_padicInt_ne_zero (K := F) hc0
    field_simp
  lie_mem' := by
    rintro v w ⟨s, hs, x, hx, hv⟩ ⟨t, ht, y, hy, hw⟩
    refine ⟨s * t, mul_ne_zero hs ht, x * y - y * x, D.lie _ hx _ hy, ?_⟩
    rw [Ring.lie_def, map_sub, map_mul D.f1, map_mul D.f1, ← hv, ← hw, smul_mul_smul_comm, smul_mul_smul_comm,
      map_mul, smul_sub, mul_comm (algebraMap ℤ_[p] F t)]

end

end Hzk
end G
end PadicSections
