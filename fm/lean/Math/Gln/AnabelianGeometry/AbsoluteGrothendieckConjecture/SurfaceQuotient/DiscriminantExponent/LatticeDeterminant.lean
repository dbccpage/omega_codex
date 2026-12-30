import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
open Module

section
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem mem_of_smithNormalForm_repr_dvd {n k : ℕ} {N : Submodule R (Fin n → R)} (s : Basis.SmithNormalForm N (Fin n) k)
    (x : Fin n → R) (h0 : ∀ j, j ∉ Set.range s.f → s.bM.repr x j = 0)
    (h1 : ∀ i, s.a i ∣ s.bM.repr x (s.f i)) : x ∈ N := by
  choose t ht using h1
  have hx : x = ∑ i, t i • (s.bN i : Fin n → R) := by
    conv_lhs => rw [← s.bM.sum_repr x]
    symm
    apply Fintype.sum_of_injective s.f s.f.injective
    · intro j hj; rw [h0 j hj, zero_smul]
    · intro i; rw [s.snf i, smul_smul, ht i, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (s.bN i).2

theorem smithNormalForm_repr_eq_mul {n k : ℕ} {N : Submodule R (Fin n → R)} (s : Basis.SmithNormalForm N (Fin n) k)
    (y : N) (i : Fin k) : s.bM.repr (y : Fin n → R) (s.f i) = s.a i * s.bN.repr y i := by
  rw [s.repr_apply_embedding_eq_repr_smul, map_smul]; simp

theorem smithNormalForm_a_ne_zero {n k : ℕ} {N : Submodule R (Fin n → R)} (s : Basis.SmithNormalForm N (Fin n) k)
    (i : Fin k) : s.a i ≠ 0 := by
  intro h
  apply s.bN.ne_zero i
  apply Subtype.ext
  rw [s.snf i, h, zero_smul]; rfl

theorem irreducible_pow_dvd_of_not_dvd_pow_pred {ϖ a : R} (hϖ : Irreducible ϖ) (m : ℕ) (hm : 1 ≤ m) (ha : a ≠ 0)
    (h : ¬ a ∣ ϖ ^ (m - 1)) : ϖ ^ m ∣ a := by
  obtain ⟨e, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  by_cases he : e ≤ m - 1
  · exfalso; apply h
    refine ⟨(↑u⁻¹ : R) * ϖ ^ (m - 1 - e), ?_⟩
    rw [show (↑u * ϖ ^ e) * ((↑u⁻¹ : R) * ϖ ^ (m - 1 - e)) = (↑u * ↑u⁻¹) * (ϖ ^ e * ϖ ^ (m - 1 - e)) by ring,
      Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' he]
  · exact Dvd.dvd.mul_left (pow_dvd_pow ϖ (by omega)) _

theorem residue_eq_zero_iff_irreducible_dvd {ϖ : R} (hϖ : Irreducible ϖ) (x : R) : IsLocalRing.residue R x = 0 ↔ ϖ ∣ x := by
  rw [IsLocalRing.residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
    Ideal.mem_span_singleton]

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
