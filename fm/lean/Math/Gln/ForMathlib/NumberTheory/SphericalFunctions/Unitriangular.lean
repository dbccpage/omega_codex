import Gln.ForMathlib.NumberTheory.SphericalFunctions.Defs
import Gln.ForMathlib.Topology.SolomonTits.Defs

open Finset Matrix

namespace Science.SphericalFunctions

variable {K : Type*} [Field K] {n : ℕ}

private theorem mem_flag_iff {k : Fin (n + 1)} {x : Fin n → K} :
    x ∈ (Pi.basisFun K (Fin n)).flag k ↔ ∀ j : Fin n, k.val ≤ j.val → x j = 0 := by
  rw [Module.Basis.flag, Module.Basis.mem_span_image]
  simp only [Set.subset_def, mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
    Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc]
  exact forall_congr' fun j => by rw [not_imp_comm, not_lt]

theorem mem_upperUnipotent_iff_unitriangular (u : GL (Fin n) K) :
    u ∈ upperUnipotent K n ↔ (GeneralLinearGroup.toLin u).toLinearEquiv ∈
      SolomonTits.unitriangular (Pi.basisFun K (Fin n)) := by
  change _ ↔ ∀ i : Fin n, ∀ x ∈ _, u.1 *ᵥ x - x ∈ _
  simp only [mem_flag_iff, Fin.val_succ, Fin.val_castSucc, Pi.sub_apply, sub_eq_zero]
  refine ⟨fun hu i x hx j hij => ?_, fun h => ?_⟩
  · rw [mulVec, dotProduct, sum_eq_single j (fun k _ hk => ?_) (by simp), hu.2, one_mul]
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hu.1 h, zero_mul]
    · rw [hx k (by rw [Fin.lt_def] at h; omega), mul_zero]
  · have key (i j : Fin n) (hij : i ≤ j) : u.1 j i = (Pi.single i 1 : Fin n → K) j := by
      simpa using h i (Pi.single i 1) (fun k hk => Pi.single_eq_of_ne (by
        rintro rfl; omega) _) j hij
    exact ⟨fun i j hij => (key j i hij.le).trans (Pi.single_eq_of_ne' hij.ne _),
      fun i => by rw [key i i le_rfl, Pi.single_eq_same]⟩

end Science.SphericalFunctions
