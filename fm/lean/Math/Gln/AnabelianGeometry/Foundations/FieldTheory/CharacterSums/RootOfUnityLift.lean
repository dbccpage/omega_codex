import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootOfUnityLiftUnique

namespace PadicSections
namespace G

open Polynomial

theorem exists_isPrimitiveRoot_algebraicClosure_rat {n : ℕ} (hn : 0 < n) :
    ∃ ξ : AlgebraicClosure ℚ, IsPrimitiveRoot ξ n := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root (cyclotomic n (AlgebraicClosure ℚ))
    (degree_cyclotomic_pos n _ hn).ne'
  exact ⟨ξ, (isRoot_cyclotomic_iff_charZero hn).mp hξ⟩

variable (PP : ValuationSubring (AlgebraicClosure ℚ))

theorem exists_rootOfUnity_residue_eq {n : ℕ} (hn : ((n : IsLocalRing.ResidueField PP)) ≠ 0)
    (y : IsLocalRing.ResidueField PP) (hy : y ^ n = 1) :
    ∃ a : PP, a ^ n = 1 ∧ IsLocalRing.residue PP a = y := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_algebraicClosure_rat hn0
  let ξ' : PP := ⟨ξ, mem_valuationSubring_of_pow_eq_one₂ PP ξ hn0.ne' hξ.pow_eq_one⟩
  have hξ'n : ξ' ^ n = 1 := Subtype.ext (by simp [ξ', hξ.pow_eq_one])
  let S := (Finset.range n).image (fun i => IsLocalRing.residue PP (ξ' ^ i))
  let T := (nthRoots n (1 : IsLocalRing.ResidueField PP)).toFinset
  have hinj : Set.InjOn (fun i => IsLocalRing.residue PP (ξ' ^ i)) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    have h := rootOfUnity_eq_of_residue_eq PP hn (ξ' ^ i) (ξ' ^ j)
      (by rw [← pow_mul, mul_comm, pow_mul, hξ'n, one_pow])
      (by rw [← pow_mul, mul_comm, pow_mul, hξ'n, one_pow]) hij
    have h2 : ξ ^ i = ξ ^ j := by simpa [ξ'] using congrArg Subtype.val h
    exact hξ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h2
  have hS : S.card = n := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hST : S ⊆ T := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_nthRoots hn0, ← map_pow, ← pow_mul, mul_comm, pow_mul,
      hξ'n, one_pow, map_one]
  have hT : T.card ≤ S.card := by
    rw [hS]; exact (Multiset.toFinset_card_le _).trans (card_nthRoots n 1)
  have hEq := Finset.eq_of_subset_of_card_le hST hT
  have hyT : y ∈ T := by rw [Multiset.mem_toFinset, mem_nthRoots hn0]; exact hy
  rw [← hEq] at hyT
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hyT
  exact ⟨ξ' ^ i, by rw [← pow_mul, mul_comm, pow_mul, hξ'n, one_pow], hi⟩

end G
end PadicSections
