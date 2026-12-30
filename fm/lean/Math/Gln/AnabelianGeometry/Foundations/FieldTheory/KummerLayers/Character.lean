import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Multiplicative

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_tower_apply_eq_root_pow_mul (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (y : twT k L A l S)
    (hy : y ^ (l ^ c) = (f : twT k L A l S)) (hy0 : y ≠ 0) (h : H) :
    ∃ i : ℕ, (h : towerGaloisGroup₂ k L A l S) y = algebraMap L _ (algebraMap k L (z c)) ^ i * y := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hfix : (h : towerGaloisGroup₂ k L A l S) (f : twT k L A l S) = (f : twT k L A l S) :=
    ((IntermediateField.mem_fixedField_iff _ _).mp f.2) h h.2
  refine exists_eq_primitiveRoot_pow_mul_of_pow_eq (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c) hy0 ?_
  rw [← map_pow, hy, hfix]

def layerKummerCharacter (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (y : twT k L A l S)
    (hy : y ^ (l ^ c) = (f : twT k L A l S)) (hy0 : y ≠ 0) :
    H →* Multiplicative (ZMod (l ^ c)) where
  toFun h := Multiplicative.ofAdd ((exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 h).choose : ZMod (l ^ c))
  map_one' := by
    have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
    have e := (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 1).choose_spec
    simp only [OneMemClass.coe_one, AlgEquiv.one_apply] at e
    have e' : algebraMap L (twT k L A l S) (algebraMap k L (z c)) ^
        (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 1).choose = algebraMap L _ (algebraMap k L (z c)) ^ 0 := by
      rw [pow_zero]
      exact (mul_eq_right₀ hy0).mp e.symm
    rw [primitiveRoot_pow_eq_pow_iff_zmod (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c)] at e'
    rw [e']; simp
  map_mul' a b := by
    have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
    have ea := (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 a).choose_spec
    have eb := (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 b).choose_spec
    have eab := (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 (a * b)).choose_spec
    have e' : algebraMap L (twT k L A l S) (algebraMap k L (z c)) ^
        (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 (a * b)).choose =
        algebraMap L _ (algebraMap k L (z c)) ^ ((exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 a).choose +
          (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 b).choose) := by
      generalize (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 a).choose = ia at ea ⊢
      generalize (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 b).choose = ib at eb ⊢
      generalize (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 (a * b)).choose = iab at eab ⊢
      apply mul_right_cancel₀ hy0
      rw [← eab, Subgroup.coe_mul, AlgEquiv.mul_apply, eb, map_mul, map_pow, tower_aut_fixes_const, ea,
        pow_add]
      ring
    rw [primitiveRoot_pow_eq_pow_iff_zmod (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c)] at e'
    rw [e']; simp [ofAdd_add]

theorem kummerRelation_kummerCharacter (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (y : twT k L A l S)
    (hy : y ^ (l ^ c) = (f : twT k L A l S)) (hy0 : y ≠ 0) :
    IsLayerKummerCharacter z c H f (layerKummerCharacter hl hz c H f y hy hy0) := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  intro h Y hY
  obtain ⟨j, rfl⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c) hy0 (hY.trans hy.symm)
  have e := (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 h).choose_spec
  show _ = _ ^ (Multiplicative.toAdd (Multiplicative.ofAdd
    ((exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 h).choose : ZMod (l ^ c)))).val * _
  rw [toAdd_ofAdd, primitiveRoot_pow_val_natCast (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c)]
  generalize (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 h).choose = ih at e ⊢
  rw [map_mul, map_pow, tower_aut_fixes_const, e]
  ring

theorem isOpen_ker_kummerCharacter (hA : Algebra.IsAlgebraic L A) (hl : l.Prime) {z : ℕ → k}
    (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (y : twT k L A l S)
    (hy : y ^ (l ^ c) = (f : twT k L A l S)) (hy0 : y ≠ 0) :
    IsOpen ((layerKummerCharacter hl hz c H f y hy hy0).ker : Set H) := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hint : IsIntegral L y :=
    (IntermediateField.isIntegral_iff).mpr (hA.isAlgebraic (y : A)).isIntegral
  have := IntermediateField.adjoin.finiteDimensional hint
  let E := IntermediateField.adjoin L ({y} : Set (twT k L A l S))
  have hE : IsOpen ((E.fixingSubgroup.comap H.subtype : Subgroup H) : Set H) :=
    E.fixingSubgroup_isOpen.preimage continuous_subtype_val
  refine Subgroup.isOpen_mono ?_ hE
  intro h hh
  have hfy : (h : towerGaloisGroup₂ k L A l S) y = y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh y (IntermediateField.mem_adjoin_simple_self L y)
  have e := (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 h).choose_spec
  have e' : algebraMap L (twT k L A l S) (algebraMap k L (z c)) ^
      (exists_tower_apply_eq_root_pow_mul hl hz c H f y hy hy0 h).choose = algebraMap L _ (algebraMap k L (z c)) ^ 0 := by
    rw [pow_zero]
    exact (mul_eq_right₀ hy0).mp (e.symm.trans hfy)
  rw [primitiveRoot_pow_eq_pow_iff_zmod (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c)] at e'
  show Multiplicative.ofAdd _ = 1
  rw [e']; simp

end G
end PadicSections

end
