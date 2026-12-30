import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isPrimitiveRoot_algebraMap_tower {z : ℕ → k} (hz : twRoots k l z) (c : ℕ) :
    IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z c))) (l ^ c) :=
  ((hz c).1.map_of_injective (algebraMap k L).injective).map_of_injective
    (algebraMap L (twT k L A l S)).injective

theorem tower_aut_fixes_const (g : towerGaloisGroup₂ k L A l S) (x : k) :
    g (algebraMap L (twT k L A l S) (algebraMap k L x)) = algebraMap L _ (algebraMap k L x) :=
  g.commutes _

theorem kummerRelation_mul (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f g : towerLayerField H) (y y' : twT k L A l S)
    (hy : y ^ (l ^ c) = (f : twT k L A l S)) (hy' : y' ^ (l ^ c) = (g : twT k L A l S))
    (hf : (f : twT k L A l S) ≠ 0) (hg : (g : twT k L A l S) ≠ 0)
    (ch ch' : H →* Multiplicative (ZMod (l ^ c))) (h1 : IsLayerKummerCharacter z c H f ch)
    (h2 : IsLayerKummerCharacter z c H g ch') : IsLayerKummerCharacter z c H (f * g) (ch * ch') := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  intro h Y hY
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy; exact hf hy.symm
  have hy0' : y' ≠ 0 := by rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy'; exact hg hy'.symm
  have hYY : Y ^ (l ^ c) = (y * y') ^ (l ^ c) := by
    rw [hY, mul_pow, hy, hy']; rfl
  obtain ⟨i, rfl⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c) (mul_ne_zero hy0 hy0') hYY
  have e1 := h1 h y hy
  have e2 := h2 h y' hy'
  rw [map_mul, map_mul, map_pow, tower_aut_fixes_const, e1, e2, MonoidHom.mul_apply, toAdd_mul,
    primitiveRoot_pow_val_add (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c)]
  ring

theorem kummerRelation_one_iff_mem_pow (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : (towerLayerField H)ˣ) (y : twT k L A l S)
    (hy : y ^ (l ^ c) = ((f : towerLayerField H) : twT k L A l S)) :
    IsLayerKummerCharacter z c H (f : towerLayerField H) 1 ↔ f ∈ twPow (towerLayerField H) (l ^ c) := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hf : ((f : towerLayerField H) : twT k L A l S) ≠ 0 := by
    intro h0; exact f.ne_zero (Subtype.ext h0)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy; exact hf hy.symm
  constructor
  · intro h1
    have hmem : y ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      have := h1 ⟨g, hg⟩ y hy
      simpa using this
    refine ⟨Units.mk0 (⟨y, hmem⟩ : towerLayerField H) (fun h0 => hy0 (congrArg Subtype.val h0)), ?_⟩
    ext
    simp [hy]
  · rintro ⟨u, rfl⟩ g Y hY
    have hu0 : ((u : towerLayerField H) : twT k L A l S) ≠ 0 := by
      intro h0; exact u.ne_zero (Subtype.ext h0)
    have hYu : Y ^ (l ^ c) = ((u : towerLayerField H) : twT k L A l S) ^ (l ^ c) := by
      rw [hY]; simp
    obtain ⟨i, rfl⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c) hu0 hYu
    have hfix : (g : towerGaloisGroup₂ k L A l S) ((u : towerLayerField H) : twT k L A l S) = ((u : towerLayerField H) : twT k L A l S) :=
      ((IntermediateField.mem_fixedField_iff _ _).mp (u : towerLayerField H).2) g g.2
    rw [map_mul, map_pow, tower_aut_fixes_const, hfix]
    simp

end G
end PadicSections

end
