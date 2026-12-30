import Mathlib.NumberTheory.NumberField.Basic

namespace Grand

class HasField (n : ℕ) where
  Fld (n) : Type
  [isField : Field Fld]
  [isNumberField : NumberField Fld]
  frank (n) : ℕ
  fieldRank_pos (n) : 0 < frank
  fieldRank_mul_finrank (n) : frank * Module.finrank ℚ Fld = n

export HasField (Fld frank fieldRank_pos fieldRank_mul_finrank)

variable (n : ℕ) [HasField n]

instance Fld.instField : Field (Fld n) := HasField.isField
instance Fld.instNumberField : NumberField (Fld n) := HasField.isNumberField
instance frank.instNeZero : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩

noncomputable abbrev fdeg : ℕ := Module.finrank ℚ (Fld n)

theorem fieldDegree_pos : 0 < fdeg n := Module.finrank_pos

theorem HasField.pos : 0 < n := (Nat.mul_pos (fieldRank_pos n) (fieldDegree_pos n)).trans_eq (fieldRank_mul_finrank n)

theorem HasField.neZero : NeZero n := ⟨(pos n).ne'⟩

theorem frank_le : frank n ≤ n := (Nat.le_mul_of_pos_right _ (fieldDegree_pos n)).trans_eq (fieldRank_mul_finrank n)

abbrev HasField.of (F : Type) [Field F] [NumberField F] (k : ℕ) (h : 0 < k) : HasField (k * Module.finrank ℚ F) := ⟨F, k, h, rfl⟩

end Grand
