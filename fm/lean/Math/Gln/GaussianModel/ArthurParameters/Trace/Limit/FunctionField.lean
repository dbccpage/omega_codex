import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety
variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Variety k}

def field (v : X.Coords L) : IntermediateField k L where
  carrier := {z | ∃ g, ∃ a ∈ X.deg g, ∃ b ∈ X.deg g, v.eval b ≠ 0 ∧ v.eval a / v.eval b = z}
  algebraMap_mem' c := ⟨0, algebraMap k _ c, SetLike.algebraMap_mem_graded _ c, 1, X.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨g, a, ha, b, hb, u, rfl⟩ ⟨h, c, hc, d, hd, w, rfl⟩
    exact ⟨g + h, _, X.mul_mem ha hc, _, X.mul_mem hb hd, by simp [u, w], by simp [mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, a, ha, b, hb, u, rfl⟩ ⟨h, c, hc, d, hd, w, rfl⟩
    exact ⟨g + h, _, add_mem (X.mul_mem ha hd) (X.mul_mem hb hc), _, X.mul_mem hb hd, by simp [u, w], by simp [div_add_div _ _ u w]⟩
  inv_mem' := by
    rintro _ ⟨g, a, ha, b, hb, u, rfl⟩
    by_cases e : v.eval a = 0
    exacts [⟨g, a, ha, b, hb, u, by simp [e]⟩, ⟨g, b, hb, a, ha, e, by simp⟩]

end ArthurParameters.Limit
