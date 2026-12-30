import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_eq_zsmul_add_principal_of_deg_eq_zero (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hS : PadicSections.V.IsCharZeroOrAlgOverFinite k) (hF : B.IsFunField k F) (N : ℕ) (hN : 1 ≤ N) (hNk : (N : k) ≠ 0)
    (D : B.HDiv k F) (hD : D.deg = 0) :
    ∃ (E Db : B.HDiv k F) (b : F), b ≠ 0 ∧ B.IsDivOf k F b Db ∧ D = (N : ℤ) • E + Db := by
  have hD0 : D ∈ B.DegreeZeroDivisors k F := by
    show D ∈ (B.degHom k F).ker
    rw [AddMonoidHom.mem_ker]; exact hD
  obtain ⟨y, hy⟩ := PadicSections.K.picDivisibleCharZeroOrFinite_holds₂ k F hS hF N hN hNk (QuotientAddGroup.mk ⟨D, hD0⟩)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
  rw [AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨b, hb, hbD⟩ := hy
  refine ⟨E.1, -(N • E.1) + D, b, hb, ?_, ?_⟩
  · simpa using hbD
  · rw [natCast_zsmul]; abel

end FunctionFieldLFunctionRoots
end G
end PadicSections
