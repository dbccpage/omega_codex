import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

private theorem divisor_deg_single_of_deg_one {k F : Type u} [Field k] [Field F] [Algebra k F]
    (V : HPlace k F) (hV : V.deg = 1) (m : ℤ) :
    HDiv.deg (Finsupp.single V m : HDiv k F) = m := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hV]
  simp

theorem exists_nonzero_weilDifferential (h3 : WeilDifferentialDimension.{u}) : ExistsNonzeroWeilDifferential.{u} := by
  intro k F _ _ _ hB g hg
  have : Infinite (HPlace k F) := hB.2.2.2.1
  obtain ⟨V⟩ : Nonempty (HPlace k F) := inferInstance
  set D : HDiv k F := Finsupp.single V (-(((2 - g).toNat : ℕ) : ℤ)) with hD
  obtain ⟨_, hr⟩ := h3 k F hB g hg D
  have hdeg : HDiv.deg D = -(((2 - g).toNat : ℕ) : ℤ) := divisor_deg_single_of_deg_one V (hB.2.2.2.2 V) _
  have hn : (2 - g) ≤ (((2 - g).toNat : ℕ) : ℤ) := Int.self_le_toNat _
  have hpos : 0 < Module.finrank k (WeilDifferentialsOfDivisor D) := by
    have : (0 : ℤ) < Module.finrank k (WeilDifferentialsOfDivisor D) := by
      rw [hr, hdeg]
      have : (0 : ℤ) ≤ Module.finrank k (LSp D) := Int.natCast_nonneg _
      omega
    exact_mod_cast this
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨ω, hω⟩ := exists_ne (0 : WeilDifferentialsOfDivisor D)
  refine ⟨D, ω, ω.2, ?_⟩
  intro h
  exact hω (Subtype.ext h)

end K
end PadicSections
