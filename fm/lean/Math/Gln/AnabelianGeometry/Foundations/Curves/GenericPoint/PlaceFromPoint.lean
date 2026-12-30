import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.PointStatements

namespace PadicSections
namespace G

open PadicSections.B

private theorem algHom_sub_algebraMap_self_eq_zero {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F) (χ : A →ₐ[k] k) (a : A) :
    χ (a - algebraMap k A (χ a)) = 0 := by
  rw [map_sub, AlgHom.commutes]; simp

theorem pointIsValueAtPlace_holds : PointIsValueAtPlace := by
  intro k F _ _ _ _ _ A χ hA
  let f : A.toSubring →+* k :=
    { toFun := fun x => χ ⟨x.1, x.2⟩
      map_one' := χ.map_one
      map_mul' := fun x y => χ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := χ.map_zero
      map_add' := fun x y => χ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  have hI : RingHom.ker f ≠ ⊤ := by
    intro h
    have h1 : (1 : A.toSubring) ∈ RingHom.ker f := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker] at h1
    exact one_ne_zero ((map_one f).symm.trans h1)
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker f) hI
  have key : ∀ a : A, B.valuation ((a : F) - algebraMap k F (χ a)) < 1 := by
    intro a
    have hm : ((a : F) - algebraMap k F (χ a)) ∈ A.toSubring :=
      A.sub_mem a.2 (A.algebraMap_mem _)
    have hk : (⟨_, hm⟩ : A.toSubring) ∈ RingHom.ker f := by
      rw [RingHom.mem_ker]
      have := algHom_sub_algebraMap_self_eq_zero A χ a
      exact this
    exact (ValuationSubring.mem_nonunits_iff B).1 (hBn ⟨_, hk, rfl⟩)
  have hne : B ≠ ⊤ := by
    rintro rfl
    obtain ⟨a, ha, hna⟩ := hA
    have h := key ⟨a, ha⟩
    have h2 := ((ValuationSubring.mem_nonunits_iff (⊤ : ValuationSubring F)).2 h)
    rw [ValuationSubring.mem_nonunits_iff_or] at h2
    rcases h2 with h2 | h2
    · exact hna ⟨χ ⟨a, ha⟩, (sub_eq_zero.1 h2).symm⟩
    · exact h2 (ValuationSubring.mem_top _)
  refine ⟨⟨B, fun c => hAB (A.algebraMap_mem c), hne⟩, fun a ha => hAB ha, key⟩

end G
end PadicSections
