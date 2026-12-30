import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem prod_pow_add_ite {G : Type} [CommMonoid G] {m : ℕ} (f : Fin m → G) (c : Fin m → ℕ)
    (i₀ : Fin m) (v : ℕ) :
    ∏ j, f j ^ (c j + if j = i₀ then v else 0) = (∏ j, f j ^ c j) * f i₀ ^ v := by
  simp only [pow_add, Finset.prod_mul_distrib]
  congr 1
  simp [pow_ite]

theorem relfinrank_adjoin_union_eq_finrank_adjoin {L M : Type} [Field L] [Field M] [Algebra L M] (C : IntermediateField L M)
    (w : M) : C.relfinrank (adjoin L ((C : Set M) ∪ {w})) = Module.finrank C (adjoin C {w}) := by
  have hCC' : C ≤ (adjoin C {w}).restrictScalars L := fun x hx =>
    (adjoin C {w}).algebraMap_mem ⟨x, hx⟩
  have hext : extendScalars hCC' = adjoin C {w} := restrictScalars_injective L rfl
  rw [← restrictScalars_adjoin, relfinrank_eq_finrank_of_le hCC', hext]

theorem pow_mem_twPow {F : Type} [Field F] (l : ℕ) (u : Fˣ) : u ^ l ∈ twPow F l := ⟨u, rfl⟩

end G
end PadicSections
