import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem map_mem_adjoin_of_mem_adjoin_singleton {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] (ι : L →+* F)
    (hk : ∀ c : k, algebraMap Om F (algebraMap k Om c) = ι (algebraMap k L c)) (y : L)
    {a : L} (ha : a ∈ Algebra.adjoin k ({y} : Set L)) :
    ι a ∈ Algebra.adjoin Om ({ι y} : Set F) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha ⊢
  obtain ⟨p, rfl⟩ := ha
  refine ⟨p.map (algebraMap k Om), ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_map]
  rw [Polynomial.hom_eval₂]
  congr 1
  ext c
  exact hk c

theorem isIntegral_adjoin_map_of_isIntegral_adjoin {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] (ι : L →+* F)
    (hk : ∀ c : k, algebraMap Om F (algebraMap k Om c) = ι (algebraMap k L c)) (y z : L)
    (hz : IsIntegral (Algebra.adjoin k ({y} : Set L)) z) :
    IsIntegral (Algebra.adjoin Om ({ι y} : Set F)) (ι z) := by
  let φ : Algebra.adjoin k ({y} : Set L) →+* Algebra.adjoin Om ({ι y} : Set F) :=
    { toFun := fun a => ⟨ι a, map_mem_adjoin_of_mem_adjoin_singleton ι hk y a.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  exact IsIntegral.map_of_comp_eq φ ι (RingHom.ext fun a => rfl) hz

end G
end PadicSections
