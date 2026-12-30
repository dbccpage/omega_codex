import Gln.AlgebraicGeometry.Flattening.NagataStatements
import Gln.AlgebraicGeometry.Flattening.Monomorphism

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

theorem rowModify (hB : HeadBlowup.{u}) : RowModify.{u} := by
  intro S X f V c K hK hs
  obtain ⟨⟨S', b, hb⟩, H⟩ := hB c.P K
  obtain ⟨-, hiso, hpr⟩ := H S' b hb
  have := hiso c.j.opensRange (by rw [hs]; exact disjoint_compl_right)
  have := hpr hK
  have : IsSchemeTheoreticallyDominant (b ⁻¹ᵁ c.j.opensRange).ι := (Mono.cart hb.cartier (by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, hs]; rfl)).2
  have e : ((c.j.isoOpensRange.hom ≫ inv (b ∣_ c.j.opensRange)) ≫ (b ⁻¹ᵁ c.j.opensRange).ι) ≫ b =
      c.j := by
    rw [Category.assoc, ← morphismRestrict_ι, Category.assoc, IsIso.inv_hom_id_assoc,
      Scheme.Hom.isoOpensRange_hom_ι]
  refine ⟨Cpt.mk S' ((c.j.isoOpensRange.hom ≫ inv (b ∣_ c.j.opensRange)) ≫
    (b ⁻¹ᵁ c.j.opensRange).ι) (b ≫ c.g) (by rw [← Category.assoc, e, c.w]), b, hb, e, rfl, ?_⟩
  exact ((Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Scheme.Opens.opensRange_ι _)).symm

end FlatteningTheory
