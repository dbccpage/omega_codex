import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.RestrictionKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.OpenImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.InertLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.RestrictionContinuity

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

theorem restriction_to_open_subgroup₂ : RestrictionStatement := fun _ _ _ _ _ _ _ _ _ A =>
  ⟨exists_isRes₂ A, zp_eq_io_zc A, re_H_closed A, closure_algebraic_over_H_eq_univ A, fun res hres =>
    ⟨res_st A hres, isRes_eq_one_iff A hres, Mx.isOpen_range_restriction A res hres, Mx.restriction_surjective_of_mem_fixSet A res hres,
      DimensionCount₂.exists_finset_restriction_mem_of_fixed A res hres, DimensionCount₂.exists_finiteIndex_inert_lift A res hres⟩⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
