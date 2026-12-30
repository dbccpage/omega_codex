import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Fibre
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Surjective
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Connected
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart01

open UpperHalfPlane

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem rc : PillowcaseMapIsQuotient := fun W hA hB => ⟨PillowcaseConfigurationMap W hA, {
  rep := fun K _ x => ⟨⟨tup W x, tup_injective W hA x⟩, rfl, rfl⟩
  cov := fun K _ => ⟨rc_cov W hA hB K, rc_surj W hA hB K, rc_conn K⟩
  fib := fun K _ x y => rc_fib W hA hB K x y }⟩

end PadicSections.GrothendieckTeichmullerTheory.R
