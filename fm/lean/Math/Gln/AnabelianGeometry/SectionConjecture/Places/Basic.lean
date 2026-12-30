import Gln.AnabelianGeometry.SectionConjecture.Places.GaloisRamificationIndex
import Gln.AnabelianGeometry.SectionConjecture.Places.Bertini
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.ConjugateValuationRings

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical
open Filter Module

theorem basics (rr : RiemannRochStatement) : Basics where
  galois k F L _ _ _ _ _ _ _ _ _ _ hc w :=
    have hL := rr k L (hc.of_finite (F := F))
    ⟨card_stab hc (rr k F hc) hL (fun _ _ h => exists_conj fun a => SetLike.ext_iff.1 h a) w, stab_iff_inertial hL w,
      fun _ => isCyclic_stab hL w⟩
  index k F L _ _ _ _ _ _ _ _ _ hc :=
    ⟨hc.of_finite, fun w =>
      have h := ram_spec ((rr k L (hc.of_finite (F := F))).isDiscreteValuationRingPlace w) ((rr k F hc).isDiscreteValuationRingPlace ⟨_, w.2.comap⟩)
      ⟨h.1, w.2.comap, h.2⟩⟩
  conj _ _ _ _ _ _ _ _ h := exists_conj fun a => SetLike.ext_iff.1 h a
  dimV k F _ _ _ _ _ _ hc ht hg :=
    ⟨(dimV (rr k F hc) ht hg).1, (dimV (rr k F hc) ht hg).2, mem_V (rr k F hc) fun h => ht (h ▸ isAlgebraic_zero)⟩
  onePole k F _ _ _ _ hc := ⟨infinite_place hc (rr k F hc), onePole (rr k F hc)⟩

end SectionsAndComplements.FunctionField₂
