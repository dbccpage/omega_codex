import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Conjugation

noncomputable section

namespace PadicSections
namespace G

open B Classical

theorem grdOne2D2Gen_holds : ReductionGenusIndependent := by
  intro k₁ L _ _ _ O w h Fb _ _ res hsurj hker hcomp g hgen
  letI := (grdOneResHom (algebraMap k₁ L) O w h).toAlgebra
  have hk : IsLocalRing.maximalIdeal w = RingHom.ker res := by
    ext a
    rw [RingHom.mem_ker, hker, ValuationSubring.valuation_lt_one_iff]
  let eF : IsLocalRing.ResidueField w ≃+* Fb :=
    (Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have heF : ∀ x : w, eF (IsLocalRing.residue w x) = res x := fun x => rfl
  refine grdOne2Conj_genus (RingEquiv.refl _) eF (fun c => ?_) hgen
  obtain ⟨⟨c0, hc⟩, rfl⟩ := IsLocalRing.residue_surjective c
  have hcw : algebraMap k₁ L c0 ∈ w := (h c0).2 hc
  have hcomp' : algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w)
      (IsLocalRing.residue O ⟨c0, hc⟩) = IsLocalRing.residue w ⟨_, hcw⟩ := by
    rw [RingHom.algebraMap_toAlgebra]
    rfl
  rw [hcomp', heF, hcomp c0 hc hcw]
  rfl

end G
end PadicSections
