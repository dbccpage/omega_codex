import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.FiniteOpenNormalOvergroups
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

namespace PadicSections
namespace G
namespace KeptPlacesProfinitePow

variable {E : Type} [Field E]

theorem keeps_of_isProfinitePow [IsTopologicalGroup (HE.GK E)] [CompactSpace (HE.GK E)] {z x : HE.GK E}
    {W : ValuationSubring (HE.Cl E)} (hz : HE.CKeeps z W) {a : ProfiniteInteger} (h : IsProfinitePow z a x) :
    HE.CKeeps x W := by
  intro b
  let F := IntermediateField.adjoin E ({b} : Set (HE.Cl E))
  have : FiniteDimensional E F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := E) b)
  have hU : IsOpen (F.fixingSubgroup : Set (HE.GK E)) := F.fixingSubgroup_isOpen
  let U : OpenSubgroup (HE.GK E) := ⟨F.fixingSubgroup, hU⟩
  obtain ⟨Hn, hHn⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    U.isClopen U.one_mem
  have hM : IsOpenNormalSubgroup Hn.toSubgroup := ⟨Hn.isOpen', Hn.isNormal'⟩
  have hpos := ProfiniteIntIdempotent.idxPos Hn.toSubgroup hM.1
  obtain ⟨k, -, hk⟩ := h Hn.toSubgroup hM hpos
  have hkU : x⁻¹ * z ^ k ∈ F.fixingSubgroup := hHn hk
  have hfix : (x⁻¹ * z ^ k) b = b :=
    (IntermediateField.mem_fixingSubgroup_iff F _).1 hkU b
      (IntermediateField.mem_adjoin_simple_self E b)
  have hxb : x b = (z ^ k) b := by
    have h2 := congrArg x hfix
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  rw [hxb]
  exact ProRElementsKeptPlaces.keeps_pow hz k b

end KeptPlacesProfinitePow
end G
end PadicSections
