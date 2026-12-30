import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

theorem isoDescendsToQuotient_holds : IsoDescendsToQuotient := by
  intro D D' E E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F F' al res q hres hsurj hq hF hker
  have hmem : ∀ s : D, q ((al s : F) : E) ∈ F' := by
    intro s; rw [← hF]; exact ⟨_, (al s).2, rfl⟩
  let φ : D →* F' :=
    { toFun := fun s => ⟨q ((al s : F) : E), hmem s⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  have hφc : Continuous φ :=
    Continuous.subtype_mk (hq.comp (continuous_subtype_val.comp al.continuous)) _
  have hφs : Function.Surjective φ := by
    intro y
    have : (y : E') ∈ F.map q := by rw [hF]; exact y.2
    obtain ⟨x, hx, hxy⟩ := this
    refine ⟨al.symm ⟨x, hx⟩, ?_⟩
    ext; simp [φ, hxy]
  have hkerφ : res.ker = φ.ker := by
    ext s
    constructor
    · intro hs
      have h1 : ((al s : F) : E) ∈ q.ker ⊓ F := by
        rw [← hker]; exact ⟨s, hs, rfl⟩
      rw [MonoidHom.mem_ker]; ext; exact h1.1
    · intro hs
      rw [MonoidHom.mem_ker] at hs
      have h1 : ((al s : F) : E) ∈ q.ker ⊓ F := by
        refine ⟨?_, (al s).2⟩
        have := congrArg Subtype.val hs
        simpa [φ] using this
      rw [← hker] at h1
      obtain ⟨t, ht, hts⟩ := h1
      have : t = s := by
        apply al.injective; exact Subtype.ext hts
      rw [← this]; exact ht
  let e : D' ≃* F' :=
    (QuotientGroup.quotientKerEquivOfSurjective res hsurj).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hkerφ).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφs))
  have he : ∀ s, e (res s) = φ s := by
    intro s
    have h0 : (QuotientGroup.quotientKerEquivOfSurjective res hsurj).symm (res s) =
        (QuotientGroup.mk s : D ⧸ res.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [e, MulEquiv.trans_apply, h0]
    rfl
  have hQ : Topology.IsQuotientMap res :=
    IsClosedMap.isQuotientMap (hres.isClosedMap) hres hsurj
  have hec : Continuous e := by
    rw [hQ.continuous_iff]
    have : (e ∘ res) = (φ : D → F') := funext he
    rw [this]; exact hφc
  have : CompactSpace D' := hsurj.compactSpace hres
  let h : D' ≃ₜ F' := hec.homeoOfEquivCompactToT2 (f := e.toEquiv)
  refine ⟨{ e with continuous_toFun := hec, continuous_invFun := h.symm.continuous }, ?_⟩
  intro s
  show ((e (res s) : F') : E') = _
  rw [he]; rfl

end GenusOneFreeBasis
end G
end PadicSections
