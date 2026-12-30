import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.TameRelation

noncomputable section

namespace PadicSections
namespace G
namespace PartnerInertiaDerivation

open HE TrivialPartnerConstants InertiaFrobeniusRelation

theorem inert_of (hP : PartnerIsProL) (hDg : PartnerFixesConstants) : PartnerMemInertia := by
  intro p l _ hl hpl ka K _ _ _ _ _ hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3
    s ta hs x hx hx1
  haveI := charCl (ka := ka) (K := K) p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hC' := hC
  obtain ⟨-, hDat, -⟩ := hC'
  obtain ⟨hCCeq, h01, -⟩ := hDat
  have hs0 : s ≠ ⊤ := by
    rintro rfl
    have h1 : ta = 1 := top_one ta hs.2.1
    apply hx1
    have hm0 : ((1 : (D.Km m).fixingSubgroup), x) ∈ MD.CC := by
      rw [hCCeq]
      show ((1 : GK K), x) ∈ PartnerPairLimitSetLevelZero p D e1 t m
      rw [← h1]; exact hx
    exact h01.one x hm0
  have hO := hR.2.1
  haveI : FiniteDimensional K (D.Km m) := (hO.2.2.2.2.2.2.2.1 m).1
  have hHo : IsOpen ((D.Km m).fixingSubgroup : Set (GK K)) :=
    IntermediateField.fixingSubgroup_isOpen (D.Km m)
  obtain ⟨ta0, -, -, -, hcl, ph, hph, n, hFr, hrel⟩ :=
    hN4 _ hHo s hs0 ta hs.1 hs.2.1 hs.2.2.1
  have hrel' : ph * ta * ph⁻¹ = ta ^ (p ^ n) := conj_pow_closure ph ta0 ta _ hrel hcl
  have hm0 : ((⟨ta, hs.1⟩ : (D.Km m).fixingSubgroup), x) ∈ MD.CC := by rw [hCCeq]; exact hx
  have hx2 : x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) (ta ^ (p ^ n)) := by
    have := h01.conj' _ _ ⟨ph, hph⟩ hm0
    rw [hCCeq] at this
    show (ta ^ (p ^ n), x) ∈ PartnerPairLimitSetLevelZero p D e1 t m
    rw [← hrel']
    simpa using this
  have hx3 : x ^ (p ^ n) ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) (ta ^ (p ^ n)) := by
    have := h01.pow _ _ _ _ (ProfiniteInteger.ofNat (p ^ n)) hm0 (isProfinitePow_ofNat _ _) (isProfinitePow_ofNat _ _)
    rw [hCCeq] at this
    show (ta ^ (p ^ n), x ^ (p ^ n)) ∈ PartnerPairLimitSetLevelZero p D e1 t m
    simpa using this
  have hconst := inert_const p ta s hs.2.1
  obtain ⟨c, hc⟩ := cc0_class p l D io ch t m e1 MD hC (ta ^ (p ^ n)) (pow_mem hs.1 _)
    (proL_pow l hs.2.2.1 _) (const_pow p hconst _) x (x ^ (p ^ n)) hx2 hx3
  haveI : Fact l.Prime := ⟨hl⟩
  have hbar := hDg p l K D io ch m t e1 MD hC ta hs.1 hconst x hx
  have hpro := hP p l K D io ch m t e1 MD hC ta hs.1 hs.2.2.1 x hx
  obtain ⟨W, -, hW⟩ := hN1 l (Ne.symm hpl) x c hbar hx1 hpro ((p ^ n : ℕ) : ℤ_[l])
    (unit_pow p l n (Fact.out) hpl) (not_root p l n (Fact.out) hFr.1)
    (powRel_of l x c (p ^ n) hc.symm)
  exact ⟨W, hW⟩

end PartnerInertiaDerivation
end G
end PadicSections

end
