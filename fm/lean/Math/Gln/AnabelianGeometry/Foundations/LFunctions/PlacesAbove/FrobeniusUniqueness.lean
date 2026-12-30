import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.DoubleCosetStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.ResidueDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.WellDefinedValue
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem inertAt_inv_mul_of_fr {K : Type} [Field K] {p : ℕ} (a b : HE.GK K) (w : ValuationSubring (HE.Cl K))
    (n : ℕ) (ha : HE.Fr p a w n) (hb : HE.Fr p b w n) : HE.InertAt (a⁻¹ * b) w := by
  have hinv : ∀ c, a⁻¹ c ∈ w ↔ c ∈ w := fun c => by
    rw [← ha.2.1 (a⁻¹ c)]; simp
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · simp only [AlgEquiv.mul_apply]
    rw [hinv, hb.2.1]
  · rw [← valuation_aut_lt_one_iff_of_mem_iff a w w ha.2.1, map_sub]
    simp only [AlgEquiv.mul_apply]
    rw [show a (a⁻¹ (b c)) = b c by simp]
    exact valuation_sub_lt_one_of_sub_lt_one w (hb.2.2 c hc) (ha.2.2 c hc)

theorem fr_of_frobAt_of_degIs {K : Type} [Field K] {p : ℕ} (g : HE.GK K) (w : ValuationSubring (HE.Cl K))
    (n : ℕ) (hn : 1 ≤ n) (hg : HE.FrobAt g w) (hd : HE.DegIs p w n) : HE.Fr p g w n := by
  refine ⟨hn, hg.1, fun a ha => ?_⟩
  have := hg.2 a ha
  unfold HE.DegIs at hd
  rwa [hd] at this

theorem mem_of_forall_fixes_Kp {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hH : IsOpen (H : Set (HE.GK K)))
    (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K) (h : HE.GK K) (hh : ∀ a ∈ OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, h a = a) :
    h ∈ H := by
  have hrange := (galoisGroupFixedFieldEmbedding_holds K H hH j).2.2
  let f : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃+* HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) :=
    j.toRingEquiv.trans (h.toRingEquiv.trans j.symm.toRingEquiv)
  have hf : ∀ c : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, f (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) c) =
      algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) c := by
    intro c
    show j.symm (h (j (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) c))) = _
    rw [AlgEquiv.commutes]
    have : h (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K) c) = algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K) c :=
      hh _ c.2
    rw [this, AlgEquiv.commutes]
  let h' : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) := AlgEquiv.ofRingEquiv (f := f) hf
  have : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j h' = h := by
    ext a
    show j (j.symm (h (j (j.symm a)))) = h a
    simp
  have hm : h ∈ (H : Set (HE.GK K)) := by rw [← hrange, ← this]; exact ⟨h', rfl⟩
  exact hm

end FunctionFieldLFunctionRoots
end G
end PadicSections
