import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.InfiniteTranscendence

noncomputable section

namespace PadicSections.G.ThetaVarieties

open Cardinal

theorem placeDivisorTenthStatement_holds : PlaceDivisorTenthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ _ hU L hL φ
  obtain ⟨_, hk, hΩc, hkΩ⟩ := hU
  have : IsAlgClosed Ω := hΩc
  have hK : aleph0 ≤ Algebra.trdeg K Ω := by
    have : FaithfulSMul K k :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K k).injective
    have : FaithfulSMul k Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k Ω).injective
    have h := trdeg_add_eq K k (A := Ω)
    have h0 : Algebra.trdeg K k = 0 := trdeg_eq_zero_iff.2 hk.isAlgebraic
    rw [h0, zero_add] at h
    rw [← h]
    exact hkΩ
  let e : L ≃ₐ[K] φ.fieldRange := φ.equivFieldRange
  have hF' : Algebra.trdeg K φ.fieldRange < aleph0 := e.trdeg_eq ▸ hL
  have h1 := PadicSections.G.AutomorphismExtensionTrdeg.trdeg_top hL hK
  have h2 := PadicSections.G.AutomorphismExtensionTrdeg.trdeg_top hF' hK
  have : FaithfulSMul L Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap L Ω).injective
  have : FaithfulSMul φ.fieldRange Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap φ.fieldRange Ω).injective
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis L Ω
  obtain ⟨t', ht'⟩ := exists_isTranscendenceBasis φ.fieldRange Ω
  have hc : #t = #t' := by rw [ht.cardinalMk_eq_trdeg, ht'.cardinalMk_eq_trdeg, h1, h2]
  obtain ⟨q⟩ := Cardinal.eq.1 hc
  have ht'' : IsTranscendenceBasis φ.fieldRange (((↑) : t' → Ω) ∘ q) := ht'.comp_equiv q
  obtain ⟨σ, hσ⟩ := PadicSections.G.AutomorphismExtensionTrdeg.ext2 _ _ ht ht'' e.toRingEquiv
  have hσ' : ∀ a : L, σ a = φ a := fun a => by
    have := hσ a
    simpa [e] using this
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) (fun c => ?_), hσ'⟩
  have := hσ' (algebraMap K L c)
  simpa using this

end PadicSections.G.ThetaVarieties
