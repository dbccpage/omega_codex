import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace SectionsConjugateGluing

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] {p : ℕ}

def conj (ψ : MaximalProPGaloisGroup Om F E p) (t : S3M Om F E p ≃+* S3M Om F E p) :
    S3M Om F E p ≃+* S3M Om F E p :=
  (ψ.symm.toRingEquiv.trans t).trans ψ.toRingEquiv

theorem conj_apply (ψ : MaximalProPGaloisGroup Om F E p) (t : S3M Om F E p ≃+* S3M Om F E p) (m) :
    conj ψ t m = ψ (t (ψ.symm m)) := rfl

theorem lifts_conj {f : Om[X]} {C : KCurve Om F f} {τ : Om ≃+* Om}
    {t : S3M Om F E p ≃+* S3M Om F E p} (ψ : MaximalProPGaloisGroup Om F E p) (h : S3Lifts C p τ t) :
    S3Lifts C p τ (conj ψ t) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [conj_apply, AlgEquiv.commutes, h1, AlgEquiv.commutes]
  · rw [conj_apply, AlgEquiv.commutes, h2, AlgEquiv.commutes]
  · rw [conj_apply, AlgEquiv.commutes, h3, AlgEquiv.commutes]

theorem mem_push (ψ : MaximalProPGaloisGroup Om F E p) (W : ValuationSubring (S3M Om F E p)) (m) :
    m ∈ S3Push ψ W ↔ ψ.symm m ∈ W := Iff.rfl

theorem fixes_conj {t : S3M Om F E p ≃+* S3M Om F E p} {W : ValuationSubring (S3M Om F E p)}
    (ψ : MaximalProPGaloisGroup Om F E p) (h : S3Fixes t W) : S3Fixes (conj ψ t) (S3Push ψ W) := by
  intro a
  rw [mem_push, mem_push, conj_apply, AlgEquiv.symm_apply_apply, h]

theorem sameRes_self {Om : Type} [Field Om] {O : ValuationSubring Om} {g : ℕ} {a b a' b' : Om}
    (h : S3SameRes O g a b a' b') : S3SameRes O g a b a b := by
  rcases h with ⟨ha, hb, -, -, -, -⟩ | ⟨h0, -, ha, hb, -, -, -, -⟩
  · left; simp [ha, hb]
  · right; simp [h0, ha, hb]


theorem sectionsConjugateOfSameResidue_of_split (hTr : SimplyTransitiveOnPlacesAbove) (hU : SectionThroughPlaceUnique) (hG : S3SpecCut.GaussValuationRingExists)
    (hD : S3SpecCut.ResidueDiscsSplit) : SectionsConjugateOfSameResidue := by
  intro p g L Om F E _ _ _ _ _ _ _ _ fL C hH hAlg O fO hO hfO hK h6 V V' a b a' b' hV hV'
    W hW W' hW' s s' hs hs' hR
  have hL : S3SpecCut.LocHyp p g E fL C O fO := ⟨hH, hAlg, hO, hfO, hK, h6⟩
  obtain ⟨Vet, hVet⟩ := hG p g L Om F E fL C O fO hL
  obtain ⟨sD, hsD, -, hfix⟩ := hD p g L Om F E fL C O fO hL Vet hVet a b V hV
  obtain ⟨W₁, hW₁, hf₁⟩ := hfix a b V hV (sameRes_self hR)
  obtain ⟨W₂, hW₂, hf₂⟩ := hfix a' b' V' hV' hR
  obtain ⟨ψ, hψ, -⟩ := hTr p g Om F E _ C hH V W₁ hW₁ W hW
  obtain ⟨ψ', hψ', -⟩ := hTr p g Om F E _ C hH V' W₂ hW₂ W' hW'
  refine ⟨ψ.symm.trans ψ', fun γ hγ x => ?_⟩
  have e1 : s γ = conj ψ (sD γ) :=
    hU p g Om F E _ C hH V W hW γ.toRingEquiv _ _ (hs γ).1 (lifts_conj ψ (hsD γ hγ)) (hs γ).2
      (hψ ▸ fixes_conj ψ (hf₁ γ hγ))
  have e2 : s' γ = conj ψ' (sD γ) :=
    hU p g Om F E _ C hH V' W' hW' γ.toRingEquiv _ _ (hs' γ).1 (lifts_conj ψ' (hsD γ hγ))
      (hs' γ).2 (hψ' ▸ fixes_conj ψ' (hf₂ γ hγ))
  rw [e1, e2, conj_apply, conj_apply]
  simp [AlgEquiv.trans_apply]

end SectionsConjugateGluing
end K
end PadicSections

end
