import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.FrobeniusPowers

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace FrobeniusTranslateConjugation
open B FrattiniFrame MultiplicityOne₂ TowerPeriodicPlaces

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {E : Type} [Group E] {F : Subgroup E}

theorem conj_pow {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (al : towerGaloisGroup₂ k L A l S → F) (e : E)
    (hc : ∀ σ σ', twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹) :
    ∀ (s : ℕ) (σ σ' : towerGaloisGroup₂ k L A l S), twIsConj ((ph : RingAut (twT k L A l S)) ^ s) σ σ' →
      ((al σ' : F) : E) = e ^ s * (al σ : E) * (e ^ s)⁻¹ := by
  obtain ⟨α, -, -, hs⟩ := twistedFrobeniusConjBicontinuous_holds k L A l S Q ph hph
  intro s
  induction s with
  | zero =>
    intro σ σ' h
    have : σ' = σ := AlgEquiv.ext fun x => h x
    subst this
    simp
  | succ s ih =>
    intro σ σ' h
    have h' : twIsConj ((ph : RingAut (twT k L A l S)) ^ s) (α σ) σ' := by
      intro x
      rw [h x, hs σ, pow_succ]
      rfl
    rw [ih (α σ) σ' h', hc σ (α σ) (hs σ), pow_succ]
    group

theorem frob_tr {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (δ : towerGaloisGroup₂ k L A l S) : twFrob Q (ph.trans δ.toRingEquiv) := by
  obtain ⟨hQ, h1, h2, hc, ho, hW⟩ := hph
  have hd : ∀ a : L, δ (algebraMap L _ a) = algebraMap L _ a := fun a => δ.commutes a
  have hd' : ∀ a : L, δ.symm (algebraMap L _ a) = algebraMap L _ a := fun a => δ.symm.commutes a
  have hit : ∀ (m : ℕ) (x : L), (⇑(ph.trans δ.toRingEquiv))^[m] (algebraMap L _ x) =
      (⇑ph)^[m] (algebraMap L _ x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      obtain ⟨y, hy⟩ := h1 x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have : (ph.trans δ.toRingEquiv) (algebraMap L _ x) = algebraMap L _ y := by
        show δ (ph (algebraMap L _ x)) = _
        rw [hy, hd]
      rw [this, ih, hy]
  refine ⟨hQ, fun x => ?_, fun x => ?_, fun c => ?_, fun x => ?_, fun W => ?_⟩
  · obtain ⟨y, hy⟩ := h1 x
    exact ⟨y, by show δ (ph _) = _; rw [hy, hd]⟩
  · obtain ⟨y, hy⟩ := h2 x
    exact ⟨y, by show ph.symm (δ.symm _) = _; rw [hd', hy]⟩
  · show δ (ph _) = _
    rw [hc, ← map_pow, ← map_pow, hd]
  · simp only [hit]; exact ho x
  · have e : W.comap (ph.trans δ.toRingEquiv).toRingHom =
        (W.comap δ.toRingEquiv.toRingHom).comap ph.toRingHom := by
      ext x; simp only [ValuationSubring.mem_comap]; rfl
    have e2 : (W.comap δ.toRingEquiv.toRingHom).comap (algebraMap L _) = W.comap (algebraMap L _) := by
      ext x; simp only [ValuationSubring.mem_comap]
      show δ (algebraMap L _ x) ∈ W ↔ _
      rw [hd]
    have e3 : twOverSet k L S _ (W.comap δ.toRingEquiv.toRingHom) ↔ twOverSet k L S _ W := by
      unfold twOverSet; rw [e2]
    rw [e, ← hW, e3]

theorem phFix_tr {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (δ : towerGaloisGroup₂ k L A l S) {y : HPlace k L} (hy : CurveTraceFormula.phFix ph y) :
    CurveTraceFormula.phFix (ph.trans δ.toRingEquiv) y := by
  intro a b hab
  obtain ⟨b', hb'⟩ := hph.2.1 a
  have : b' = b := by
    apply (algebraMap L (twT k L A l S)).injective
    rw [← hab]; show _ = δ (ph _); rw [hb', δ.commutes]
  subst this
  exact hy a b' hb'

theorem conj_tr {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (al : towerGaloisGroup₂ k L A l S ≃* F) (e : E)
    (hc : ∀ σ σ', twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹) (δ : towerGaloisGroup₂ k L A l S) :
    ∀ σ σ', twIsConj (ph.trans δ.toRingEquiv) σ σ' →
      ((al σ' : F) : E) = ((al δ : E) * e) * (al σ : E) * ((al δ : E) * e)⁻¹ := by
  obtain ⟨α, -, -, hs⟩ := twistedFrobeniusConjBicontinuous_holds k L A l S Q ph hph
  intro σ σ' h
  have e1 : σ' = δ * α σ * δ⁻¹ := by
    apply AlgEquiv.ext; intro x
    rw [h x]
    show δ (ph (σ (ph.symm (δ.symm x)))) = δ ((α σ) (δ.symm x))
    rw [hs σ]
  rw [e1, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    hc σ (α σ) (hs σ)]
  group

end FrobeniusTranslateConjugation
end G
end PadicSections
