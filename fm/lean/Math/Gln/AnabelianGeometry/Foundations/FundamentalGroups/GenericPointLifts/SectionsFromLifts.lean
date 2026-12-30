import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.PushFromLifts

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def DeckConjugation {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (ph.symm.trans g.toRingEquiv).trans ph) (fun a => by
    obtain ⟨b, hb⟩ := hph a
    simp only [RingEquiv.trans_apply, hb, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes]
    rw [← hb, RingEquiv.apply_symm_apply])

theorem deckConjugation_conj {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : twIsConj ph g (DeckConjugation ph hph g) := fun _ => rfl

theorem deckConjugation_uniq {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g g' : towerGaloisGroup₂ k L A l S) (h : twIsConj ph g g') : g' = DeckConjugation ph hph g :=
  AlgEquiv.ext fun x => h x

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} {D : SdDatum l}
  {Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
  {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}

theorem cntSec_pushLift_of_isTameSection (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y)) (hLeviIwahoriFactorization : ∀ si : A ≃ₐ[L] A, (∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) →
      ∀ α ∈ InducedLiftAutomorphisms io D Φ si 1, ∃ j ∈ sdJ D, ∀ x, α x = j * x * j⁻¹) (hExt : ∀ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), ∃ si : A ≃ₐ[L] A, cntRes si g) (hNe : ∀ (si : A ≃ₐ[L] A) (h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), (InducedLiftAutomorphisms io D Φ si h).Nonempty)
    (hRestr : ∀ si : A ≃ₐ[L] A, ∃ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), cntRes si g)
    (z : ℕ → k) (c : ℕ) (ep : D.E → ZMod (l ^ c)) (ka : ZMod (l ^ c))
    (iz : HPlace k L → ZMod (l ^ c)) (thf : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) → towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
    (thR : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) → towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) → Prop) (hthR : ∀ g g', thR g g' → g' = thf g)
    (a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E))
    (hmem : ∀ si g, cntRes si g → a si ∈ InducedLiftAutomorphisms io D Φ si (thf g))
    (hT : IsTameSection D z c ep ka iz a) :
    cntSec D (PushLiftOfExtension (eb := eb) hExt hNe) eb z c ep ka thR iz := by
  have key : ∀ si : A ≃ₐ[L] A, ∃ e : D.E, ∀ g, cntRes si g →
      (∀ x, a si x = e * PushLiftOfExtension (eb := eb) hExt hNe (eb.symm g) x * e⁻¹) ∧
        eb (e : DatumQuotientGroup D) * g = thf g := by
    intro si
    obtain ⟨g, hg⟩ := hRestr si
    have hmem0 := pushLiftOfExtension_mem (eb := eb) hExt hNe (eb.symm g)
    have hsp0 := Classical.choose_spec (hExt (eb (eb.symm g)))
    generalize Classical.choose (hExt (eb (eb.symm g))) = s0 at hmem0 hsp0
    rw [ContinuousMulEquiv.apply_symm_apply] at hmem0 hsp0
    have hm := inducedLiftAutomorphisms_comp (hmem si g hg) (inducedLiftAutomorphisms_symm hmem0)
    have htriv : ∀ y : twT k L A l (∅ : Set (HPlace k L)), (si * s0⁻¹) (y : A) = (y : A) := by
      intro y
      have h1 : (s0⁻¹ : A ≃ₐ[L] A) (y : A) = ((g.symm y : twT k L A l (∅ : Set (HPlace k L))) : A) := by
        apply s0.injective
        show s0 (s0.symm (y : A)) = _
        rw [AlgEquiv.apply_symm_apply, ← hsp0, AlgEquiv.apply_symm_apply]
      rw [AlgEquiv.mul_apply, h1, ← hg, AlgEquiv.apply_symm_apply]
    obtain ⟨e, he, hβ⟩ := inducedLiftAutomorphisms_inner hRes hLeviIwahoriFactorization htriv hm
    refine ⟨e, fun g' hg' => ?_⟩
    obtain rfl := cntRes_unique hg hg'
    refine ⟨fun x => ?_, ?_⟩
    · have := hβ (PushLiftOfExtension (eb := eb) hExt hNe (eb.symm g) x)
      simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply] at this
      exact this
    · show eb (sdPi D e) * g = thf g
      rw [he, inv_mul_cancel_right]
  choose ee hee using key
  refine ⟨a, ee, hT.1, fun si g hg => ⟨fun x => (hee si g hg).1 x, fun g' hth => ?_⟩, hT.2.1, hT.2.2⟩
  rw [hthR g g' hth]
  exact (hee si g hg).2
end

end G
end PadicSections

end
