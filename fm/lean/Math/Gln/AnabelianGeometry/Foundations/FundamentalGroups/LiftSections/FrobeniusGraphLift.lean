import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.FrobeniusGraphNotGeneric
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.ConstantPointPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.SectionsFromLifts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def FrobeniusConjRestrict (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (si : A ≃ₐ[L] A) :
    towerGaloisGroup₂ k L A l S :=
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  DeckConjugation ph hph (AlgEquiv.restrictNormalHom (twT k L A l S) si)

theorem frobeniusConjRestrict_res (ph : twT k L A l S ≃+* twT k L A l S)
    (_hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (si : A ≃ₐ[L] A) :
    haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
    cntRes si (AlgEquiv.restrictNormalHom (twT k L A l S) si) := by
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  intro y
  exact AlgEquiv.restrictNormal_commutes si (twT k L A l S) y

theorem frobeniusConjRestrict_mul (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (si si' : A ≃ₐ[L] A) :
    FrobeniusConjRestrict ph hph (si * si') = FrobeniusConjRestrict ph hph si * FrobeniusConjRestrict ph hph si' := by
  ext x
  simp [FrobeniusConjRestrict, DeckConjugation, map_mul]

theorem frobeniusConjRestrict_apply (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (si : A ≃ₐ[L] A)
    (y : twT k L A l S) :
    ((ph.symm ((FrobeniusConjRestrict ph hph si).symm y) : twT k L A l S) : A) =
      si.symm ((ph.symm y : twT k L A l S) : A) := by
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  set w := ph.symm ((FrobeniusConjRestrict ph hph si).symm y)
  have e1 : ph (AlgEquiv.restrictNormalHom (twT k L A l S) si w) = y := by
    have := AlgEquiv.apply_symm_apply (FrobeniusConjRestrict ph hph si) y
    rw [← this]
    simp [w, FrobeniusConjRestrict, DeckConjugation]
  have e2 : (AlgEquiv.restrictNormalHom (twT k L A l S) si w) = ph.symm y := by
    rw [← e1, RingEquiv.symm_apply_apply]
  have e3 := frobeniusConjRestrict_res ph hph si w
  rw [e2] at e3
  rw [e3, AlgEquiv.symm_apply_apply]

end

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Algebra k A] [IsScalarTower k L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

theorem exists_isPairLift_frobeniusConjRestrict_stabilizing (hExt : TowerAutomorphismExtension) (hPt : TowerPlacesOverPoints) (hB : IsBaseChangeFunctionField k L A F)
    (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hlk : (l : k) ≠ 0)
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {Q : ℕ} {ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l (∅ : Set (HPlace k L))}
    (hph : twFrob Q ph) {Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hW : ∀ y, Wx.1.valuation (io y - algebraMap F _ (algebraMap A F
      (((ph.symm y : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q))) < 1)
    (si : A ≃ₐ[L] A) :
    ∃ τ, IsPairLift io si (FrobeniusConjRestrict ph hph.2.2.1 si) τ ∧ ∀ m, τ m ∈ Wx.1 ↔ m ∈ Wx.1 := by
  set g' := FrobeniusConjRestrict ph hph.2.2.1 si
  have hk : ∀ c : k, si (algebraMap k A c) = algebraMap k A c := by
    intro c; rw [IsScalarTower.algebraMap_apply k L A]; exact si.commutes _
  obtain ⟨τ0, h1, h2⟩ := (hExt k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio
    si.toRingEquiv g'.toRingEquiv (fun a => ⟨a, si.commutes a, g'.commutes a⟩)
    (fun a => ⟨a, by rw [RingEquiv.symm_apply_eq]; exact (si.commutes a).symm,
      by rw [RingEquiv.symm_apply_eq]; exact (g'.commutes a).symm⟩)
    (fun c => ⟨c, hk c⟩)
    (fun c => ⟨c, by rw [RingEquiv.symm_apply_eq]; exact (hk c).symm⟩)
    (fun V hV => by simp at hV)).1
  have hτ0 : IsPairLift io si g' τ0 := ⟨fun y => h1 y, fun b => h2 b⟩
  obtain ⟨xi, hxi, hxik⟩ := exists_ringHom_eq_frobenius_symm_pow hB.1 hph
  have hW' : ∀ y, Wx.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1 := by
    intro y; rw [hxi]; exact hW y
  refine isPairLift_keepW hτ0 Wx (fun W' hW'e => ?_)
  obtain ⟨-, huniq⟩ := (hPt k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio).1 xi hxik
  refine huniq W' Wx (fun y => ?_) hW'
  have hv : W'.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1 ↔
      Wx.1.valuation (τ0.symm (io y - algebraMap F _ (algebraMap A F (xi y)))) < 1 := by
    rw [hW'e]; exact placeComapAut_comap_lt Wx.1 τ0.symm _
  rw [hv, map_sub, isPairLift_A hτ0]
  have e1 : τ0.symm (io y) = io (g'.symm y) := by
    rw [RingEquiv.symm_apply_eq, hτ0.1, AlgEquiv.apply_symm_apply]
  have e2 : si.symm (xi y) = xi (g'.symm y) := by
    rw [hxi, hxi, frobeniusConjRestrict_apply, map_pow]
  rw [e1, e2]
  exact hW' _

end

end G
end PadicSections

end
