import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.PushFromGenericPoint

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {S : Set (HPlace k L)}

omit [Algebra k A] [IsScalarTower k L A] in
theorem ringEquiv_algebraMap_eq_of_extends_towerAut (g : towerGaloisGroup₂ k L A l S) (si : A ≃+* A)
    (hsiT : ∀ y : twT k L A l S, si (y : A) = (g y : A)) (a : L) :
    si (algebraMap L A a) = algebraMap L A a := by
  have h1 : ((algebraMap L (twT k L A l S) a : twT k L A l S) : A) = algebraMap L A a := rfl
  rw [← h1, hsiT, AlgEquiv.commutes]

theorem exists_generic_lift_conj (hExt : TowerAutomorphismExtension) (hCompactAbelianCharacterExtension : AutExtendsToAlgClosure) (hKeepF : LiftPreservesFunctionField)
    (hAd : GaloisConjHomeomorphism) (hIner : FrobeniusActionOnInertia) (hFB : IsBaseChangeFunctionField k L A F) (hAAc : IsAlgClosed AA)
    (hAAa : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hSf : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hioL : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (Wη : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S))
    (hWη : ∀ y : twT k L A l S, Wη.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1)
    (g : towerGaloisGroup₂ k L A l S) :
    ∃ (si : A ≃+* A) (ta : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
      (c : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)),
      IsLiftToGenericTower io si g.toRingEquiv ta ∧ (∀ y : twT k L A l S, si (y : A) = (g y : A)) ∧
      (∀ m, ta m ∈ Wη.1 ↔ m ∈ Wη.1) ∧ (∀ γ, twIsConj ta γ (c γ)) ∧
      (∀ γ, γ ∈ twStab Wη → c γ = γ) ∧ (g = 1 → ∀ γ, c γ = γ) := by
  by_cases hg : g = 1
  · subst hg
    exact ⟨RingEquiv.refl A, RingEquiv.refl _, ContinuousMulEquiv.refl _, ⟨fun y => rfl, fun b => rfl⟩,
      fun y => rfl, fun m => Iff.rfl, fun γ m => rfl, fun γ _ => rfl, fun _ γ => rfl⟩
  have : IsAlgClosed A := hFB.2.2.1
  have : Algebra.IsAlgebraic L A := hFB.2.2.2.1
  have : Algebra.IsAlgebraic (twT k L A l S) A := Algebra.IsAlgebraic.tower_top (K := L) _
  obtain ⟨si, hsi⟩ := hCompactAbelianCharacterExtension (twT k L A l S) A hFB.2.2.1 this g.toRingEquiv
  have hsiT : ∀ y : twT k L A l S, si (y : A) = (g y : A) := fun y => hsi y
  have hsiL := ringEquiv_algebraMap_eq_of_extends_towerAut g si hsiT
  have hsiL' : ∀ a : L, si.symm (algebraMap L A a) = algebraMap L A a := fun a =>
    (RingEquiv.symm_apply_eq si).2 (hsiL a).symm
  obtain ⟨-, hext2⟩ := hExt k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL si g.toRingEquiv
    (fun a => ⟨a, hsiL a, g.commutes a⟩) (fun a => ⟨a, hsiL' a, g.symm.commutes a⟩)
    (fun c => ⟨c, by rw [IsScalarTower.algebraMap_apply k L A, hsiL]⟩)
    (fun c => ⟨c, by rw [IsScalarTower.algebraMap_apply k L A, hsiL']⟩)
    (fun V hV V' hVV => by
      have : V' = V := Subtype.ext (by ext a; exact (hVV a a (hsiL a)).symm)
      rw [this]; exact hV)
  obtain ⟨ta, hta_io, hta_A, hta_W⟩ := hext2 (fun y => (hsiT y).symm) Wη hWη
  obtain ⟨hF1, hF2⟩ := hKeepF k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL si g.toRingEquiv ta
    (fun a => ⟨a, g.commutes a⟩) (fun a => ⟨a, g.symm.commutes a⟩) hta_io hta_A
  obtain ⟨c, hc⟩ := hAd F _ ta hF1 hF2
  have hI := hIner k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL 1 ⟨0, by simp⟩ si
    (fun c => by rw [pow_one, IsScalarTower.algebraMap_apply k L A, hsiL]) ta hF1 hF2 hta_A Wη hWη hta_W
  exact ⟨si, ta, c, ⟨hta_io, hta_A⟩, hsiT, hta_W, fun γ m => hc γ m,
    fun γ hγ => by simpa using hI γ (c γ) hγ (fun m => hc γ m), fun h => absurd h hg⟩

end G
end PadicSections
