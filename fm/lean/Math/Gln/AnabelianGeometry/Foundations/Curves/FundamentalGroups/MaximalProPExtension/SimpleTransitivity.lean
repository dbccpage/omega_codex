import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.NormalSubgroup
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlacesSimplyTransitive

theorem le_iff {M E : Type} [Field M] [Field E] [Algebra M E] (W : ValuationSubring M)
    (WE : ValuationSubring E) (h : ∀ x : M, algebraMap M E x ∈ WE ↔ x ∈ W) (x y : M) :
    WE.valuation (algebraMap M E x) ≤ WE.valuation (algebraMap M E y) ↔
      W.valuation x ≤ W.valuation y := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := by
        apply (algebraMap M E).injective
        simpa using hc.symm
      exact ⟨0, by simp [hx]⟩
    · have hy' : algebraMap M E y ≠ 0 := by simpa using hy
      have hmem : x / y ∈ W := by
        rw [← h]
        have e : algebraMap M E (x / y) = (c : E) := by
          rw [map_div₀, ← hc]
          field_simp
        rw [e]
        exact c.2
      exact ⟨⟨x / y, hmem⟩, div_mul_cancel₀ x hy⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨algebraMap M E c, (h c).2 c.2⟩, by simp only [← hc, map_mul]⟩

theorem val_eq_iff {M E : Type} [Field M] [Field E] [Algebra M E] (W : ValuationSubring M)
    (WE : ValuationSubring E) (h : ∀ x : M, algebraMap M E x ∈ WE ↔ x ∈ W) (x y : M) :
    WE.valuation (algebraMap M E x) = WE.valuation (algebraMap M E y) ↔
      W.valuation x = W.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, le_iff W WE h, le_iff W WE h]

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] {p : ℕ}

theorem over_of {V : B.HPlace Om F} {W : ValuationSubring (S3M Om F E p)} (hW : W ∈ S3Above p V)
    {WE : ValuationSubring E}
    (hWE : ∀ x : S3M Om F E p, algebraMap (S3M Om F E p) E x ∈ WE ↔ x ∈ W) :
    WE ∈ S3Over Om F E := by
  have key : ∀ a : F, algebraMap F E a ∈ WE ↔ a ∈ V.1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F (S3M Om F E p) E]
    exact (hWE _).trans (hW a)
  refine ⟨fun c => (key _).2 (V.2.1 c), ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact V.2.2 (top_unique fun a _ => hc a)
  exact ⟨a, fun h' => ha ((key a).1 h')⟩

theorem fix_eq_one [IsGalois F E] (hT : ValuationSubringsConjugate₂) {V : B.HPlace Om F}
    {W : ValuationSubring (S3M Om F E p)} (hW : W ∈ S3Above p V) (σ : MaximalProPGaloisGroup Om F E p)
    (hσ : S3Push σ W = W) : σ = 1 := by
  obtain ⟨WE, hWE⟩ := PlaceExtensionExistence.ext_exists (F := S3M Om F E p) (K := E) W
  have hsW : ∀ x : S3M Om F E p, σ.symm x ∈ W ↔ x ∈ W := by
    intro x
    have h3 : x ∈ S3Push σ W ↔ x ∈ W := by rw [hσ]
    exact h3
  let τ : E ≃ₐ[F] E := σ.liftNormal E
  have hτ : ∀ x : S3M Om F E p, τ (algebraMap _ E x) = algebraMap _ E (σ x) :=
    fun x => σ.liftNormal_commutes E x
  have hτs : ∀ x : S3M Om F E p, τ.symm (algebraMap _ E x) = algebraMap _ E (σ.symm x) := by
    intro x
    rw [AlgEquiv.symm_apply_eq, hτ, AlgEquiv.apply_symm_apply]
  let WE' : ValuationSubring E := WE.comap τ.symm.toRingEquiv.toRingHom
  have hWE' : ∀ x : S3M Om F E p, algebraMap _ E x ∈ WE' ↔ x ∈ W := by
    intro x
    change τ.symm (algebraMap _ E x) ∈ WE ↔ _
    rw [hτs, hWE, hsW]
  obtain ⟨ρ, hρ⟩ := hT (S3M Om F E p) E inferInstance WE WE'
    (fun a => (hWE a).trans (hWE' a).symm)
  let κ : E ≃ₐ[F] E := (ρ.restrictScalars F).trans τ.symm
  have hκ : κ ∈ S3Stab F E WE := fun x => hρ x
  have hN := S3Base.stab_le p (over_of hW hWE) hκ
  have hfix : ∀ x : S3M Om F E p, σ.symm x = x := by
    intro x
    have h1 : κ (algebraMap _ E x) = algebraMap _ E x :=
      (IntermediateField.mem_fixedField_iff _ _).1 x.2 κ hN
    have h2 : κ (algebraMap _ E x) = τ.symm (algebraMap _ E x) := by
      change τ.symm (ρ (algebraMap _ E x)) = _
      rw [ρ.commutes]
    rw [h2, hτs] at h1
    exact (algebraMap _ E).injective h1
  ext x
  have h := hfix (σ x)
  rw [AlgEquiv.symm_apply_apply] at h
  rw [AlgEquiv.one_apply, ← h]

theorem tr [IsGalois F E] [IsGalois F (S3M Om F E p)] (hT : ValuationSubringsConjugate₂) {V : B.HPlace Om F}
    {W₁ W₂ : ValuationSubring (S3M Om F E p)} (h₁ : W₁ ∈ S3Above p V) (h₂ : W₂ ∈ S3Above p V) :
    ∃! σ : MaximalProPGaloisGroup Om F E p, S3Push σ W₁ = W₂ := by
  obtain ⟨σ, hσ⟩ := hT F (S3M Om F E p) inferInstance W₁ W₂ (fun a => (h₁ a).trans (h₂ a).symm)
  have hpush : S3Push σ W₁ = W₂ := by
    ext x
    change σ.symm x ∈ W₁ ↔ x ∈ W₂
    rw [← hσ, AlgEquiv.apply_symm_apply]
  refine ⟨σ, hpush, fun τ hτ => ?_⟩
  have hτ' : ∀ y, τ.symm y ∈ W₁ ↔ y ∈ W₂ := by
    intro y
    rw [← hτ]
    exact Iff.rfl
  have hρ : S3Push (τ.trans σ.symm) W₁ = W₁ := by
    ext x
    change (τ.trans σ.symm).symm x ∈ W₁ ↔ x ∈ W₁
    rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, hτ', hσ]
  have h1 := fix_eq_one hT h₁ _ hρ
  ext x
  have h2 : (τ.trans σ.symm) x = x := by rw [h1]; rfl
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq] at h2
  exact congrArg Subtype.val h2

theorem ram [IsGalois F E] (hI : DecompositionFieldValueGroup) {V : B.HPlace Om F}
    {W : ValuationSubring (S3M Om F E p)} (hW : W ∈ S3Above p V) (a : S3M Om F E p) :
    ∃ b : F, W.valuation a = W.valuation (algebraMap F (S3M Om F E p) b) := by
  obtain ⟨WE, hWE⟩ := PlaceExtensionExistence.ext_exists (F := S3M Om F E p) (K := E) W
  have hov := over_of hW hWE
  obtain ⟨b, hb⟩ := hI F E inferInstance WE (algebraMap _ E a) (fun κ hκ =>
    (IntermediateField.mem_fixedField_iff _ _).1 a.2 κ (S3Base.stab_le p hov hκ))
  refine ⟨b, ?_⟩
  rw [← val_eq_iff W WE hWE, ← IsScalarTower.algebraMap_apply]
  exact hb

theorem isGalois_algebraicClosure_functionField {g : ℕ} {f : Om[X]} {C : KCurve Om F f} (h : SmoothCurveCharZeroSetting E p g C) : IsGalois F E := by
  haveI : CharZero Om := h.char0
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap Om F).injective
  haveI : IsAlgClosure F E := ⟨h.closedE, h.alg⟩
  exact IsAlgClosure.isGalois F E

end PlacesSimplyTransitive

theorem simplyTransitiveOnPlacesAbove_of (hT : ValuationSubringsConjugate₂) : SimplyTransitiveOnPlacesAbove := by
  intro p g Om F E _ _ _ _ _ f C h V W₁ h₁ W₂ h₂
  have : IsGalois F E := S3Base.hypGalois h
  have : IsGalois F (S3M Om F E p) := S3Base.galois p
  exact PlacesSimplyTransitive.tr hT h₁ h₂

theorem proPCoverUnramified_of (hI : DecompositionFieldValueGroup) : ProPCoverUnramified := by
  intro p g Om F E _ _ _ _ _ f C h V W hW a
  have := PlacesSimplyTransitive.isGalois_algebraicClosure_functionField h
  exact PlacesSimplyTransitive.ram hI hW a

end K
end PadicSections

end
