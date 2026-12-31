import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.UniqueExtensionToRoot

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace GaussRingExtensionUnique

open S3SpecCut

def GaussExtensionRootSeparation : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∀ Vet : ValuationSubring F, Gauss O C Vet →
    ∀ U : ValuationSubring (S3M Om F E p), U.comap (algebraMap F (S3M Om F E p)) = Vet →
    (∃ σ : MaximalProPGaloisGroup Om F E p, S3Push σ U ≠ U) →
    ∃ (w : S3M Om F E p) (h : F), w ^ p = algebraMap F (S3M Om F E p) h ∧
      (∀ u ∈ Vet, Vet.valuation (h - u ^ p) = 1) ∧
      (∀ τ : MaximalProPGaloisGroup Om F E p, S3Push τ U = U → τ w = w) ∧ ∃ σ : MaximalProPGaloisGroup Om F E p, σ w ≠ w

variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem stab_all [IsGalois F M] (hT : ValuationSubringsConjugate₂) (p : ℕ) (hp : p.Prime)
    (Vet : ValuationSubring F) (U : ValuationSubring M) (hU : U.comap (algebraMap F M) = Vet)
    (w : M) (h : F) (hw : w ^ p = algebraMap F M h)
    (hres : ∀ u ∈ Vet, Vet.valuation (h - u ^ p) = 1)
    (hfix : ∀ ρ : M ≃ₐ[F] M, (∀ x, ρ x ∈ U ↔ x ∈ U) → ρ w = w) (σ : M ≃ₐ[F] M) : σ w = w := by
  let U' : ValuationSubring M := U.comap σ.symm.toRingEquiv.toRingHom
  have hmem' : ∀ x, x ∈ U' ↔ σ.symm x ∈ U := fun x => Iff.rfl
  have hU' : U'.comap (algebraMap F M) = Vet := by
    rw [← hU]
    ext a
    change σ.symm (algebraMap F M a) ∈ U ↔ algebraMap F M a ∈ U
    rw [AlgEquiv.commutes]
  let K := IntermediateField.adjoin F ({w} : Set M)
  have hK : ∀ a : K, algebraMap K M a ∈ U ↔ algebraMap K M a ∈ U' := fun a =>
    RootUniqueValuationExtension.uniq p hp Vet h hres w hw U U' hU hU' (a : M) a.2
  have hGal : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  obtain ⟨τ, hτ⟩ := hT K M hGal U U' hK
  let ρ : M ≃ₐ[F] M := (τ.restrictScalars F).trans σ.symm
  have hρ : ∀ x, ρ x ∈ U ↔ x ∈ U := fun x => hτ x
  have hρw := hfix ρ hρ
  have hwK : w ∈ K := IntermediateField.mem_adjoin_simple_self F w
  have hτw : τ w = w := τ.commutes ⟨w, hwK⟩
  have e : ρ w = σ.symm w := by
    change σ.symm (τ w) = _
    rw [hτw]
  rw [hρw, eq_comm, AlgEquiv.symm_apply_eq] at e
  exact e.symm

theorem etUniq_of (hT : ValuationSubringsConjugate₂) (hS : GaussExtensionRootSeparation) : GaussRingUniqueExtensionToProPCover := by
  intro p g L Om F E _ _ _ _ _ _ _ _ fL C O fO hL Vet hG U₁ U₂ h₁ h₂
  have hH := hL.1
  have := S3Base.hypGalois hH
  have hGal : IsGalois F (S3M Om F E p) := S3Base.galois p
  have hstab : ∀ σ : MaximalProPGaloisGroup Om F E p, S3Push σ U₁ = U₁ := by
    by_contra hc
    push Not at hc
    obtain ⟨w, h, hw, hres, hfix, σ, hσ⟩ := hS p g L Om F E fL C O fO hL Vet hG U₁ h₁ hc
    apply hσ
    refine stab_all hT p hH.prime Vet U₁ h₁ w h hw hres (fun ρ hρ => hfix ρ ?_) σ
    ext x
    change ρ.symm x ∈ U₁ ↔ x ∈ U₁
    rw [← hρ, AlgEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := hT F (S3M Om F E p) hGal U₁ U₂ (fun a => by
    have e1 : algebraMap F (S3M Om F E p) a ∈ U₁ ↔ a ∈ Vet := by rw [← h₁]; rfl
    have e2 : algebraMap F (S3M Om F E p) a ∈ U₂ ↔ a ∈ Vet := by rw [← h₂]; rfl
    rw [e1, e2])
  have hpush : S3Push σ U₁ = U₂ := by
    ext x
    change σ.symm x ∈ U₁ ↔ x ∈ U₂
    rw [← hσ, AlgEquiv.apply_symm_apply]
  rw [← hpush, hstab σ]

end GaussRingExtensionUnique
end K
end PadicSections

end
