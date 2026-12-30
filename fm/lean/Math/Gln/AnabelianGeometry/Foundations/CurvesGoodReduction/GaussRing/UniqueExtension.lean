import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.ExtensionToTower
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.GaussRingUniqueExtension
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField

noncomputable section

namespace PadicSections
namespace V

def GaussExtensionKummerSeparation : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring L), TowRes_IsOf j O →
    ∀ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
      (G : GoodRed L O FL Fb), G.NoDefect →
    ∀ Vet : ValuationSubring F, IsGaussRingAtEmbedding j G.A Vet →
    ∀ U : ValuationSubring (TowerField₂ L F E p), U.comap (algebraMap F (TowerField₂ L F E p)) = Vet →
    (∃ σ : TowGrp L F E p, K.S3Push σ U ≠ U) →
    ∃ (w : TowerField₂ L F E p) (h : F), w ^ p = algebraMap F (TowerField₂ L F E p) h ∧
      (∀ u ∈ Vet, Vet.valuation (h - u ^ p) = 1) ∧
      (∀ τ : TowGrp L F E p, K.S3Push τ U = U → τ w = w) ∧ ∃ σ : TowGrp L F E p, σ w ≠ w

theorem gaussRing_extension_unique_of_separation (hS : GaussExtensionKummerSeparation) : GaussRingTowerExtensionUnique := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp hp2 q hq j hqp O hO Fb _ _ G hND Vet hV U₁ U₂ h₁ h₂
  haveI : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure L) F).injective
  haveI : IsAlgClosure F E := ⟨hT.closedE, hT.alg⟩
  haveI : IsGalois F E := IsAlgClosure.isGalois F E
  haveI hGal : IsGalois F (TowerField₂ L F E p) := K.S3Base.galois p
  have hstab : ∀ σ : TowGrp L F E p, K.S3Push σ U₁ = U₁ := by
    by_contra hc
    push Not at hc
    obtain ⟨w, h, hw, hres, hfix, σ, hσ⟩ :=
      hS L FL F E hT p hp hp2 q hq j hqp O hO Fb _ _ G hND Vet hV U₁ h₁ hc
    apply hσ
    refine K.GaussRingExtensionUnique.stab_all K.valuationSubringsConjugate_holds₂ p hp Vet U₁ h₁ w h hw hres
      (fun ρ hρ => hfix ρ ?_) σ
    ext x
    change ρ.symm x ∈ U₁ ↔ x ∈ U₁
    rw [← hρ, AlgEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := K.valuationSubringsConjugate_holds₂ F (TowerField₂ L F E p) hGal U₁ U₂ (fun a => by
    have e1 : algebraMap F (TowerField₂ L F E p) a ∈ U₁ ↔ a ∈ Vet := by rw [← h₁]; rfl
    have e2 : algebraMap F (TowerField₂ L F E p) a ∈ U₂ ↔ a ∈ Vet := by rw [← h₂]; rfl
    rw [e1, e2])
  have hpush : K.S3Push σ U₁ = U₂ := by
    ext x
    change σ.symm x ∈ U₁ ↔ x ∈ U₂
    rw [← hσ, AlgEquiv.apply_symm_apply]
  rw [← hpush, hstab σ]

end V
end PadicSections
