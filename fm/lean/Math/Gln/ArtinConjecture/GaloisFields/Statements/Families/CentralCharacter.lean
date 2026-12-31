import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8_cen
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

def Frob [CanP] : Prop := AllF fun B D _ _ _ 𝓕 =>
  ∀ χ x Fs, 𝓕.Appr χ x Fs → (∃ ρ : ℕ → Rep B.p 1, ∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) ∧
    ∀ ρ : ℕ → Rep B.p 1, (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    ∀ (w : ℕ → RamanujanSelberg.Pl D.K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat), Off D w →
      (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) →
      Tendsto (fun n => (ρ n (f n)⁻¹).val 0 0) NatHyperfilter₂ (𝓝 (x ((-1) ^ D.N * (𝓕.FamilyHeckePolynomial w).coeff D.N)))
def N_Frob : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → Frob

def Lim [CanP] : Prop := AllF fun B D _ _ _ 𝓕 =>
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
    ∃ l : FamilyThroughAnchor.GaloisSubgroupOfK D →* (Ql B.p)ˣ, (∃ U : OpenSubgroup (FamilyThroughAnchor.GaloisSubgroupOfK D), ∀ g ∈ U, l g = 1) ∧
      (∀ g : FamilyThroughAnchor.GaloisSubgroupOfK D, g.1 ∈ ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D) → l g = 1) ∧
      ∀ (s : ℕ → AbsGaloisRat) (g : FamilyThroughAnchor.GaloisSubgroupOfK D), (∀ n, s n ∈ Gal D.K) → g.1 = ArtinSoluble.ofSeq B.p s →
        Tendsto (fun n => (ρ n (s n)).val 0 0) NatHyperfilter₂ (𝓝 (l g : Ql B.p))
def N_Lim : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → Frob → Lim

def Cheb : Prop := ∀ (B : Base) (D : Datum B), D.SatisfiesStandingConditions → D.IsGal → ∀ g : FamilyThroughAnchor.GaloisSubgroupOfK D,
  ∃ (w : ℕ → RamanujanSelberg.Pl D.K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat) (g' : FamilyThroughAnchor.GaloisSubgroupOfK D), Off D w ∧
    (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) ∧ g'.1 = ArtinSoluble.ofSeq B.p (fun n => (f n)⁻¹) ∧
    g.1⁻¹ * g'.1 ∈ ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D)

def Units [CanP] : Prop := AllF fun B D c _ φ0 𝓕 =>
  (∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∈ w.asIdeal → UnrAt w φ0) →
  ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl D.K) (i : Qb →+* (lf w).Kb) (u : (lf w).W) (s : AbsGaloisRat),
    (B.p : 𝓞 D.K) ∈ w.asIdeal → RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s →
    s ∈ Gal D.K ∧ (¬ D.LiesAbovePlaceSet₂ D.P w → Tendsto (fun n => (ρ n s).val 0 0) NatHyperfilter₂ (𝓝 1)) ∧
    ∀ (v : D.P) (e : LocalCorrespondence.Ext (lf v.1) (lf w)) (y : (v.1.adicCompletionIntegers D.F)ˣ), e.Over →
      e.nm (ar (lf w) u : (lf w).Kˣ) = (y : v.1.adicCompletionIntegers D.F) →
      Tendsto (fun n => (ρ n s).val 0 0) NatHyperfilter₂ (𝓝 (x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (ArtinSoluble.Iwasawa.of c.O
        (QuotientGroup.mk (atv v (if D.AbP w then y else y⁻¹)), 1)))))
def N_Units : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → Units

def N_join : Prop := N_Frob → N_Lim → Cheb → N_Units → N_F8_2b
end ArtinGalois.Fam.F8_cen
