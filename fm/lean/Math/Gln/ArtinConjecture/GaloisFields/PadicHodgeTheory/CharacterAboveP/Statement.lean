import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.DescentStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.CharacterUnramifiedAtP
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalUnramified
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)

def CharUnr : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (P' : LocalCorrespondence.WD (lf w') 1),
    (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P' →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl (D.noR K1 h.1.1).K) (e : LocalCorrespondence.Ext (lf w') (lf w))
    (U : LocalCorrespondence.WD (lf w) 1), e.deg = 1 → EmbeddingCompatible A (D.noR K1 h.1.1).hFK e → LocalCorrespondence.WD.IsRes e P' U →
    (¬ Small A w' → (∀ P, Lies P w' → ¬ ArtinGalois.Data.LieOverSamePlace A.Gv P (A.c0 • A.Pv)) → U.Unr) ∧ (η = 1 → U.Unr)

def SmallUnits : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (P' : LocalCorrespondence.WD (lf w') 1),
    (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P' →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl (D.noR K1 h.1.1).K) (e : LocalCorrespondence.Ext (lf w') (lf w))
    (U : LocalCorrespondence.WD (lf w) 1), e.deg = 1 → EmbeddingCompatible A (D.noR K1 h.1.1).hFK e → LocalCorrespondence.WD.IsRes e P' U →
    Small A w' → ∀ j (χa : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χa.μ = η.comp j →
      ∀ v : (D.noR K1 h.1.1).P, PlaceLiesAbove w v.1 → PlaceLiesAbove w' v.1 →
      (∀ e1 : LocalCorrespondence.Ext (lf v.1) (lf w), (letI := (D.noR K1 h.1.1).subfieldInclusion_algebra; e1.Over) → ∀ (x : (v.1.adicCompletionIntegers D.F)ˣ) (u : (lf w).Kˣ),
        e1.nm u = ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) →
          ChV (D := D.noR K1 h.1.1) a U u (B.iC (χa.χ v x)))

def SmallVal : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (P' : LocalCorrespondence.WD (lf w') 1),
    (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P' →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl (D.noR K1 h.1.1).K) (e : LocalCorrespondence.Ext (lf w') (lf w))
    (U : LocalCorrespondence.WD (lf w) 1), e.deg = 1 → EmbeddingCompatible A (D.noR K1 h.1.1).hFK e → LocalCorrespondence.WD.IsRes e P' U →
    Small A w' → ∀ j (χa : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χa.μ = η.comp j →
      ∀ v : (D.noR K1 h.1.1).P, PlaceLiesAbove w v.1 → PlaceLiesAbove w' v.1 →
      ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = (B.p : (lf w).K) → ChV (D := D.noR K1 h.1.1) a U x z →
        ‖B.iC.symm z‖ = (B.p : ℝ) ^ (∑ᶠ ι : {ι : K1 →+* Ql B.p // Ind ι w},
          (lamOf χa).a (rs (D.noR K1 h.1.1).hFK ι.1) (lastIndex₂ (D.noR K1 h.1.1)))



def N_join : Prop := CharUnr → SmallUnits → SmallVal → ArtinGalois.Fam.DescentLocalUnramified.CharP2
end ArtinGalois.Fam.CharacterUnramifiedAtP
