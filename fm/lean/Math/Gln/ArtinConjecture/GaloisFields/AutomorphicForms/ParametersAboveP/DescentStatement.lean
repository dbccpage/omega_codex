import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ConclusionStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.DescentLocalUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open scoped Pointwise

def DescP2 : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights →
  ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP → AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (φ1 : RamanujanSelberg.G K1 D.N → ℂ), A.IsDescE η K1 φ1 →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ w : RamanujanSelberg.Pl K1, (B.p : 𝓞 K1) ∈ w.asIdeal →
  ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ1 V → (∃ U : Fin D.N → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V) ∧
    ∀ V', ((D.noR K1 h.1.1).AbP w → V' = V) → (¬ (D.noR K1 h.1.1).AbP w → LocalCorrespondence.WD.IsDual V V') →
    ∃ (U : Fin D.N → LocalCorrespondence.WD (lf w) 1) (w' : Fin D.N → RamanujanSelberg.Pl ↥(D.kF ⊔ A.M))
      (e : ∀ j, LocalCorrespondence.Ext (lf (w' j)) (lf w)) (P' : ∀ j, LocalCorrespondence.WD (lf (w' j)) 1),
      LocalCorrespondence.WD.IsSum U 0 V' ∧
      (∀ j, (e j).deg = 1 ∧ EmbeddingCompatible A (D.noR K1 h.1.1).hFK (e j) ∧ (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (w' j).asIdeal ∧
        ArtinGalois.Aut.HasFiniteLocalParameter r (w' j) χ (P' j) ∧ LocalCorrespondence.WD.IsRes (e j) (P' j) (U j) ∧ (∀ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v → PlaceLiesAbove (w' j) v) ∧
        ∀ P, Lies P (w' j) → ¬ ArtinGalois.Data.LieOverSamePlace A.Gv P (A.c0 • A.Pv)) ∧
      ∀ j, Small A (w' j) ↔ (j = lastIndex₂ D ∧ (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w)

def CharP2 : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (P' : LocalCorrespondence.WD (lf w') 1),
    (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P' →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl (D.noR K1 h.1.1).K) (e : LocalCorrespondence.Ext (lf w') (lf w))
    (U : LocalCorrespondence.WD (lf w) 1), e.deg = 1 → EmbeddingCompatible A (D.noR K1 h.1.1).hFK e → LocalCorrespondence.WD.IsRes e P' U →
    (¬ Small A w' → (∀ P, Lies P w' → ¬ ArtinGalois.Data.LieOverSamePlace A.Gv P (A.c0 • A.Pv)) → U.Unr) ∧ (η = 1 → U.Unr) ∧
    (Small A w' → ∀ j (χa : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χa.μ = η.comp j →
      ∀ v : (D.noR K1 h.1.1).P, PlaceLiesAbove w v.1 → PlaceLiesAbove w' v.1 →
      (∀ e1 : LocalCorrespondence.Ext (lf v.1) (lf w), (letI := (D.noR K1 h.1.1).subfieldInclusion_algebra; e1.Over) → ∀ (x : (v.1.adicCompletionIntegers D.F)ˣ) (u : (lf w).Kˣ),
        e1.nm u = ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) →
          ChV (D := D.noR K1 h.1.1) a U u (B.iC (χa.χ v x))) ∧
      ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = (B.p : (lf w).K) → ChV (D := D.noR K1 h.1.1) a U x z →
        ‖B.iC.symm z‖ = (B.p : ℝ) ^ (∑ᶠ ι : {ι : K1 →+* Ql B.p // Ind ι w},
          (lamOf χa).a (rs (D.noR K1 h.1.1).hFK ι.1) (lastIndex₂ (D.noR K1 h.1.1))))
def ParametersAbovePDescentReduction : Prop := ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights → ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP →
  HkL → DescP2 → CharP2 → WeilDeligneUnramifiedSum → ArtinGalois.Fam.DescentsToralLevelZero.DescentLocalPropertiesOfWeights
end ArtinGalois.Fam.DescentLocalUnramified
