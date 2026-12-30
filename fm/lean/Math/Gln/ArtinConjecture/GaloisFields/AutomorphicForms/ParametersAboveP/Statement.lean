import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.DescentLocalUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)

theorem hF0 {B : Base} (D : Datum B) (A : F0 D) : D.F ≤ D.kF ⊔ A.M :=
  (le_sup_right : D.F ≤ B.E ⊔ D.F).trans le_sup_left

def Small {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) : Prop :=
  ∃ P : Ideal Zb, Lies P w' ∧ ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv

def EmbeddingCompatible {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] {K1 : Fld} [NumberField K1]
    (hK : D.F ≤ K1) {w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)} {w : RamanujanSelberg.Pl K1} (e : LocalCorrespondence.Ext (lf w') (lf w)) : Prop :=
  ∀ x : D.F, e.f (algebraMap ↥(D.kF ⊔ A.M) (lf w').K (IntermediateField.inclusion (hF0 D A) x)) =
    algebraMap K1 (lf w).K (IntermediateField.inclusion hK x)

def WeilDeligneUnramifiedSum : Prop := LocalCorrespondence.LLC → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n),
  (V.Unr ↔ ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ i, (U i).Unr) ∧
  (∀ V' : LocalCorrespondence.WD x n, LocalCorrespondence.WD.IsDual V V' → V'.Unr → V.Unr) ∧
  (V.Unr → ∃ a : Multiset ℂ, ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a)

def HkL : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
    ∃ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ),
      ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ (A.psiEta η)

def DescentAtPlacesAboveP : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights →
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
        ArtinGalois.Aut.HasFiniteLocalParameter r (w' j) χ (P' j) ∧ LocalCorrespondence.WD.IsRes (e j) (P' j) (U j) ∧ ∀ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v → PlaceLiesAbove (w' j) v) ∧
      ∀ j, Small A (w' j) ↔ (j = lastIndex₂ D ∧ (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w)

def CharP : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (P' : LocalCorrespondence.WD (lf w') 1),
    (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P' →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl (D.noR K1 h.1.1).K) (e : LocalCorrespondence.Ext (lf w') (lf w))
    (U : LocalCorrespondence.WD (lf w) 1), e.deg = 1 → EmbeddingCompatible A (D.noR K1 h.1.1).hFK e → LocalCorrespondence.WD.IsRes e P' U →
    (¬ Small A w' → U.Unr) ∧ (η = 1 → U.Unr) ∧
    (Small A w' → ∀ j (χa : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χa.μ = η.comp j →
      ∀ v : (D.noR K1 h.1.1).P, PlaceLiesAbove w v.1 → PlaceLiesAbove w' v.1 →
      (∀ e1 : LocalCorrespondence.Ext (lf v.1) (lf w), (letI := (D.noR K1 h.1.1).subfieldInclusion_algebra; e1.Over) → ∀ (x : (v.1.adicCompletionIntegers D.F)ˣ) (u : (lf w).Kˣ),
        e1.nm u = ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) →
          ChV (D := D.noR K1 h.1.1) a U u (B.iC (χa.χ v x))) ∧
      ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = (B.p : (lf w).K) → ChV (D := D.noR K1 h.1.1) a U x z →
        ‖B.iC.symm z‖ = (B.p : ℝ) ^ (∑ᶠ ι : {ι : K1 →+* Ql B.p // Ind ι w},
          (lamOf χa).a (rs (D.noR K1 h.1.1).hFK ι.1) (lastIndex₂ (D.noR K1 h.1.1))))
def N_join : Prop := HkL → DescentAtPlacesAboveP → CharP → WeilDeligneUnramifiedSum → ArtinGalois.Fam.DescentsToralLevelZero.DescentLocalPropertiesOfWeights
def DescentAtPlacesAbovePReduction : Prop := ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights → DescentAtPlacesAboveP
end ArtinGalois.Fam.DescentLocalUnramified
