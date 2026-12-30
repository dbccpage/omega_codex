import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaTowers
import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.Specialization
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf)
open ArtinGalois.ZV (AllSl)
open ArtinGalois.HidaLevelTowers (IsPtBC)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HidaTowerLayers
section concl
variable [CanP]
def TowHidaK : Prop := AllSl fun J D c A 𝔊 _ 𝓕 _ b _ Bz => ∀ (R : Reached D A), R.m = 0 → ∀ (star : Bool) (S : Set (Place J.p))
  (S' T' : ℕ → Set QPlace), IsLevel R.L S → ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S → IsSetSeq S S' →
  (∀ᶠ m in NatHyperfilter, Bz.IsModulus star (Gal (R.F R.m m)) (S' m) (T' m)) →
  ∃ (G : ℕ → Geo Bz star ∅) (tow : ∀ m, ArtinGalois.ZZ.Tower (G m)),
    (∀ᶠ m in NatHyperfilter, (G m).G = Gal (R.F R.m m) ∧ (G m).S = S' m ∧ (G m).T = T' m) ∧
    ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) →
      ∀ᶠ m in NatHyperfilter, ∃ ι : (tow m).Lim →+* (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ι.Finite ∧
        (∀ Yn π', IsPtBC 𝓕 R Z m (Zn m) Yn π' →
          ∃ j, ∃ y' : ((tow m).D j).R →+* ℂ_[J.p], ∃ ev : WittExtendedSubring (G m).O ⊗[(G m).O] ((tow m).D j).R →+* ℂ_[J.p],
            ((tow m).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a : (tow m).Lim, Yn (ι a) = ev (a.1 j)) ∧
        ∀ v ∉ (G m).S, ∀ i, ∃ h : (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', IsPtBC 𝓕 R Z m (Zn m) Yn π' →
          Yn h = (π'.H Bz.ι v).coeff i
end concl
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn →
  ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → TowHidaK
def TowHidaN : Prop := ∀ [CanP], TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees →
  ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.ToralBaseChangeIsForm → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.HidaLevelTowers.TowHida
end ArtinGalois.HidaTowerLayers
