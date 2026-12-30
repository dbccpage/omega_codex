import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLemmas
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.InducedDeterminant
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
def DetOne : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => ∀ m : ℕ, ∃ (φ1' : Fam K) (φ1 : Fam F), φ1'.n = m ∧
  (∀ u, (φ1'.fin u).N = 0 ∧ ∀ g, (φ1'.fin u).ρ g = 1) ∧
  (∀ w hw, φ1'.re w hw = Multiset.replicate m ((Sum.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))) ∧
  (∀ w hw, φ1'.co w hw = Multiset.replicate m ((0 : ℤ), (0 : ℂ))) ∧ Ind φ1' φ1 ∧ HasAutomorphicDeterminant r φ1
def HeckeCharacterRestriction₂ : Prop := AllExt fun F K _ _ _ _ _ => ∀ χ' : (RamanujanSelberg.Ad K)ˣ →* Circle, IsUnitaryHeckeCharacter₇ χ' → ∃ (ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K), Continuous ι ∧
  (∀ y : F, ι (algebraMap F _ y) = algebraMap K _ (algebraMap F K y)) ∧
  (∀ (a : RamanujanSelberg.Ad F) (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (u.under (𝓞 F))) (LocalCorrespondence.lf u)), e.Over → (ι a).2 u = e.f (a.2 (u.under (𝓞 F)))) ∧
  (∀ (a : RamanujanSelberg.Ad F) (u : InfinitePlace K) (f : (u.comap (algebraMap F K)).Completion →+* u.Completion), Continuous f →
    (∀ y : F, f (algebraMap F _ y) = algebraMap K _ (algebraMap F K y)) → (ι a).1 u = f (a.1 (u.comap (algebraMap F K)))) ∧
  IsUnitaryHeckeCharacter₇ (χ'.comp (Units.map ι.toMonoidHom))
def DetRk1 : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => ∀ (S' : RamanujanSelberg.RealIsobaricSum K) (ω' : Fam K), S'.rank = 1 → OfSum r S' ω' →
  ∃ θ : Fam F, Ind ω' θ ∧ HasAutomorphicDeterminant r θ
def DetGrp : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ φ φ1 φ2 φ3 : Fam F, HasAutomorphicDeterminant r φ1 → HasAutomorphicDeterminant r φ2 → HasAutomorphicDeterminant r φ3 →
  (∀ v w, ((φ.fin v).ρ w).det * ((φ3.fin v).ρ w).det = ((φ1.fin v).ρ w).det * ((φ2.fin v).ρ w).det) →
  (∀ w hw, detReal (φ.re w hw + φ3.re w hw) = detReal (φ1.re w hw + φ2.re w hw)) →
  (∀ w hw, detComplex (φ.co w hw + φ3.co w hw) = detComplex (φ1.co w hw + φ2.co w hw)) → HasAutomorphicDeterminant r φ
def IndSplit : Prop := ∀ (x : LocalCorrespondence.LF) (k d n : ℕ) (y : Fin k → LocalCorrespondence.LF) (e : ∀ i, LocalCorrespondence.Ext x (y i)) (U : ∀ i, LocalCorrespondence.WD (y i) d) (V : LocalCorrespondence.WD x n),
  LocalCorrespondence.WD.IsInd e U V → ∃ U' : ∀ i, LocalCorrespondence.WD x ((e i).deg * d), (∀ i, LocalCorrespondence.WD.IsInd (fun _ : Unit => e i) (fun _ => U i) (U' i)) ∧
    LocalCorrespondence.WD.IsSum U' 0 V
def NDetOne : Prop := Main → Base → OpsEx → OpsProj → ArtinFamilyInduction.ArtinInductionCompatibility → DetOne
def NDetRk1 : Prop := DeligneLocalConstants.Loc → Main → Base → OpsEx → EL.R1 → HeckeCharacterRestriction₂ → DetOne → DetGrp → IndSplit → WeilDeligneLocalFacts.DirectSumDetLFactor → DetRk1
def NDetGrp : Prop := Main → Base → OpsEx → EL.R1 → DetGrp
def NIndSplit : Prop := LocalCorrespondence.LLC → IndSplit
end ArtinGalois.InducedDeterminant
