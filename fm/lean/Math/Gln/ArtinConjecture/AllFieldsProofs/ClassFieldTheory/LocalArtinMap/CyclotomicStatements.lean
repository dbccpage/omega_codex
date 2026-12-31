import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.SymmetricPowers.Statements

set_option autoImplicit false

noncomputable section

open scoped NumberField
open IsDedekindDomain NumberField DworkFamily.St AutomorphyLiftingStatement WeilDeligneTheory

namespace ArtinAllFieldsProofs.SatoTateObjects

def UnderOfInduces : Prop :=
  ∀ (K : DworkFamily.St.Fld) [NumberField K] (P : Ideal Zb), P.IsMaximal → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (LocalCorrespondence.lf v).Kb),
    RegularReciprocity.St.Over v i → ArtinAllFieldsProofs.Top.Induces i P → P.under (𝓞 K) = v.asIdeal

def ArtinMapEqReciprocity : Prop :=
  ∀ (K : DworkFamily.St.Fld) [NumberField K] (art : LocalCorrespondence.ArtinMapFamily), LocalCorrespondence.IsArt art → ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl K)
    (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hov : P.under (𝓞 K) = v.asIdeal), RegularReciprocity.St.Over v i → ArtinAllFieldsProofs.Top.Induces i P →
    ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g →
      ∃ hg : g ∈ WeilDeligneTheory.Pt.W ⟨K, inferInstance, v, P, hP, hov⟩,
        art (LocalCorrespondence.lf v) w = WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, hov⟩ ⟨g, hg⟩

def InertOfDeg0 : Prop :=
  ∀ (K : DworkFamily.St.Fld) [NumberField K] (P : Ideal Zb), P.IsMaximal → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (LocalCorrespondence.lf v).Kb),
    RegularReciprocity.St.Over v i → ArtinAllFieldsProofs.Top.Induces i P → ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → g ∈ Gal K →
      RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ LocalInertiaGroup K P

def RecCyc : Prop :=
  ∀ (x : WeilDeligneTheory.Pt) (p : ℕ) [Fact p.Prime], (p : Zb) ∈ x.P → ∀ (g : AbsGaloisRat) (hg : g ∈ x.W), g ∈ LocalInertiaGroup x.k x.P →
    DworkFamily.St.eps p g = ArtinAllFieldsProofs.Top.wtChar (p := p) x.v (fun _ => 1) (WeilDeligneTheory.weilReciprocityMap x ⟨g, hg⟩)

def CyclotomicArtinReduction : Prop := UnderOfInduces → ArtinMapEqReciprocity → InertOfDeg0 → RecCyc → CyclotomicArtinMapOnInertia

end ArtinAllFieldsProofs.SatoTateObjects
