import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open LocalCorrespondence (lf)

def WGal : Prop := ∀ (K : Fld) [NumberField K] (v : RamanujanSelberg.Pl K),
  (∃ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i) ∧
  ∀ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i →
    (∀ w : (lf v).W, ∃ g : AbsGaloisRat, RegularReciprocity.St.IsWeilGroupImage i w g) ∧
    ∃ P : Ideal Zb, ArtinGalois.Fam.Lies P v ∧ ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ Ine P

def LocalEmbeddingAtPlaceAbove : Prop := ∀ (K L : Fld) [NumberField K] [NumberField L] (h : K ≤ L),
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  FiniteDimensional K L → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i →
    (∀ (w : RamanujanSelberg.Pl L), w.under (𝓞 K) = v → ∀ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over →
      ∃ s ∈ Gal K, RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp (s : Qb →+* Qb)))) ∧
    ∀ s ∈ Gal K, ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 K) = v ∧ ∀ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over →
      ∃ (u : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i u g ∧
        RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp ((g⁻¹ * s : AbsGaloisRat) : Qb →+* Qb)))

def PlacesAboveLocalDegrees : Prop := ∀ (K L : Fld) [NumberField K] [NumberField L] (h : K ≤ L),
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  FiniteDimensional K L → ∀ v : RamanujanSelberg.Pl K, {w : RamanujanSelberg.Pl L | w.under (𝓞 K) = v}.Finite ∧
    ∀ e : ∀ w : {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v}, LocalCorrespondence.Ext (lf v) (lf w.1), (∀ w, (e w).Over) →
      ∑ᶠ w, (e w).deg = Module.finrank K L

def N_join : Prop := WGal → LocalEmbeddingAtPlaceAbove → PlacesAboveLocalDegrees → ArtinGalois.Fam.InductionLocalCompatibility.LocInd
end ArtinGalois.Fam.LocalInductionOfCharacter
