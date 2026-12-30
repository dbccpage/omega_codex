import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.InductionLocalCompatibility
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

def WeakInductionComparison : Prop := ∀ (K L : Fld) [NumberField K] [NumberField L] (h : K ≤ L) (n : ℕ) (hn : 0 < n)
  (χ : RamanujanSelberg.G L 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ) (φ : RamanujanSelberg.G K n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  FiniteDimensional K L → Module.finrank K L = n → ArtinGalois.Aut.Sph χ → ArtinGalois.Aut.Sph φ → IsWeakAutomorphicInduction₃ χ φ →
  ArtinGalois.Aut.WeakInd (mkF one_pos χ hχ) ⟨1, fun _ => mkF hn φ hφ, fun _ => 0⟩

def UnrSplit : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n), V.Unr →
  ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 V ∧ (∀ j, (U j).Unr) ∧
    ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly = ∏ j, (X - C ((U j).ρ Φ 0 0))

def LocInd : Prop := AutomorphicInputs → ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η →
  ∀ (K : Fld) [NumberField K], A.Mid K →
  ∀ (L : Fld) [NumberField L] (h : K ≤ L), L = K ⊔ A.M →
  ∀ χ : RamanujanSelberg.G L 1 → ℂ, IsAlmostSphericalCuspForm χ →
    (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl L) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
      (B.p : 𝓞 L) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilDeligneAwayFromP B.iC (A.psiEta η) i V 0) →
  ∀ (v : RamanujanSelberg.Pl K), (B.p : 𝓞 K) ∉ v.asIdeal → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ∃ (ι : Type) (_ : Fintype ι) (wv : ι ≃ {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v})
    (e : ∀ i, LocalCorrespondence.Ext (lf v) (lf (wv i).1)) (P : ∀ i, LocalCorrespondence.WD (lf (wv i).1) 1) (Vi : LocalCorrespondence.WD (lf v) B.p),
    (∀ i, (e i).Over) ∧ (∀ i, ArtinGalois.Aut.HasFiniteLocalParameter r (wv i).1 χ (P i)) ∧ LocalCorrespondence.WD.IsInd e P Vi ∧ Vi.Unr ∧
    ∃ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i ∧ ∀ (Φ : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg Φ = -1 → RegularReciprocity.St.IsWeilGroupImage i Φ g →
      (Vi.ρ Φ).charpoly = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.charpoly.map B.iC.toRingHom

def FrobInv : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η →
  ∀ (K : Fld) [NumberField K], A.Mid K →
  ∀ (v : RamanujanSelberg.Pl K), (B.p : 𝓞 K) ∉ v.asIdeal → ∀ (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i →
  ∀ (Φ : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg Φ = -1 → RegularReciprocity.St.IsWeilGroupImage i Φ g →
  ∀ P f, Lies P v → IsFrob K P f →
    (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.charpoly =
      (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.charpoly

def CompositumDegreeEqP₂ : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (K : Fld) [NumberField K], A.Mid K →
  ∀ (L : Fld) [NumberField L] (h : K ≤ L), L = K ⊔ A.Mt →
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    FiniteDimensional K L ∧ Module.finrank K L = B.p

def N_join : Prop := ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → WeakInductionComparison → UnrSplit → LocInd → FrobInv → ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP
def InducedLocalGlobalOffPReduction : Prop := UnrSplit → LocInd → FrobInv → ArtinGalois.Fam.DescentLocalParameters.InducedLocalGlobalCompatOffP
end ArtinGalois.Fam.InductionLocalCompatibility
