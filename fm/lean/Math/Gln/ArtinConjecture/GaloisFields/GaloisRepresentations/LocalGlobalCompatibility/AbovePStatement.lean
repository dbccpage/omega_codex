import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGalois.Fam.CompatibilityAboveP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

def CharacterWeilDeligneAboveP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L : Fld) [NumberField K] [NumberField L]
  (ψ : Rep p 1) (χ : RamanujanSelberg.G L 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ), LocalCorrespondence.LLC → ArtinGalois.Fam.StrongMultiplicityOneHypothesis →
  ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, hχ⟩ ψ →
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (v : RamanujanSelberg.Pl K) (w : RamanujanSelberg.Pl L) (e : LocalCorrespondence.Ext (lf v) (lf w)), e.deg = 1 → (p : 𝓞 L) ∈ w.asIdeal →
  ∀ (Pw : LocalCorrespondence.WD (lf w) 1), ArtinGalois.Aut.HasFiniteLocalParameter r w χ Pw →
  ∀ (i : Qb →+* (lf v).Kb) (s : AbsGaloisRat), RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp (s : Qb →+* Qb))) →
  ∀ (j : Qb →+* Ql p) (P : Ideal Zb), DworkFamily.St.Ind j P → (∀ z : Zb, z ∈ P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1) →
  IsOpen (DworkFamily.St.localGaloisSubgroup j K P : Set (DworkFamily.St.Γ p)) →
  (∀ γ ∈ DworkFamily.St.localGaloisSubgroup j K P, s⁻¹ * DworkFamily.St.res j γ * s ∈ Gal L) →
  ∃ rr : DworkFamily.St.Γ p → Matrix (Fin 1) (Fin 1) (DworkFamily.St.PadicAlgClosure p),
    PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j K P) (fun γ => ψ (s⁻¹ * DworkFamily.St.res j γ * s)) rr 0 ∧
    ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j K P, ∀ (u : (lf v).W) (w' : (lf w).W), RegularReciprocity.St.IsWeilGroupImage i u (DworkFamily.St.res j γ) → e.Im w' u →
      ι (rr γ 0 0) = Pw.ρ w' 0 0

def PlacesAbovePEnumeration : Prop := ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (A : ArtinGalois.Fam.F0 D) [NumberField ↥(D.K ⊔ A.M)]
  (v : RamanujanSelberg.Pl D.K), (B.p : 𝓞 D.K) ∈ v.asIdeal → ∀ (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i →
  ∀ (j : Qb →+* Ql B.p) (P : Ideal Zb), RegularReciprocity.St.InduceSamePrime i j P →
  letI : Algebra D.K ↥(D.K ⊔ A.M) := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
  ∃ (z : Fin B.p ≃ {w : RamanujanSelberg.Pl ↥(D.K ⊔ A.M) // w.under (𝓞 D.K) = v}) (e : ∀ a, LocalCorrespondence.Ext (lf v) (lf (z a).1))
    (s : Fin B.p → AbsGaloisRat), ∀ a, (e a).Over ∧ (e a).deg = 1 ∧ (lf (z a).1).q = (lf v).q ∧ s a ∈ Gal D.K ∧
      (A.t a)⁻¹ * s a ∈ Gal (D.K ⊔ A.M) ∧ RegularReciprocity.St.Over (z a).1 ((e a).b.toRingHom.comp (i.comp (s a : Qb →+* Qb)))

def N_join : Prop := CharacterWeilDeligneAboveP → PlacesAbovePEnumeration → ArtinGalois.Fam.DescentLocalParameters.InducedLocalGlobalCompatAboveP
end ArtinGalois.Fam.CompatibilityAboveP
