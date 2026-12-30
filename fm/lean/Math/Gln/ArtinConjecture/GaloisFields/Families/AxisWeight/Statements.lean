import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Data

namespace ArtinGalois.Fam.CharacterHodgeTateWeights

def eX {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) : Rep B.p 1 := fun g =>
  Units.map (Matrix.scalar (Fin 1)).toMonoidHom (η (A.xi g))

def EtaSmall : Prop := AutomorphicInputs → ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η →
  ∀ (j0 : WeightGroup D →* A.Wax) (χ : Arith D), A.IsWeightToAxisArtinMap j0 → χ.μ = η.comp j0 →
  ∀ P, ArtinGalois.Data.Over B.p P → LieOverSamePlace A.Gv P A.Pv → ∀ j, DworkFamily.St.Ind j P →
    DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (fun g =>
      Units.map (Matrix.scalar (Fin 1)).toMonoidHom (η (A.xi g)) : Rep B.p 1)) ∧
    ∀ γ : DworkFamily.St.Γ B.p, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (fun g =>
      Units.map (Matrix.scalar (Fin 1)).toMonoidHom (η (A.xi g)) : Rep B.p 1)) γ
      {(χ.m (((γ : Ql B.p →+* Ql B.p).comp j).comp (algebraMap D.F Qb)) : ℤ)}

def ComplexConjInvertsXi : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : AbsGaloisRat), RegularReciprocity.St.IsComplexConjugationElement c →
  ∀ g ∈ Gal (D.kF ⊔ A.M), c * g * c⁻¹ ∈ Gal (D.kF ⊔ A.M) ∧ A.a (c * g * c⁻¹) = -A.a g

def RotationMovesCorrectedWeights : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (m : (D.F →+* Ql B.p) → ℕ),
  ∀ g ∈ Gal D.kF, A.ω g = 1 → A.cc g ≠ 0 → ∃ τ : Qb →+* Ql B.p, (∀ x ∈ B.E, τ x = B.jp x) ∧
    A.w (τ.comp (g : Qb →+* Qb)) - (if ∃ P, DworkFamily.St.Ind (τ.comp (g : Qb →+* Qb)) P ∧ LieOverSamePlace A.Gv P A.Pv
      then (m ((τ.comp (g : Qb →+* Qb)).comp (algebraMap D.F Qb)) : ℤ) else 0) ≠
    A.w τ - (if ∃ P, DworkFamily.St.Ind τ P ∧ LieOverSamePlace A.Gv P A.Pv then (m (τ.comp (algebraMap D.F Qb)) : ℤ) else 0)

def N_join : Prop := EtaSmall → ComplexConjInvertsXi → RotationMovesCorrectedWeights → ArtinGalois.Fam.DescentsExistUnique.N_wt
end ArtinGalois.Fam.CharacterHodgeTateWeights
