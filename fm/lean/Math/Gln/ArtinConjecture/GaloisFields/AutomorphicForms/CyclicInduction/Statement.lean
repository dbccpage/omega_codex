import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.CuspidalInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

def CompositumCyclicOfDegreeP : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (K : Fld) [NumberField K], A.Mid K → (∀ g ∈ Gal K, A.ω g = 1) →
  IsTotallyComplex K ∧ FiniteDimensional ℚ ↥(K ⊔ A.Mt) ∧ (∀ [NumberField ↥(K ⊔ A.Mt)], IsTotallyComplex ↥(K ⊔ A.Mt)) ∧
  K ≤ K ⊔ A.Mt ∧ D.kF ⊔ A.M ≤ K ⊔ A.Mt ∧ ArtinGalois.Data.CycExt B.p K (K ⊔ A.Mt) ∧
  (∃ σ ∈ Gal K, σ ∉ Gal (K ⊔ A.Mt) ∧ σ ∈ Gal D.kF ∧ A.ω σ = 1 ∧ A.cc σ ≠ 0) ∧
  ∃ η' : Gal K →* ℂˣ, ∀ g : Gal K, η' g = 1 ↔ g.1 ∈ Gal (K ⊔ A.Mt)

def WtK {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (k : (Qb →+* Ql B.p) → ℤ) : Prop :=
  (∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (A.psiEta η)) ∧ ∀ γ : DworkFamily.St.Γ B.p,
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (A.psiEta η)) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) ∧
  (∀ (σ : Qb →+* Ql B.p) c, RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, B.iC (σ (c z)) = star (B.iC (σ z))) → k σ + k (σ.comp (c : Qb →+* Qb)) = 0)

def PHk : Prop := AutomorphicInputs → ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η →
  ∀ k : (Qb →+* Ql B.p) → ℤ, WtK A η k → ∀ (L : Fld) [NumberField L], D.kF ⊔ A.M ≤ L →
  ∃ χ : RamanujanSelberg.G L 1 → ℂ, IsAlmostSphericalCuspForm χ ∧
    (∀ σ : Qb →+* Ql B.p, HasEmbeddingParameter ((B.iC.toRingHom.comp σ).comp (algebraMap L Qb)) χ {(2 * k σ, 0)}) ∧
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl L) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
      (B.p : 𝓞 L) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilDeligneAwayFromP B.iC (A.psiEta η) i V 0

def NotInvariantOfWeights : Prop := InTw → StrongMultiplicityOneHypothesis → ∀ (B : Base) (k : (Qb →+* Ql B.p) → ℤ) (L : Fld) [NumberField L] [IsTotallyComplex L]
  (σ : AbsGaloisRat), (∀ x ∈ L, σ x ∈ L) → (∃ τ : Qb →+* Ql B.p, k (τ.comp (σ : Qb →+* Qb)) ≠ k τ) → ∀ χ : RamanujanSelberg.G L 1 → ℂ, IsAlmostSphericalCuspForm χ →
    (∀ τ : Qb →+* Ql B.p, HasEmbeddingParameter ((B.iC.toRingHom.comp τ).comp (algebraMap L Qb)) χ {(2 * k τ, 0)}) → ¬ IsGaloisConjugateForm σ χ χ

def InducedFormUnramifiedAwayFromP : Prop := AutomorphicInputs → ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η →
  ∀ (K : Fld) [NumberField K], A.Mid K → (∀ g ∈ Gal K, A.ω g = 1) → ∀ (L : Fld) [NumberField L], L = K ⊔ A.Mt →
  ∀ χ : RamanujanSelberg.G L 1 → ℂ, IsAlmostSphericalCuspForm χ →
    (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl L) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
      (B.p : 𝓞 L) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilDeligneAwayFromP B.iC (A.psiEta η) i V 0) →
  ∀ φ : RamanujanSelberg.G K B.p → ℂ, IsAlmostSphericalCuspForm φ → IsWeakAutomorphicInduction₃ χ φ → ArtinGalois.Fam.DescentsExistUnique.Good A η K φ

def N_join : Prop := CompositumCyclicOfDegreeP → PHk → NotInvariantOfWeights → InducedFormUnramifiedAwayFromP → ArtinGalois.Fam.DescentsExistUnique.N_ind
end ArtinGalois.Fam.CuspidalInduction
