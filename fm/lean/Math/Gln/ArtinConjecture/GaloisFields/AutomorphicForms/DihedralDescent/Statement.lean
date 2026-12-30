import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.DescentsExistUnique
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam

def WtPsi : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  ∃ k : (Qb →+* Ql B.p) → ℤ,
    (∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (A.psiEta η)) ∧ ∀ γ : DworkFamily.St.Γ B.p,
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (A.psiEta η)) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) ∧
    (∀ (σ : Qb →+* Ql B.p) c, RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, B.iC (σ (c z)) = star (B.iC (σ z))) → k σ + k (σ.comp (c : Qb →+* Qb)) = 0) ∧
    (∀ g ∈ Gal D.kF, A.ω g = 1 → A.cc g ≠ 0 → ∃ τ : Qb →+* Ql B.p, k (τ.comp (g : Qb →+* Qb)) ≠ k τ) ∧
    ∀ j (χ : Arith D), A.IsWeightToAxisArtinMap j → χ.μ = η.comp j → ∀ σ : Qb →+* Ql B.p, (∀ x ∈ B.E, σ x = B.jp x) →
      k σ = A.w σ - if ∃ P, DworkFamily.St.Ind σ P ∧ ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv then (χ.m (σ.comp (algebraMap D.F Qb)) : ℤ) else 0

def Good {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (K : Fld) [NumberField K]
    (φ : RamanujanSelberg.G K B.p → ℂ) : Prop :=
  IsAlmostSphericalCuspForm φ ∧ ∀ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∉ w.asIdeal → UnrAt w φ ∧
    ∀ P f a, Lies P w → IsFrob K P f → SatAt w φ a →
      B.iC.symm a.prod = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.det ∧
      hp B (a.map (· ^ (if A.ω f = 1 then 1 else 2))) = A.Pol η (f⁻¹ ^ (if A.ω f = 1 then 1 else 2))

def CyclicInductionCuspFormExists : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  ∀ (K : Fld) [NumberField K], A.Mid K → (∀ g ∈ Gal K, A.ω g = 1) → ∃ φ, Good A η K φ

def QuadraticDescentExists : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  ∀ (K : Fld) [NumberField K], A.Mid K → ∃ φ, Good A η K φ

def DescentUniqueUpToSpan : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  ∀ (K : Fld) [NumberField K], A.Mid K → ∀ φ φ', A.IsDescE η K φ → A.IsDescE η K φ' → ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ'

def DescentsAreBaseChanges : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  ∀ (K K' : Fld) [NumberField K] [NumberField K'] φ φ', Reach K K' → A.Mid K → A.Mid K' →
    A.IsDescE η K φ → A.IsDescE η K' φ' → IsCuspidalBaseChange₃ φ φ'

def N_wt : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → WtPsi
def N_ind : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → WtPsi → CyclicInductionCuspFormExists
def N_desc : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → CyclicInductionCuspFormExists → QuadraticDescentExists
def DescentBaseChangeReduction : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → QuadraticDescentExists → DescentUniqueUpToSpan → DescentsAreBaseChanges



def N_join : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → QuadraticDescentExists → (DescentUniqueUpToSpan → DescentsAreBaseChanges) → DescentsExistUnique
def N_all : Prop := N_wt → N_ind → N_desc → DescentBaseChangeReduction → N_join → FamilyDescentImplication
end ArtinGalois.Fam.DescentsExistUnique
