import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.HeckeValueAtP
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalUnramified ArtinGalois.Fam.CharacterUnramifiedAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)

def KOk (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (k : (Qb →+* Ql B.p) → ℤ) : Prop :=
    (∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (A.psiEta η)) ∧ ∀ γ : DworkFamily.St.Γ B.p,
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P) (DworkFamily.St.pullbackToLocalGalois j (A.psiEta η)) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) ∧
    (∀ (σ : Qb →+* Ql B.p) c, RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, B.iC (σ (c z)) = star (B.iC (σ z))) → k σ + k (σ.comp (c : Qb →+* Qb)) = 0) ∧
    (∀ g ∈ Gal D.kF, A.ω g = 1 → A.cc g ≠ 0 → ∃ τ : Qb →+* Ql B.p, k (τ.comp (g : Qb →+* Qb)) ≠ k τ) ∧
    ∀ j (χ : Arith D), A.IsWeightToAxisArtinMap j → χ.μ = η.comp j → ∀ σ : Qb →+* Ql B.p, (∀ x ∈ B.E, σ x = B.jp x) →
      k σ = A.w σ - if ∃ P, DworkFamily.St.Ind σ P ∧ ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv then (χ.m (σ.comp (algebraMap D.F Qb)) : ℤ) else 0

def CompositumHeckeCharacterWeights : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ k : (Qb →+* Ql B.p) → ℤ, KOk B D A η k →
    IsTotallyComplex ↥(D.kF ⊔ A.M) ∧ ∃ s : (↥(D.kF ⊔ A.M) →+* ℂ) → ℤ, (∀ e, HasEmbeddingParameter e χ {(2 * s e, 0)}) ∧
      ∀ σ : Qb →+* Ql B.p, s (((B.iC : Ql B.p →+* ℂ).comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb)) = k σ

def HeckeCharacterValueAtP : Prop := AutomorphicInputs → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] [IsTotallyComplex K]
  (χ : RamanujanSelberg.G K 1 → ℂ), RamanujanSelberg.IsCuspForm χ → ∀ s : (K →+* ℂ) → ℤ, (∀ e, HasEmbeddingParameter e χ {(2 * s e, 0)}) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) 1), (p : 𝓞 K) ∈ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V →
  ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = (p : (lf w).K) → (∀ g : (lf w).W, a (lf w) g = x → V.ρ g 0 0 = z) →
    ‖ι.symm z‖ = (p : ℝ) ^ (∑ᶠ τ : {τ : K →+* Ql p // Ind τ w}, s ((ι : Ql p →+* ℂ).comp τ))

def RestrictionArtinValue : Prop := LocalCorrespondence.LLC → ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y), e.deg = 1 → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (V : LocalCorrespondence.WD x 1) (U : LocalCorrespondence.WD y 1), LocalCorrespondence.WD.IsRes e V U → ∀ (q : ℕ) (z : ℂ) (xx : x.Kˣ) (yy : y.Kˣ),
    (xx : x.K) = (q : x.K) → (yy : y.K) = (q : y.K) →
    (∀ g : y.W, a y g = yy → U.ρ g 0 0 = z) → ∀ g : x.W, a x g = xx → V.ρ g 0 0 = z

def SumSmall : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)), (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → Small A w' →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl (D.noR K1 h.1.1).K) (e : LocalCorrespondence.Ext (lf w') (lf w)),
    e.deg = 1 → EmbeddingCompatible A (D.noR K1 h.1.1).hFK e →
  ∀ j (χa : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χa.μ = η.comp j →
  ∀ k : (Qb →+* Ql B.p) → ℤ, KOk B D A η k → ∀ s : (↥(D.kF ⊔ A.M) →+* ℂ) → ℤ,
    (∀ σ : Qb →+* Ql B.p, s (((B.iC : Ql B.p →+* ℂ).comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb)) = k σ) →
    ∑ᶠ τ : {τ : ↥(D.kF ⊔ A.M) →+* Ql B.p // Ind τ w'}, s ((B.iC : Ql B.p →+* ℂ).comp τ.1) =
      ∑ᶠ ι : {ι : K1 →+* Ql B.p // Ind ι w}, (lamOf χa).a (rs (D.noR K1 h.1.1).hFK ι.1) (lastIndex₂ (D.noR K1 h.1.1))

def N_join : Prop := CompositumHeckeCharacterWeights → HeckeCharacterValueAtP → SumSmall → ArtinGalois.Fam.CharacterUnramifiedAtP.SmallVal
end ArtinGalois.Fam.HeckeValueAtP
