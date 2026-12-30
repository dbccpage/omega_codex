import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.EigenvalueProductStatements
set_option autoImplicit false
open Filter NumberField Matrix
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsProofs.Top DworkFamily.St

def IsBalancedOfWeight {E : CharactersWithLocalConditions.Fld} [NumberField E] (w : ℝ) (N : ℕ) (c : AdelicSymplecticBasics.Pl E → ℕ → ℂ) : Prop :=
  ∀ (a : ℕ) (ω : AutomorphicTensorProduct.CF E), 0 < a → ω.rk = 1 → ω.f.IsRegularAlgebraic →
    (∀ᶠ v in cofinite, (ω.f.loc v).Sph ∧ ∃ A : Multiset ℂ, A.card = N ∧
        (∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) ∧
        ∃ B ≤ A, B.card = a ∧ AutomorphicTensorProduct.sat (ω.f.loc v) = {((SymplecticTransfer.qv v : ℂ)) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) * B.prod}) →
    ∀ᶠ v in cofinite, ∀ x ∈ AutomorphicTensorProduct.sat (ω.f.loc v), ‖x‖ = (SymplecticTransfer.qv v : ℝ) ^ ((a : ℝ) * w / 2)

def WeightBalancedTopDegreeCuspidal : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
  ∀ (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) V) (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)) (S : Finset (AdelicSymplecticBasics.Pl E)) (T : Type)
    [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : AdelicSymplecticBasics.Pl E → ℕ → T) (k : ℕ),
    ArtinGalois.RCt.IsWt wt ρ → ArtinGalois.RCt.IsLevelOutsideGL L S →
    (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) →
    ¬ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) k) →
    (∃ w : ℝ, IsBalancedOfWeight w N (fun v j => θ (s v j))) → AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ≤ k →
    k = AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ∧ ∃ Pi : AutomorphicRepresentationsGL.Cusp E (Fin N), Pi.Wt wt ∧ ArtinGalois.RCt.LocEig a θ Pi

def IrreducibleEigensystemBalanced : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N), IsRep K r → RegularReciprocity.St.Irr K r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K P r) →
  ∀ c : RamanujanSelberg.Pl K → ℕ → ℂ,
    (∀ᶠ v in cofinite, ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
      v.asIdeal = P.under (𝓞 K) ∧ RegularReciprocity.St.MatchAt ι 0 r P v A ∧ ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) →
    ∃ w : ℝ, IsBalancedOfWeight w N c

def IrreducibleProductFiniteOrder : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N), IsRep K r →
  RegularReciprocity.St.Irr K r → ∀ (a : ℕ) (ψ : AbsGaloisRat →* (Ql p)ˣ), Continuous (fun g => (ψ g : Ql p)) →
  (∀ g ∈ Gal K, EigProd r ψ a g) →
  ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
    (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)

def WeightBalancedOfFiniteOrder : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N), IsRep K r → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K P r) →
  (∀ (a : ℕ) (ψ : AbsGaloisRat →* (Ql p)ˣ), Continuous (fun g => (ψ g : Ql p)) →
    (∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ v.asIdeal = P.under (𝓞 K) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → EigProd r ψ a f) →
    ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
      (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)) →
  ∀ c : RamanujanSelberg.Pl K → ℕ → ℂ,
    (∀ᶠ v in cofinite, ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
      v.asIdeal = P.under (𝓞 K) ∧ RegularReciprocity.St.MatchAt ι 0 r P v A ∧ ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) →
    ∃ w : ℝ, IsBalancedOfWeight w N c

end ArtinAllFieldsProofs.P3_11
