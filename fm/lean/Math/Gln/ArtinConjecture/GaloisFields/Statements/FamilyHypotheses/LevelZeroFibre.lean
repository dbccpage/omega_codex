import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open NumberField IsDedekindDomain
section h9c
variable {B : Base} (D : Datum B) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def EndHRc (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (i : ℕ) : HcV D U σ i →ₗ[R] HcV D U σ i :=
  ((groupCohomology.functor R (GL (Fin D.N) D.K) i).map φ).hom
def IsDoubleCosetHeckeOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (t : FiniteAdelicGL₁₁ D)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) : Prop :=
  ∀ (f : LevelInvariantFunctions₂ D (R := R) (M := M) U) (g : FiniteAdelicGL₁₁ D), ((φ.hom f : LevelInvariantFunctions₂ D (R := R) (M := M) U) : FiniteAdelicGL₁₁ D → M) g =
    ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), (f : FiniteAdelicGL₁₁ D → M) (g * Quotient.out h)
end h9c

def LevelZeroPadicComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧
      ∃ g : (Fin (C.rk 0 D.β) → Ql B.p) →ₗ[Ql B.p] HcV D U ρ D.β,
        (∀ x ∈ Z0 f0 C.rk C.d D.β, g x = 0 → x ∈ B0 f0 C.rk C.d D.β) ∧
        (∀ x ∈ B0 f0 C.rk C.d D.β, g x = 0) ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → ∀ (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
          ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 j ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U ρ t φp → ∀ x ∈ Z0 f0 C.rk C.d D.β,
            (C.opT 0 (T D c 0 w j) D.β).map f0 *ᵥ x ∈ Z0 f0 C.rk C.d D.β ∧
            g ((C.opT 0 (T D c 0 w j) D.β).map f0 *ᵥ x) = EndHRc D U ρ φp D.β (g x)

def CTransc : Prop := ∀ (B : Base) (D : Datum B) (V Vp : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup Vp]
  [Module (Ql B.p) Vp] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp)
  (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V), Function.Bijective e → (∀ γ v, e (ρ γ v) = σ γ (e v)) →
  ∀ (U : Subgroup (FiniteAdelicGL₁₁ D)) (i : ℕ), ∃ E : HcV D U ρ i →ₛₗ[(B.iC : Ql B.p →+* ℂ)] HcV D U σ i, Function.Injective E ∧
    ∀ t (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U σ t φ →
      ∃ φp, IsDoubleCosetHeckeOperator D U ρ t φp ∧ ∀ z, ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U σ φ i (E z) = E (EndHRc D U ρ φp i z)
def H9CmpN3 : Prop := LevelZeroPadicComparison → CTransc → LevelZeroFibreComplexComparison
end ArtinGalois.Fam
