import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroFibre
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LimitIsomorphism
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000 in
def AInt0c : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) ∧ (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) ∧
    ∃ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) ∧
      (∀ m, Finite (f0.range ⧸ I m)) ∧
      (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)

set_option maxHeartbeats 800000 in
def FinModel0c : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range)
        (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (tZ : PlaceOutsideLevel D 0 × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∀ i, dZ (i + 1) * dZ i = 0) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (ι ⊕ κ) ⊕ (PlaceOutsideLevel D 0 × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk 0 i)) (f0.range ⧸ I m))
            (hF : IsCM (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
          (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
            LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
              ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
          ∀ t : PlaceOutsideLevel D 0 × Fin D.N,
            MatrixFamiliesHomotopic (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
              (fun i => F i * ((C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict).map
                (Ideal.Quotient.mk (I m)))
              (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) ∧
        ∃ E : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) D.β →ₗ[Ql B.p] HcV D U ρ D.β,
          (∀ z ∈ (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map f0.range.subtype) D.β)) ⊓
              ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map f0.range.subtype) D.β), E z = 0 → z = 0) ∧
          ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
            ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 (j.val + 1) ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U ρ t φp →
              ∀ z, E (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) D.β z) = EndHRc D U ρ φp D.β (E z)


def LevelZeroComparisonOfFiniteModel : Prop := LiftIn → AInt0c → FinModel0c → LevelZeroPadicComparison
end ArtinGalois.Fam
