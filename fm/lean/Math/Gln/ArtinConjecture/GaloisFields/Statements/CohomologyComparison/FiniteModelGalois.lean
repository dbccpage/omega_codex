import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeDecomposition
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelHecke
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

abbrev FieldPreservingGaloisElement {B : Base} (D : Datum B) : Type := {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹}
abbrev Tix {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type :=
  ((PlaceOutsideLevel D n × Fin D.N) ⊕ RamifiedHeckeFunction D c W0) ⊕ FieldPreservingGaloisElement D
def opY {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) :
    Tix D c W0 n → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n) :=
  Sum.elim (Sum.elim (fun a : PlaceOutsideLevel D n × Fin D.N => C.opT n (T D c n a.1 (a.2.val + 1))) (C.opH n)) (fun γ => C.opG n γ.1)

set_option maxHeartbeats 800000 in
def FinModelHG : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → AdUniqEx → PermUniqEx →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (ι κ : Type) (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (tZ : Tix D c W0 n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        Finite ι ∧ Finite κ ∧ (∀ i, dZ (i + 1) * dZ i = 0) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ (x : ι ⊕ κ) (y : (ι ⊕ κ) ⊕ Tix D c W0 n),
          ChainHomotopic dZ (fun i => Sum.elim uZ nZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim uZ nZ x i)) ∧
        (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk n i)) ((chS f).range ⧸ I m))
            (hF : IsCM (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
          (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
            LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
              ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
          ∀ t : Tix D c W0 n,
            MatrixFamiliesHomotopic (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
              (fun i => F i * ((opY C n t i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          ∀ i, ((⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map (chS f).range.subtype) i)) ⊓
              ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map (chS f).range.subtype) i)).map (e i).toLinearMap = P3 o i ∧
            (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (Sum.inl (Sum.inl (w, j)))).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (e i z)) ∧
            (∀ (hh : RamifiedHeckeFunction D c W0) ψ, IsTwistedHeckeOperator W0 f cc hh ψ → ∀ z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i,
              e i (cohomologyMapOfChainMap ((htZ (Sum.inl (Sum.inr hh))).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D ψ) (e i z)) ∧
            ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
              (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
              IsGalOpF W0 f cc γ hγ hγ' φ → ∀ z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i,
              e i (cohomologyMapOfChainMap ((htZ (Sum.inr ⟨γ, hγ, hγ'⟩)).map (chS f).range.subtype) i z) =
                (groupCohomology.map (gK D γ⁻¹ hγ') φ i).hom (e i z)

def PadicGaloisComparisonOfFiniteModel : Prop := AIntS → FinModelHG → PadicGaloisComparisonOfExtension
end ArtinGalois.Fam
