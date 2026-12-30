import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.CohomologyEmbedding
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
def NaturalFiniteCochainModel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range) (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (tZ : PlaceOutsideLevel D 0 × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ Empty) ⊕ (PlaceOutsideLevel D 0 × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ x i * Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ y i * Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ x i)) ∧
        ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R),
          (∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) →
          ∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ BaseChangedMatrixComplex dZ hdd φR,
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (cochainMapOfHom D (ψU j) ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (uZ j) (huZ j)) i) ∧
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ t) (htZ t)))

set_option maxHeartbeats 800000 in
def HeckeOpsExistOverPadicClosure : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ ψT ψU, IsHeckeOpsTwistedLattice W εA (Ql B.p) f0.range.subtype cc πU ψT ψU


def FiniteCochainModelOfParts : Prop := NaturalFiniteCochainModel → HeckeOpsExistOverPadicClosure → FiniteCochainModel
end ArtinGalois.Fam
