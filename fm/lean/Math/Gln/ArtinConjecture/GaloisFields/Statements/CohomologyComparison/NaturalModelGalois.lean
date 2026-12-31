import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.SignPositivity
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelGalois
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.RetractData
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.FiniteModelHeckeGalois
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem operator_isChainMap {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : ∀ t : Tix D c W0 n, IsChain (C.d n) (opY C n t)
  | Sum.inl (Sum.inl a) => C.opT_isChain n (T D c n a.1 (a.2.val + 1))
  | Sum.inl (Sum.inr h) => C.opHc n h
  | Sum.inr γ => C.opGc n γ.1

def opX {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)) (ψH : RamifiedHeckeFunction D c W0 → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), Rep.res (gK D γ⁻¹ hγ') (CoefficientModuleCochains W0 n 𝔞 cc) ⟶ CoefficientModuleCochains W0 n 𝔞 cc) :
    Tix D c W0 n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl (Sum.inl a) => cochainMapOfHom D (ψT a.1 a.2)
  | Sum.inl (Sum.inr h) => cochainMapOfHom D (ψH h)
  | Sum.inr γ => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2)

def HasHeckeGaloisOperators (W0 : BasicWeightData D) {n : ℕ} (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψH : RamifiedHeckeFunction D c W0 → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), Rep.res (gK D γ⁻¹ hγ') (CoefficientModuleCochains W0 n 𝔞 cc) ⟶ CoefficientModuleCochains W0 n 𝔞 cc) : Prop :=
  HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM ∧ (∀ h, IsHeckeAlgebraOperator D c W0 n 𝔞 cc h (ψH h)) ∧
    ∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' (ψG γ hγ')

def OpUnifS : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
  IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
  (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → ∀ I : ℕ → Ideal (chS f).range,
    (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) → ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 n (aI f I m) cc

def OpenIS : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
  IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
  (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → ∀ I : ℕ → Ideal (chS f).range,
    (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) → ∀ m, IsOpenLevelIdeal n (aI f I m)

set_option maxHeartbeats 800000 in
def NaturalFiniteModelGalois : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → AdUniqEx → PermUniqEx →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D),
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (tZ : Tix D c W0 n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        Finite (InvertibleOperatorIndex D n) ∧ Finite (NilpotentOperatorIndex D n) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ (x : InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) (y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ ((PlaceOutsideLevel D n × Fin D.N) ⊕ RamifiedHeckeFunction D c W0)),
          ChainHomotopic dZ (fun i => Sum.elim uZ nZ x i * Sum.elim (Sum.elim uZ nZ) (fun t => tZ (Sum.inl t)) y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) (fun t => tZ (Sum.inl t)) y i * Sum.elim uZ nZ x i)) ∧
        (∃ (s : InvertibleOperatorIndex D n → (chS f).rangeˣ) (e : InvertibleOperatorIndex D n → ℕ), (∀ j, 1 ≤ e j) ∧ ∀ γ : FieldPreservingGaloisElement D,
          ∃ (σ : Equiv.Perm (InvertibleOperatorIndex D n)) (τ : Equiv.Perm (NilpotentOperatorIndex D n)),
            (∀ j, ChainHomotopic dZ (fun i => tZ (Sum.inr γ) i * ((s j : (chS f).range) • uZ j i ^ e j))
              (fun i => ((s (σ j) : (chS f).range) • uZ (σ j) i ^ e (σ j)) * tZ (Sum.inr γ) i)) ∧
            ∀ k, ChainHomotopic dZ (fun i => tZ (Sum.inr γ) i * nZ k i) (fun i => nZ (τ k) i * tZ (Sum.inr γ) i)) ∧
        (∀ m (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc))
          (ψH : RamifiedHeckeFunction D c W0 → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc))
          (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc))
          (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc))
          (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹),
            Rep.res (gK D γ⁻¹ hγ') (CoefficientModuleCochains W0 n (aI f I m) cc) ⟶ CoefficientModuleCochains W0 n (aI f I m) cc),
          HasHeckeGaloisOperators W0 πU (aI f I m) cc ψT ψH ψU ψP ψM ψG →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ BaseChangedMatrixComplex dZ hdd (toLevelQuotient f I m),
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (InvertibleOperatorFamily ψU ψP j ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (uZ j) (huZ j)) i) ∧
            (∀ k i, HomologicalComplex.homologyMap (NilpotentOperatorFamily ψP ψM k ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (nZ k) (hnZ k)) i) ∧
            ∀ t, Nonempty (Homotopy (opX ψT ψH ψG t ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (tZ t) (htZ t)))) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map (chS f).range.subtype) i z) = Uop o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map (chS f).range.subtype) i z) = Nop o i k (e i z)) ∧
            (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (Sum.inl (Sum.inl (w, j)))).map (chS f).range.subtype) i z) =
                cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (e i z)) ∧
            (∀ (hh : RamifiedHeckeFunction D c W0) ψ, IsTwistedHeckeOperator W0 f cc hh ψ → ∀ z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i,
              e i (cohomologyMapOfChainMap ((htZ (Sum.inl (Sum.inr hh))).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D ψ) (e i z)) ∧
            ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
              (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
              IsGalOpF W0 f cc γ hγ hγ' φ → ∀ z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i,
              e i (cohomologyMapOfChainMap ((htZ (Sum.inr ⟨γ, hγ, hγ'⟩)).map (chS f).range.subtype) i z) =
                (groupCohomology.map (gK D γ⁻¹ hγ') φ i).hom (e i z)

end ArtinGalois.Fam.FiniteModelHeckeGalois
namespace ArtinGalois.Fam
def FiniteModelOfLevelMatch : Prop := LevMatch → FiniteModelHeckeGalois.NaturalFiniteModelGalois → FinModelHG
end ArtinGalois.Fam
