import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OperatorsOverCoefficientRings
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.FiniteModelHeckeGalois
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
def FiniteModelNaturality : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D),
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      letI := imageRingAlgebra f
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        ∃ (aA : BaseChangedMatrixComplex dZ hdd (RingHom.id (chS f).range) ⟶
            LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
          (bA : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
            BaseChangedMatrixComplex dZ hdd (RingHom.id (chS f).range)),
          Nonempty (Homotopy (aA ≫ bA) (𝟙 _)) ∧ Nonempty (Homotopy (bA ≫ aA) (𝟙 _)) ∧
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
            (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
            (ε : FiniteAdelicGL₁₁ D → Rˣ),
            (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
            ∃ (a : BaseChangedMatrixComplex dZ hdd φR ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
              (b : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR),
              Nonempty (Homotopy (a ≫ b) (𝟙 _)) ∧ Nonempty (Homotopy (b ≫ a) (𝟙 _)) ∧
              ∀ (ΨA : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
                (ΨR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)),
                (∀ q y' y, IsCochainCoefficientChange W0 f cc φR hφ ε q y' y → IsCochainCoefficientChange W0 f cc φR hφ ε q ((ΨR.f q).hom y') ((ΨA.f q).hom y)) →
                ∀ (q : ℕ) (v : Fin (rkZ q) → (chS f).range),
                  ((a ≫ ΨR ≫ b).f q).hom (fun k => φR (v k)) = fun k => φR (((aA ≫ ΨA ≫ bA).f q).hom v k)

def pw {C : Type*} [Category C] {X : C} (g : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | k + 1 => pw g k ≫ g

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

abbrev uOperatorChainMaps {R : Type} [CommRing R] [Algebra c.O R] {W0 : BasicWeightData D} {cc : ℕ} {ε : FiniteAdelicGL₁₁ D → Rˣ}
    (o : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) (j : InvertibleOperatorIndex D n) :=
  UOperatorOverRing (fun w => o (Sum.inr (Sum.inl w)))
    (fun w i => if h : i < B.b + 2 then o (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, h⟩)))) else 0) j

abbrev nOperatorChainMaps {R : Type} [CommRing R] [Algebra c.O R] {W0 : BasicWeightData D} {cc : ℕ} {ε : FiniteAdelicGL₁₁ D → Rˣ}
    (o : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) (k : NilpotentOperatorIndex D n) :=
  NOperatorOverRing (fun w i => if h : i < B.b + 2 then o (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, h⟩)))) else 0)
    (fun w i => if h : i < B.b + 1 then o (Sum.inr (Sum.inr (Sum.inr (w, ⟨i, h⟩)))) else 0) k

end ops

set_option maxHeartbeats 800000 in
def OperatorsCoefficientChange₂ : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → AdUniqEx → PermUniqEx →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D),
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c2 : ℕ, ∀ cc, c2 ≤ cc →
      letI := imageRingAlgebra f
      (∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : (chS f).range)) ∧
      ∃ (opA : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)))
        (hopA : RamifiedHeckeFunction D c W0 → (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)))
        (galA : ∀ γ : FieldPreservingGaloisElement D, Rep.res (gK D γ.1⁻¹ γ.2.2) (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
          TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)),
        (∀ x y, opA (Sum.inr x) ≫ opA y = opA y ≫ opA (Sum.inr x)) ∧
        (∀ x hh, opA (Sum.inr x) ≫ hopA hh = hopA hh ≫ opA (Sum.inr x)) ∧
        (∃ (s : InvertibleOperatorIndex D n → (chS f).rangeˣ) (e : InvertibleOperatorIndex D n → ℕ), (∀ j, 1 ≤ e j) ∧ ∀ γ : FieldPreservingGaloisElement D,
          ∃ (σ : Equiv.Perm (InvertibleOperatorIndex D n)) (τ : Equiv.Perm (NilpotentOperatorIndex D n)),
            let g : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
                LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) :=
              groupCohomology.cochainsMap (gK D γ.1⁻¹ γ.2.2) (galA γ)
            (∀ j, ((s j : (chS f).range) • pw (uOperatorChainMaps opA j) (e j)) ≫ g =
              g ≫ ((s (σ j) : (chS f).range) • pw (uOperatorChainMaps opA (σ j)) (e (σ j)))) ∧
            ∀ k, nOperatorChainMaps opA k ≫ g = g ≫ nOperatorChainMaps opA (τ k)) ∧
        ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
          (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
          (ε : FiniteAdelicGL₁₁ D → Rˣ),
          (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
          (∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
          (∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
            HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
            ∀ (x : FiniteModelOperatorIndex₂ D n) y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
              IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (opOf ψT ψU ψP ψM x) y') (ArtinGalois.Fam.Rep.fn D (opA x) y)) ∧
          (∀ (hh : RamifiedHeckeFunction D c W0) ψ, FiniteModelHeckeGalois.IsHeckeAlgebraOperatorOverRing W0 cc ε hh ψ → ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
              IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψ y') (ArtinGalois.Fam.Rep.fn D (hopA hh) y)) ∧
          ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
            (φ : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains c W0 n cc ε) ⟶ TwistedWeightCochains c W0 n cc ε),
            FiniteModelHeckeGalois.IsGalOpW W0 cc ε γ hγ hγ' φ → ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
              IsCoefficientChange W0 f cc φR hφ ε (φ.hom.toLinearMap y') ((galA ⟨γ, hγ, hγ'⟩).hom.toLinearMap y)

def ModelOperatorsOfBaseChange : Prop := FiniteModelNaturality → OperatorsCoefficientChange₂ → FiniteModelOperatorsGalois
end ArtinGalois.Fam.FiniteModelHeckeGalois
