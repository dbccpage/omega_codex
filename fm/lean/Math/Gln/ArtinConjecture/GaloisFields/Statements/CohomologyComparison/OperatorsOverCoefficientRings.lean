import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.SignGaloisHecke
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalModelGalois
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.NaturalCoefficients
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.FiniteModelHeckeGalois
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {R : Type} [CommRing R] [Algebra c.O R]

def IsHeckeAlgebraOperatorOverRing (W0 : BasicWeightData D) (cc : ℕ) (ε : FiniteAdelicGL₁₁ D → Rˣ) (hh : RamifiedHeckeFunction D c W0)
    (ψ : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) → (∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D) →
    ∀ F g, (Rep.fn D ψ F).1 g = ∑ x ∈ Rs, scAct D (DescendedBasicLattice c W0) R ((hh.h x : c.O) : Ql B.p) (pPart D x) (F.1 (g * x))

def IsGalOpW (W0 : BasicWeightData D) (cc : ℕ) (ε : FiniteAdelicGL₁₁ D → Rˣ) (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains c W0 n cc ε) ⟶ TwistedWeightCochains c W0 n cc ε) : Prop :=
  ∀ (a : IsDedekindDomain.FiniteAdeleRing (𝓞 D.K) D.K ≃+* IsDedekindDomain.FiniteAdeleRing (𝓞 D.K) D.K)
    (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
    (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → Continuous a → IsPermV D W0 γ hγ P →
    ∀ F g, (φ.hom.toLinearMap F).1 (gA D a γ g) =
      LinearMap.baseChange R ((P.restrictScalars c.O).restrict hP) (F.1 g)
end ops

set_option maxHeartbeats 800000 in
def FiniteModelOperatorsGalois : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → AdUniqEx → PermUniqEx →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D),
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (tZ : Tix D c W0 n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ (x : InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) (y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ ((PlaceOutsideLevel D n × Fin D.N) ⊕ RamifiedHeckeFunction D c W0)),
          ChainHomotopic dZ (fun i => Sum.elim uZ nZ x i * Sum.elim (Sum.elim uZ nZ) (fun t => tZ (Sum.inl t)) y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) (fun t => tZ (Sum.inl t)) y i * Sum.elim uZ nZ x i)) ∧
        (∃ (s : InvertibleOperatorIndex D n → (chS f).rangeˣ) (e : InvertibleOperatorIndex D n → ℕ), (∀ j, 1 ≤ e j) ∧ ∀ γ : FieldPreservingGaloisElement D,
          ∃ (σ : Equiv.Perm (InvertibleOperatorIndex D n)) (τ : Equiv.Perm (NilpotentOperatorIndex D n)),
            (∀ j, ChainHomotopic dZ (fun i => tZ (Sum.inr γ) i * ((s j : (chS f).range) • uZ j i ^ e j))
              (fun i => ((s (σ j) : (chS f).range) • uZ (σ j) i ^ e (σ j)) * tZ (Sum.inr γ) i)) ∧
            ∀ k, ChainHomotopic dZ (fun i => tZ (Sum.inr γ) i * nZ k i) (fun i => nZ (τ k) i * tZ (Sum.inr γ) i)) ∧
        ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R),
          (∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) →
          ∀ ε : FiniteAdelicGL₁₁ D → Rˣ, (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
          (∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR,
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
              (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
              (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
              HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
              (∀ j i, HomologicalComplex.homologyMap (UOperatorOverRing ψU ψP j ≫ G) i =
                HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (uZ j) (huZ j)) i) ∧
              (∀ k i, HomologicalComplex.homologyMap (NOperatorOverRing ψP ψM k ≫ G) i =
                HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (nZ k) (hnZ k)) i) ∧
              ∀ w j, Nonempty (Homotopy (cochainMapOfHom D (ψT w j) ≫ G)
                (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ (Sum.inl (Sum.inl (w, j)))) (htZ (Sum.inl (Sum.inl (w, j))))))) ∧
            (∀ (hh : RamifiedHeckeFunction D c W0) ψ, IsHeckeAlgebraOperatorOverRing W0 cc ε hh ψ → Nonempty (Homotopy (cochainMapOfHom D ψ ≫ G)
                (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ (Sum.inl (Sum.inr hh))) (htZ (Sum.inl (Sum.inr hh)))))) ∧
            ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
              (φ : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains c W0 n cc ε) ⟶ TwistedWeightCochains c W0 n cc ε),
              IsGalOpW W0 cc ε γ hγ hγ' φ →
              Nonempty (Homotopy ((groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ :
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) ≫ G)
                (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ (Sum.inr ⟨γ, hγ, hγ'⟩)) (htZ (Sum.inr ⟨γ, hγ, hγ'⟩))))
def NaturalFiniteModelOfOperators : Prop := FiniteModelOperatorsGalois → NaturalFiniteModelGalois
end ArtinGalois.Fam.FiniteModelHeckeGalois
