import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.NaturalCoefficients
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabiliserFiniteness
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def matRep {Γ A R : Type} [Group Γ] [CommRing A] [CommRing R] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A)
    (φ : A →+* R) : Representation R Γ (Fin d → R) :=
  (Matrix.toLinAlgEquiv' (R := R) (n := Fin d)).toAlgHom.toRingHom.toMonoidHom.comp
    ((φ.mapMatrix : Matrix (Fin d) (Fin d) A →+* Matrix (Fin d) (Fin d) R).toMonoidHom.comp ρA)

def NaturalModelSingleGroup : Prop := ∀ (Γ : Type) [Group Γ] (Fr : IntegralDuality.FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ),
  (∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (j : ℕ), nn < j →
    Subsingleton (groupCohomology (Rep.of ρ) j)) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] (d : ℕ) (ρA : Γ →* Matrix (Fin d) (Fin d) A),
  ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdd : ∀ i, dZ (i + 1) * dZ i = 0),
    (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
    ∀ (R : Type) [CommRing R] (φ : A →+* R),
      ∃ G : groupCohomology.inhomogeneousCochains (Rep.of (matRep ρA φ)) ⟶ BaseChangedMatrixComplex dZ hdd φ,
        ∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom

def NaturalModelDirectSum : Prop := ∀ (A : Type) [CommRing A] (r : ℕ) (rk : Fin r → ℕ → ℕ)
  (dZ : ∀ j i, Matrix (Fin (rk j (i + 1))) (Fin (rk j i)) A) (hdd : ∀ j i, dZ j (i + 1) * dZ j i = 0),
  (∀ j, ∃ m0, ∀ i, m0 < i → rk j i = 0) →
  ∃ (rkZ : ℕ → ℕ) (dS : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdS : ∀ i, dS (i + 1) * dS i = 0),
    (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
    ∀ (R : Type) [CommRing R] (φ : A →+* R) (K : Fin r → CochainComplex (ModuleCat R) ℕ)
      (G : ∀ j, K j ⟶ BaseChangedMatrixComplex (dZ j) (hdd j) φ), (∀ j i, Function.Bijective (HomologicalComplex.homologyMap (G j) i).hom) →
      ∃ G' : (∐ K) ⟶ BaseChangedMatrixComplex dS hdS φ, ∀ i, Function.Bijective (HomologicalComplex.homologyMap G' i).hom

set_option maxHeartbeats 800000 in
def NaturalModelLevelsCoefficients : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    IsLocalRing (chS f).range ∧
    ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      1 ≤ cc ∧ HasTorsionFreeLocalFactor (LevelSubgroup D n cc) ∧
      ∃ (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D) (d : ℕ),
        (∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ LevelSubgroup D n cc, x = iK D γ * g i * u) ∧
        (∀ i j γ, ∀ u ∈ LevelSubgroup D n cc, g j = iK D γ * g i * u → i = j) ∧
        ∀ i, ∃ ρA : arithmeticStabiliser D (LevelSubgroup D n cc) (g i) →* Matrix (Fin d) (Fin d) (chS f).range,
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R),
          (∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) →
          ∀ ε : FiniteAdelicGL₁₁ D → Rˣ, (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∃ e : MaW D c (DescendedBasicLattice c W0) R ≃ₗ[R] (Fin d → R), ∀ γ x,
            e (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) (g i) γ x) = matRep ρA φR γ (e x)
def NaturalFiniteModelOfParts : Prop := NaturalModelSingleGroup → NaturalModelDirectSum → NaturalModelLevelsCoefficients → NaturalFiniteModel
end ArtinGalois.Fam
