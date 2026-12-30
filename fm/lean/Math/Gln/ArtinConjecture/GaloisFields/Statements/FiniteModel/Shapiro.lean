import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FreeResolution
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def PiCochainComplex {R : Type} [CommRing R] {r : ℕ} (K : Fin r → CochainComplex (ModuleCat R) ℕ) :
    CochainComplex (ModuleCat R) ℕ where
  X q := ModuleCat.of R (∀ i, (K i).X q)
  d p q := ModuleCat.ofHom (LinearMap.pi fun i => ((K i).d p q).hom ∘ₗ LinearMap.proj i)
  shape p q h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    simp only [ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [(K i).shape p q h]
    rfl
  d_comp_d' p q s _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.pi_apply, LinearMap.coe_proj, Function.eval, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, (K i).d_comp_d]
    rfl

def NaturalShapiro : Prop := ∀ (B : Base) (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D),
  (∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u) → (∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) →
  ∃ (a : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M),
        PiCochainComplex (fun i => groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρ (g i)))) ⟶ LevelCochainComplex₃ D U ρ)
    (b : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M),
        LevelCochainComplex₃ D U ρ ⟶ PiCochainComplex (fun i => groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρ (g i))))),
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M),
      Nonempty (Homotopy (a R M ρ ≫ b R M ρ) (𝟙 _)) ∧ Nonempty (Homotopy (b R M ρ ≫ a R M ρ) (𝟙 _))) ∧
    ∀ (A R MA MR : Type) [CommRing A] [CommRing R] [AddCommGroup MA] [Module A MA] [AddCommGroup MR] [Module R MR]
      (ρA : Representation A U MA) (ρR : Representation R U MR) (φ : A →+* R) (β : MA →+ MR),
      (∀ (s : A) x, β (s • x) = φ s • β x) → (∀ u x, β (ρA u x) = ρR u (β x)) →
      (∀ (q : ℕ) (x : (PiCochainComplex (fun i => groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρA (g i))))).X q)
        (x' : (PiCochainComplex (fun i => groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρR (g i))))).X q),
        (∀ i σ, (x' i σ : MR) = β (x i σ)) →
        ∀ σ y, ((((a R MR ρR).f q).hom x' : (Fin q → GL (Fin D.N) D.K) → Fu D U ρR) σ).1 y =
          β (((((a A MA ρA).f q).hom x : (Fin q → GL (Fin D.N) D.K) → Fu D U ρA) σ).1 y)) ∧
      (∀ (q : ℕ) (y : (LevelCochainComplex₃ D U ρA).X q) (y' : (LevelCochainComplex₃ D U ρR).X q),
        (∀ σ z, ((y' : (Fin q → GL (Fin D.N) D.K) → Fu D U ρR) σ).1 z =
          β (((y : (Fin q → GL (Fin D.N) D.K) → Fu D U ρA) σ).1 z)) →
        ∀ i σ, ((((b R MR ρR).f q).hom y' i σ : MR)) = β (((b A MA ρA).f q).hom y i σ))

def NaturalModelFinitelyManyGroups : Prop := ∀ (r : ℕ) (Γ : Fin r → Type) [∀ i, Group (Γ i)] (_ : ∀ i, IntegralDuality.FiniteFreeGroupRingResolution (Γ i) PUnit) (nn : Fin r → ℕ),
  (∀ i (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ (Γ i) N) (j : ℕ), nn i < j →
    Subsingleton (groupCohomology (Rep.of ρ) j)) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] (d : ℕ) (ρA : ∀ i, Γ i →* Matrix (Fin d) (Fin d) A),
  ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdd : ∀ i, dZ (i + 1) * dZ i = 0),
    (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
    ∃ (a : ∀ (R : Type) [CommRing R] (φ : A →+* R),
          BaseChangedMatrixComplex dZ hdd φ ⟶ PiCochainComplex (fun i => groupCohomology.inhomogeneousCochains (Rep.of (matRep (ρA i) φ))))
      (b : ∀ (R : Type) [CommRing R] (φ : A →+* R),
          PiCochainComplex (fun i => groupCohomology.inhomogeneousCochains (Rep.of (matRep (ρA i) φ))) ⟶ BaseChangedMatrixComplex dZ hdd φ),
      (∀ (R : Type) [CommRing R] (φ : A →+* R),
        Nonempty (Homotopy (a R φ ≫ b R φ) (𝟙 _)) ∧ Nonempty (Homotopy (b R φ ≫ a R φ) (𝟙 _))) ∧
      (∀ (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (v : Fin (rkZ q) → A) (i : Fin r) (σ : Fin q → Γ i),
        (((a R φ).f q).hom (fun k => φ (v k)) i σ : Fin d → R) =
          fun k => φ ((((a A (RingHom.id A)).f q).hom v i σ : Fin d → A) k)) ∧
      (∀ (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (y : ∀ i, (Fin q → Γ i) → (Fin d → A)),
        ((b R φ).f q).hom (fun i σ k => φ (y i σ k)) = fun k => φ (((b A (RingHom.id A)).f q).hom y k))

set_option maxHeartbeats 800000 in
def NaturalModelLevelsFunctorial : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
      letI := imageRingAlgebra f
      ∃ (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D) (d : ℕ),
        (∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ LevelSubgroup D n cc, x = iK D γ * g i * u) ∧
        (∀ i j γ, ∀ u ∈ LevelSubgroup D n cc, g j = iK D γ * g i * u → i = j) ∧
        ∃ (ρA : ∀ i, arithmeticStabiliser D (LevelSubgroup D n cc) (g i) →* Matrix (Fin d) (Fin d) (chS f).range)
          (eA : MaW D c (DescendedBasicLattice c W0) (chS f).range ≃ₗ[(chS f).range] (Fin d → (chS f).range)),
          (∀ i γ x, eA (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) (g i) γ x) =
            matRep (ρA i) (RingHom.id (chS f).range) γ (eA x)) ∧
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
            (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
            (ε : FiniteAdelicGL₁₁ D → Rˣ),
            (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
            (∀ (s : (chS f).range) x, coefficientChangeMap₂ W0 f φR hφ (s • x) = φR s • coefficientChangeMap₂ W0 f φR hφ x) ∧
            (∀ u x, coefficientChangeMap₂ W0 f φR hφ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u x) =
              twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε u (coefficientChangeMap₂ W0 f φR hφ x)) ∧
            ∃ e : MaW D c (DescendedBasicLattice c W0) R ≃ₗ[R] (Fin d → R),
              (∀ i γ x, e (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) (g i) γ x) =
                matRep (ρA i) φR γ (e x)) ∧
              ∀ x, e (coefficientChangeMap₂ W0 f φR hφ x) = fun k => φR (eA x k)

def NaturalBothMapsOfShapiro : Prop := NaturalShapiro → NaturalModelFinitelyManyGroups → NaturalModelLevelsFunctorial → LevelStabiliserTypeFPInfinity → NaturalFiniteModelBothMaps
end ArtinGalois.Fam
