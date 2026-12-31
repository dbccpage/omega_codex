import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
open ArithmeticGroupCohomology (LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology

section graded
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}

def AnnihilatesInDegree (w : S.CoefficientSystem δ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (j : ℕ) (R : ℝ → G × Gf → Prop)
    (τ : MonoidAlgebra ℂ Gf) : Prop :=
  ∀ β T, Form w Γ L β → HasFormDegree j β → (∀ x, R T x → dExt w β x = 0) →
    ∃ η T', Form w Γ L η ∧ ∀ x, R T' x → heckeActionForm τ β x = dExt w η x

def MakesClosedFormsExactInDegree (w : S.CoefficientSystem δ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (j : ℕ) (τ : MonoidAlgebra ℂ Gf) : Prop :=
  ∀ c, Form w Γ L c → HasFormDegree j c → dExt w c = 0 → IsExactForm w Γ L (heckeActionForm τ c)

end graded

def GradedCuspRegionAnnihilation : Prop := Calc → GeodesicAction → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf))
  (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m) (F : Flags C) σ, ∀ τ ∈ L.hecke, ∀ j : ℕ, L.K ≤ Kf → OpenLev L → σ.Nonempty →
  MakesClosedFormsExactInDegree w (parabolicRationalPoints Γ (F.par σ)) L j τ → AnnihilatesInDegree w Γ L j (fun T x => ∀ i ∈ σ, IsHighInCusp C i T x) τ

def GradedMayerVietorisAnnihilation : Prop := Calc → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf))
  (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T) (t : T) (k : ℕ),
  L.K ≤ Kf → OpenLev L →
  (∀ σ : Finset (Fin m), σ.Nonempty → σ.card ≤ k + 1 →
    AnnihilatesInDegree w Γ L (k + 1 - σ.card) (fun T x => ∀ j ∈ σ, IsHighInCusp C j T x) (a.op t)) →
  ∃ N : ℕ, ∀ β, Form w Γ L β → HasFormDegree k β → HasCompactSupportModLattice Γ (dExt w β) →
    ∃ η, Form w Γ L η ∧ HasFormDegree (k - 1) η ∧ (k = 0 → η = 0) ∧ HasCompactSupportModLattice Γ (heckeActionForm (a.op (t ^ N)) β - dExt w η)

def GradedCoreEigensystem : Prop := DeRhamInputs → DeRhamIsomorphism → GradedMayerVietorisAnnihilation → GradedCuspRegionAnnihilation → InteriorCohomologyFinite →
  ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => IsStarShapedChart S →
  ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m) (F : Flags C) (T : Type) [CommRing T]
    [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ), L.K ≤ Kf → OpenLev L → IsCompact (L.K : Set Gf) →
    (∀ σ : Finset (Fin m), σ.Nonempty → σ.card ≤ k + 1 →
      LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a (k + 1 - σ.card))) →
    ¬LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (latticeImage g) a k) →
    ∃ c, Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c ∧ ¬IsExactForm w (latticeImage g) L c ∧
      ∀ t, ∃ b, Form w (latticeImage g) L b ∧ heckeActionForm (a.op t) c - θ t • c = dExt w b

def MayerVietorisAnnihilation : Prop := Calc → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf))
  (L : ArithmeticGroupCohomology.Level ℂ Gf) (Kf : Subgroup Gf) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T) (R1 R2 : ℝ → G × Gf → Prop)
  (s1 s2 s3 : T) (j : ℕ), IsOpen (Kf : Set Gf) → L.K ≤ Kf → InvariantRegionFamily Γ S.K Kf R1 → InvariantRegionFamily Γ S.K Kf R2 →
  AnnihilatesInDegree w Γ L j R1 (a.op s1) → AnnihilatesInDegree w Γ L j R2 (a.op s2) →
  (0 < j → AnnihilatesInDegree w Γ L (j - 1) (fun T x => R1 T x ∧ R2 T x) (a.op s3)) →
  AnnihilatesInDegree w Γ L j (fun T x => R1 T x ∨ R2 T x) (a.op (s1 * s2 * s3))

def GradedMayerVietorisOfDegree : Prop := MayerVietorisAnnihilation → GradedMayerVietorisAnnihilation

end ArtinAllFieldsProofs.P3_11
