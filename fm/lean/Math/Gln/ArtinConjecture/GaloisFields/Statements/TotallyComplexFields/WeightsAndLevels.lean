import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.RCt
open AutomorphicCohomology (cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology TS principalLevel₂ heckeEigensystemOfHom IsSph)
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ)
structure WeightWithModels where
  a : (E →+* ℂ) → Fin N → ℤ
  anti : ∀ τ, Antitone (a τ)
  d : AutomorphicRepresentationsGL.CP E → ℕ
  d' : AutomorphicRepresentationsGL.CP E → ℕ
  ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ
  ξ' : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d' i) ℂ
  hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (AutomorphicRepresentationsGL.coE i)) (ξ i)
  hw' : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (ξ' i)
variable {E N}
abbrev WeightWithModels.δ (l : WeightWithModels E N) : Type := ∀ i, Fin (l.d i) × Fin (l.d' i)
def WeightWithModels.ent (l : WeightWithModels E N) (x : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) (p q : l.δ) : ℂ :=
  ∏ i, l.ξ i (x i) (p i).1 (q i).1 * l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x i)) (p i).2 (q i).2
def IsWt (a : (E →+* ℂ) → Fin N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) : Prop :=
  ∃ (l : WeightWithModels E N) (e : V ≃ₗ[ℂ] (l.δ → ℂ)), l.a = a ∧ ∀ γ v p,
    e (ρ γ v) p = ∑ q, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * e v q
def IsAlgebraicRepresentationGL {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) : Prop :=
  ∃ (R : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix δ δ ℂ) (m : ℕ) (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ),
    (∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)) ∧
    ∀ γ, W γ = R fun τ => Matrix.GeneralLinearGroup.map τ γ
structure IsLevelOutsideGL (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) : Prop where
  prod : ∃ J, IsLev J ∧ L.K = prodGL J ∧ ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin N)
  ker : ∃ J, IsLev J ∧ (∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ∧ ∀ x : L.K, x.1 ∈ prodGL J → L.χ x = 1
def IsSphericalHeckeOperatorGL {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (v : Pl E) (k : ℕ) (t : T) : Prop :=
  a.op t - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k) ∈ L.ideal
variable (N) in
def IsIsobaricSystem (r : ℕ) (S : Finset (Pl E)) (c : Pl E → ℕ → ℂ) : Prop := ∃ B : AutomorphicTensorProduct.Isob E, r ≤ B.card ∧ AutomorphicTensorProduct.rank B = N ∧
  (∀ π ∈ B, (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) ∧
  ∀ v ∉ S, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI B v)
def LocEig {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : Cusp E (Fin N)) : Prop :=
  ∀ w, ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : localToAdelicGL w z ∈ L.K), (Pi.loc w).π z y = (L.χ ⟨localToAdelicGL w z, h⟩ : ℂ) • y) ∧
    ∀ t z, a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) z ∈ L.ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
def AllG (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ) (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (T : Type)
    [CommRing T] [Algebra ℂ T], L.Act T → Prop) : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ)
  (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V)
  (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  0 < N → IsWt wt ρ → IsLevelOutsideGL L S → P E N wt V ρ L S T a
def A2i : Prop := AllG fun E _ _ N wt V _ _ ρ L S T _ _ a => ∀ (Pi : Cusp E (Fin N)) (y : ∀ w, (Pi.loc w).Y), Pi.Wt wt →
  (∀ w, y w ≠ 0 ∧ ∀ z (h : localToAdelicGL w z ∈ L.K), (Pi.loc w).π z (y w) = (L.χ ⟨localToAdelicGL w z, h⟩ : ℂ) • y w) →
  ∃ (k : ℕ) (x : coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k), cohomologyBottomDegree E N ≤ k ∧ k ≤ cohomologyBottomDegree E N + lz E N ∧ x ≠ 0 ∧
    ∀ t w z (s : ℂ), a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) z ∈ L.ideal →
      (Pi.loc w).π.asAlgebraHom z (y w) = s • y w → t • x = algebraMap ℂ T s • x
def A2o : Prop := AllG fun E _ _ N wt V _ _ ρ L S T _ _ a => ∀ (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (k : ℕ)
  (x : coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k),
  (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, IsSphericalHeckeOperatorGL a v j (s v j)) → x ≠ 0 → (∀ t, t • x = algebraMap ℂ T (θ t) • x) →
  ¬ IsIsobaricSystem N 2 S (fun v j => θ (s v j)) →
  (cohomologyBottomDegree E N ≤ k ∧ k ≤ cohomologyBottomDegree E N + lz E N) ∧ ∃ Pi : Cusp E (Fin N), Pi.Wt wt ∧ LocEig a θ Pi
def FrN : Prop := AllG fun E _ _ N wt V _ _ ρ L S T _ _ a => ∀ (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (k : ℕ),
  (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, IsSphericalHeckeOperatorGL a v j (s v j)) →
  (¬ IsIsobaricSystem N 1 S (fun v j => θ (s v j)) ∨ (¬ IsIsobaricSystem N 2 S (fun v j => θ (s v j)) ∧ (k < cohomologyBottomDegree E N ∨ cohomologyBottomDegree E N + lz E N < k))) →
  LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k)
variable (E N) in
def ParabolicCohomologyVanishing₂ (r : ℕ) (σ : Finset ℕ) : Prop := ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a : (principalLevel₂ N m).Act (TS S N)) (δ : Type)
  [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (θ : TS S N →ₐ[ℂ] ℂ) (k : ℕ), (∀ v ∉ S, m v = 0) → IsSph a →
  IsAlgebraicRepresentationGL W → ¬ IsIsobaricSystem N r S (heckeEigensystemOfHom θ) → LocalisationVanishes (RingHom.ker θ)
    (coefficientCohomology a (matRep (W.comp (standardParabolic E N σ).subtype)) ((rationalToAdelicGL₅ E N).comp (standardParabolic E N σ).subtype) k)
def ParDAll : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ), 0 < N →
  (∀ σ : Finset ℕ, ParabolicCohomologyVanishing₂ E N 1 σ) ∧ ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing₂ E N 2 σ
def GeneralLinearGeometryStatement : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (K : Subgroup (GLa E N)), 0 < N →
  IntegralDuality.IsGeneralLinearLevel K → IsTorsionFreeLevel (rationalToAdelicGL₅ E N) K → IntegralDuality.HasGeo (rationalToAdelicGL₅ E N) K (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep E (Fin N))).spanDownwardFamily
    (Fintype.card (AutomorphicRepresentationsGL.CP E) * N ^ 2 - 1)
end ArtinGalois.RCt
