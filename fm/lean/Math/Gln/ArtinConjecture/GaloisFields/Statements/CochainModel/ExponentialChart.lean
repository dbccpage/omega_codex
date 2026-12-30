import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.PoincareLemma
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
def xPT : Type := EmbeddingsInPhi D j
instance : Fintype (xPT D j) := inferInstanceAs (Fintype (EmbeddingsInPhi D j))
def xPT.e {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ} (a : xPT D j) : D.K →+* ℂ := (show EmbeddingsInPhi D j from a).1
def xExp (Y : RealLieAlgebraCoordinates D j) : xPT D j → GL (Fin D.N) ℂ := fun a => eU D (Matrix.of (Y a))
section
variable [LinearOrder (xPT D j)]
abbrev xIx : Type := Σₗ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N
abbrev chartSymmetricPair := UnitaryBaseChange.symP D.N (xPT D j)
def chartBasisCoord (p : xIx D j) : RealLieAlgebraCoordinates D j := fun a r s => ((chartSymmetricPair D j).Y p).1 a r s
def xE (p : xIx D j) : ComplexLieAlgebraCoordinates D := rl D j (chartBasisCoord D j p)
def chartProjectionCoord (X : ComplexLieAlgebraCoordinates D) (p : xIx D j) : ℂ :=
  (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ (ofLex p).2 * ((1 / 2 : ℂ) • (X (ofLex p).1.e - X (cj D (ofLex p).1.e)))).trace
def xDet {k : ℕ} (P : Finset (xIx D j)) (hP : P.card = k) (X : Fin k → ComplexLieAlgebraCoordinates D) : ℂ :=
  (Matrix.of fun a m : Fin k => chartProjectionCoord D j (X m) (P.orderEmbOfFin hP a)).det
end
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def ChartP : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ),
  (∀ ι, Phi D j ι ↔ ¬ Phi D j (cj D ι)) ∧
  (∀ x ι, Phi D j ι → twistedInfiniteCoordinate D j (cj D ι) x = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (twistedInfiniteCoordinate D j ι x))) ∧
  (∀ x y, adelicFinitePart D x = adelicFinitePart D y → (∀ ι, Phi D j ι → twistedInfiniteCoordinate D j ι x = twistedInfiniteCoordinate D j ι y) → x = y) ∧
  (∀ (f : FiniteAdelicGL₁₁ D) (g : EmbeddingsInPhi D j → GL (Fin D.N) ℂ), ∃ h, adelicFinitePart D h = f ∧ ∀ ι : EmbeddingsInPhi D j, twistedInfiniteCoordinate D j ι.1 h = g ι) ∧
  ∀ Y, IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (ex D j Y)
def SmoothP : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)]
  (φ : (xPT D j → GL (Fin D.N) ℂ) → ℂ),
  (UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ ↔ ∀ g, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => φ (g * xExp D j Y))) ∧
  (UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ → ∀ g p, deriv (fun t : ℝ => φ (g * (chartSymmetricPair D j).ex ((chartSymmetricPair D j).Y p) t)) 0 =
    fderiv ℝ (fun Y : RealLieAlgebraCoordinates D j => φ (g * xExp D j Y)) 0 (chartBasisCoord D j p))
def LinAlgP : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (k : ℕ),
  (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (ω : ComplexLieAlgebraCoordinates D [⋀^Fin k]→ₗ[ℂ] W),
    (∀ X : Fin k → ComplexLieAlgebraCoordinates D, (∃ m, ∀ ι, X m (cj D ι) = X m ι) → ω X = 0) →
    ∀ X, ω X = ∑ P : {P : Finset (xIx D j) // P.card = k},
      xDet D j P.1 P.2 X • ω (fun m => xE D j (P.1.orderEmbOfFin P.2 m))) ∧
  (∀ (P : Finset (xIx D j)) (hP : P.card = k), ∃ A : ComplexLieAlgebraCoordinates D [⋀^Fin k]→ₗ[ℂ] ℂ, ∀ X, A X = xDet D j P hP X) ∧
  (∀ (P : Finset (xIx D j)) (hP : P.card = k) (X : Fin k → ComplexLieAlgebraCoordinates D), (∃ m, ∀ ι, X m (cj D ι) = X m ι) →
    xDet D j P hP X = 0) ∧
  (∀ (P : Finset (xIx D j)) (hP : P.card = k) (Q : Finset (xIx D j)) (hQ : Q.card = k),
    xDet D j P hP (fun m => xE D j (Q.orderEmbOfFin hQ m)) = if P = Q then 1 else 0) ∧
  (∀ κ, InUnitaryCompactSubgroup D κ → (fun a : xPT D j => κ a.e) ∈ (chartSymmetricPair D j).K ∧
    ∀ (P : Finset (xIx D j)) (hP : P.card = k) (X : Fin k → ComplexLieAlgebraCoordinates D),
      xDet D j P hP (fun m => ad D κ (X m)) = ∑ Q : {Q : Finset (xIx D j) // Q.card = k},
        ((UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp fun a => κ a.e) P Q.1 : ℝ) : ℂ) * xDet D j Q.1 Q.2 X) ∧
  ∀ (v : xIx D j → Finset (xIx D j) → ℂ) (Q : Finset (xIx D j)) (hQ : Q.card = k),
    (∑ i, UnitaryBaseChange.eps ℂ i *ᵥ v i) Q =
      ∑ m : Fin k, (-1 : ℂ) ^ (m : ℕ) * v (Q.orderEmbOfFin hQ m) (Q.erase (Q.orderEmbOfFin hQ m))
def ChevalleyEilenbergMinorFormula : Prop := ChartP → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)]
  (U : Subgroup (FiniteAdelicGL₁₁ D)) (n : ℕ) (β : Alt D ℂ n), β ∈ Om D j (triv D ℂ) U n →
  ∀ (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ ℂ) x,
    diagonalChevalleyEilenbergValue D j (triv D ℂ) n β X ℓ x = ∑ Q : {Q : Finset (xIx D j) // Q.card = n + 1}, xDet D j Q.1 Q.2 X *
      ∑ m : Fin (n + 1), (-1 : ℂ) ^ (m : ℕ) *
        rightDerivative₃ D j (fun y => ℓ (β (fun i => xE D j (Q.1.orderEmbOfFin Q.2 (m.succAbove i))) y))
          (chartBasisCoord D j (Q.1.orderEmbOfFin Q.2 m)) x
def ExBotOf2 : Prop := ChartP → SmoothP → LinAlgP → ChevalleyEilenbergMinorFormula → ExBotOf
end ArtinGalois.HarmonicFormComparison
