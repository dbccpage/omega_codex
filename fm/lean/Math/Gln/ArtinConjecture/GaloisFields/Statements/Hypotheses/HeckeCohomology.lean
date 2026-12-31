import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.BorelSerreBoundary
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.CyclicBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.CohomologicalHeckeSystems
open ArtinGalois.Fam ArtinGalois.BoundaryCompactSupportCohomology
variable {B : Base} (D : Datum B) {M : Type} [AddCommGroup M] [Module ℂ M]
def CohomologyEndomorphism₂ (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation ℂ (GL (Fin D.N) D.K) M)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (i : ℕ) : HcV D U σ i →ₗ[ℂ] HcV D U σ i :=
  ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map φ).hom
def comp (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) := fun a b => (g.val a b) w
def IsDoubleCosetHeckeOperator₃ (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation ℂ (GL (Fin D.N) D.K) M) (t : FiniteAdelicGL₁₁ D)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) : Prop :=
  ∀ (f : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₁ D), ((φ.hom f : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) g =
    ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), (f : FiniteAdelicGL₁₁ D → M) (g * Quotient.out h)
def IsLoc (w : RamanujanSelberg.Pl D.K) (j : ℕ) (ϖ : (w.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D) : Prop :=
  ∀ (a b : Fin D.N) (w' : RamanujanSelberg.Pl D.K), comp D t w' a b =
    if a = b then (if h : w' = w ∧ a.val < j then h.1 ▸ (ϖ : w.adicCompletion D.K) else 1) else 0
def IsProd (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  (∀ g : FiniteAdelicGL₁₁ D, g ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp D g w) ∧ ∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w D.N
def ev (w : RamanujanSelberg.Pl D.K) (j : ℕ) (a : Multiset ℂ) : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j
def GeneralisedHeckeEigenspace₂ (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation ℂ (GL (Fin D.N) D.K) M) (S : Set (RamanujanSelberg.Pl D.K))
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ) : Submodule ℂ (HcV D U σ i) :=
  ⨅ (w : RamanujanSelberg.Pl D.K) (_ : w ∉ S) (j : Fin (D.N + 1)) (ϖ : (w.adicCompletion D.K)ˣ) (_ : RamanujanSelberg.Unif w ϖ) (t : FiniteAdelicGL₁₁ D) (_ : IsLoc D w j ϖ t) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ))
      (_ : IsDoubleCosetHeckeOperator₃ D U σ t φ), ⨆ k : ℕ, LinearMap.ker ((CohomologyEndomorphism₂ D U σ φ i - ev D w j (A w) • 1) ^ k)
end ArtinGalois.CohomologicalHeckeSystems

namespace ArtinGalois.CohomologicalHeckeSystems
open ArtinGalois.Fam ArtinGalois.BoundaryCompactSupportCohomology ArtinGalois.Aut
variable {B : Base} (D : Datum B)
abbrev rK : ℕ := Fintype.card (InfinitePlace D.K)
def hInf (i : ℕ) : ℕ := if D.β ≤ i ∧ i ≤ D.βs then Nat.choose (D.N * rK D - 1) (i - D.β) else 0
def Fix {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)) : Submodule ℂ σ.V :=
  ⨅ g ∈ Uw, LinearMap.ker (σ.π g - 1)
def DimFix (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (φ : RamanujanSelberg.G D.K D.N → ℂ) (d : ℕ) : Prop :=
  ∃ σ : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w φ (σ w)) ∧
    d = ∏ᶠ w : RamanujanSelberg.Pl D.K, Module.finrank ℂ (Fix (σ w) (Uw w))
end ArtinGalois.CohomologicalHeckeSystems
