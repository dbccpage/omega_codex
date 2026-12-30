import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def IsLevelRepresentation (l : ℕ) [Fact l.Prime] (k : ℕ) {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (S : Set (ValuationSubring C))
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j) ∧
    (∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.InertAt g w → W g = 1) ∧
    ∀ g i j, FunctionFieldLFunctionRoots.InPowMulIntegralClosure l k ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)

def LevelFourOrdinaryFiniteness : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (FunctionFieldLFunctionRoots.EllAdicAlgClosure l) NNReal,
    v (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (S : Set (ValuationSubring K)),
    S.Finite → ∀ W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E, IsLevelRepresentation l 4 S W →
    (∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w ∉ S ∧ FunctionFieldLFunctionRoots.OrdAt l v j W w) →
    {s : ValuationSubring K | s ≠ ⊤ ∧ s ∉ S ∧
      ∃ w : ValuationSubring (HE.Cl K), HE.below w = s ∧ ¬ FunctionFieldLFunctionRoots.OrdAt l v j W w}.Finite

def LevelFourOrdinaryRationalPlace : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (FunctionFieldLFunctionRoots.EllAdicAlgClosure l) NNReal,
    v (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (S : Set (ValuationSubring K)),
    S.Finite → ∀ W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E, IsLevelRepresentation l 4 S W →
  ∀ x0 : B.HPlace ka K, x0.deg = 1 → x0.1 ∉ S →
    (∃ w : ValuationSubring (HE.Cl K), HE.below w = x0.1 ∧ FunctionFieldLFunctionRoots.OrdAt l v j W w) →
  ∀ Si : Finset (B.HPlace ka K), (∀ s ∈ S, s ≠ ⊤ → ∃ V ∈ Si, V.1 = s) →
    (∀ V : B.HPlace ka K, V ∉ Si → ∀ w : ValuationSubring (HE.Cl K), HE.below w = V.1 →
      FunctionFieldLFunctionRoots.OrdAt l v j W w) →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
    (∀ V ∈ Si, V.1.valuation (a - 1) < 1) →
  ∀ (fr : B.HPlace ka K → HE.GK K) (fw : B.HPlace ka K → ValuationSubring (HE.Cl K)),
    (∀ V, HE.below (fw V) = V.1 ∧ HE.FrobAt (fr V) (fw V)) →
    v ((∏ᶠ V : B.HPlace ka K, (j (HE.tau W (fr V)) * (FunctionFieldLFunctionRoots.qw (fw V) : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) ^ (D V)) - 1) < 1

def Lev : Prop := LevelFourOrdinaryFiniteness ∧ LevelFourOrdinaryRationalPlace

def DeterminantOneTwist : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K]
  (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (S : Set (ValuationSubring K))
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsLevelRepresentation l 4 S W →
    ∃ (E' : Type) (_ : Field E') (_ : Algebra ℚ_[l] E') (_ : FiniteDimensional ℚ_[l] E')
      (_ : TopologicalSpace E') (_ : IsModuleTopology ℚ_[l] E') (ι : E →ₐ[ℚ_[l]] E')
      (j' : E' →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (W' : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E'),
      j'.comp ι = j ∧
      IsLevelRepresentation l 3 {s | s ∈ S ∧ ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w = s ∧
        ∃ g, HE.InertAt g w ∧ W g ≠ 1} W' ∧
      (∀ g, Matrix.det (W' g : Matrix (Fin 2) (Fin 2) E') = 1) ∧
      ∀ g, HE.tau W' g = ι (HE.tau W g)

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def LaL {R : Type} [CommRing R] (S : Finset (B.HPlace ka K)) (la : B.HDiv ka K → R) : Prop :=
  la 0 = 1 ∧ (∀ E E' : B.HDiv ka K, Disjoint E.support E'.support → la (E + E') = la E * la E') ∧
    (∀ x ∉ S, ∀ n : ℕ, la (Finsupp.single x ((n : ℤ) + 2)) =
      la (Finsupp.single x 1) * la (Finsupp.single x ((n : ℤ) + 1)) -
        ((Nat.card ka ^ x.deg : ℕ) : R) * la (Finsupp.single x (n : ℤ))) ∧
    (∀ x ∈ S, ∀ n : ℕ, la (Finsupp.single x (n : ℤ)) = la (Finsupp.single x 1) ^ n) ∧
    ∀ x ∈ S, la (Finsupp.single x 1) ^ 2 = 1

def FunctionalEquationWithLevel {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (x0 : B.HPlace ka K)
    (S : Finset (B.HPlace ka K)) (la : B.HDiv ka K → PadicAlgCl l) : Prop :=
  ∀ (M : Finset (B.HPlace ka K)) (ch : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgCl l)ˣ), x0 ∉ M →
    FunctionFieldLFunctionRoots.IsHecke M ch → FunctionFieldLFunctionRoots.TrivAt x0 ch → ∀ j : ℤ,
      FunctionFieldLFunctionRoots.HeckeGaussSum₂ ψ om pi K0 ch (FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch) * (Nat.card ka : PadicAlgCl l) ^ (-j) *
          FunctionFieldLFunctionRoots.cf pi la ch (FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch) j =
        (∏ v ∈ S \ FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch, (-(la (Finsupp.single v 1)) *
            (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single v 1)) : PadicAlgCl l))) *
          FunctionFieldLFunctionRoots.HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch) *
            (Nat.card ka : PadicAlgCl l) ^ (-(2 * (2 * g - 2 + (FunctionFieldLFunctionRoots.fD (FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch)).deg) +
              (FunctionFieldLFunctionRoots.fD (S \ FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch)).deg - j)) *
          FunctionFieldLFunctionRoots.cf pi la ch⁻¹ (FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch) (2 * (2 * g - 2 + (FunctionFieldLFunctionRoots.fD (FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch)).deg) +
              (FunctionFieldLFunctionRoots.fD (S \ FunctionFieldLFunctionRoots.HeckeConductorPlaces M ch)).deg - j)

structure AutomorphicLevelData (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    extends FunctionFieldLFunctionRoots.AD l ka K where
  S : Finset (B.HPlace ka K)

variable {l : ℕ} [Fact l.Prime]

def AutomorphicLevelData.IsAdmissibleAutomorphicLevelData (d : AutomorphicLevelData l ka K) : Prop :=
  d.p.Prime ∧ l ≠ d.p ∧ d.v (d.p : PadicAlgCl l) < 1 ∧ Finite ka ∧ CharP ka d.p ∧
    B.IsFunField ka K ∧ FunctionFieldLFunctionRoots.WeilDifferentialData ka K d.g d.K0 d.om ∧ d.ψ ≠ 1 ∧ (∀ V, B.IsUnif V (d.pi V : K)) ∧
    d.x0.deg = 1 ∧ d.x0 ∉ d.S ∧ LaL d.S d.la ∧ FunctionalEquationWithLevel d.g d.K0 d.om d.ψ d.pi d.x0 d.S d.la ∧
    FunctionFieldLFunctionRoots.DivisorPlaceFiniteness ka K ∧ FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K

def OrdinaryLevelConclusion (d : AutomorphicLevelData l ka K) : Prop :=
  d.v (d.la (Finsupp.single d.x0 1)) = 1 →
    {x : B.HPlace ka K | d.v (d.la (Finsupp.single x 1)) ≠ 1}.Finite ∧
    ∀ Si : Finset (B.HPlace ka K), d.S ⊆ Si →
      (∀ x : B.HPlace ka K, d.v (d.la (Finsupp.single x 1)) ≠ 1 → x ∈ Si) →
      ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
        (∀ V ∈ Si, V.1.valuation (a - 1) < 1) →
        d.v ((∏ᶠ x : B.HPlace ka K, d.la (Finsupp.single x 1) ^ (D x)) - 1) < 1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
