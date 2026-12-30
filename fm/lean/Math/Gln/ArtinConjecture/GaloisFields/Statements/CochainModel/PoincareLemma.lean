import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ProductCoefficientSystem
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
def twL {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) :
    (RamanujanSelberg.G D.K D.N → V) →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) where
  toFun f x := ρi (fun ι => twistedInfiniteCoordinate D j ι x) (f x)
  map_add' f g := by funext x; simp
  map_smul' c f := by funext x; simp
def tw {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (k : ℕ) (ω : Alt D V k) : Alt D V k := (twL D j ρi).compAlternatingMap ω
abbrev triv (V : Type) [AddCommGroup V] [Module ℂ V] : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V := 1
def ExT (U : Subgroup (FiniteAdelicGL₁₁ D)) : Prop := ∀ (n : ℕ) (ω : Alt D ℂ (n + 1)), ω ∈ Om D j (triv D ℂ) U (n + 1) →
  (∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) (n + 1) ω X ℓ x = 0) →
  ∃ β ∈ Om D j (triv D ℂ) U n, ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) n β X ℓ x = ℓ (ω X x)
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def PoincareSymmetricSpaceChartStarShaped : Prop := ∀ (N : ℕ) (I : Type) [Fintype I] [LinearOrder I], LocallySymmetricDeRham.IsStarShapedChart (UnitaryBaseChange.symP N I)
def UntwistByCoefficients : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ (U : Subgroup (FiniteAdelicGL₁₁ D)) (n : ℕ) (ω : Alt D V n),
    (ω ∈ Om D j ρi U n ↔ tw D j ρi n ω ∈ Om D j (triv D V) U n) ∧
    (ω ∈ Om D j ρi U n → ∀ X (ℓ : Module.Dual ℂ V) x,
      diagonalChevalleyEilenbergValue D j (triv D V) n (tw D j ρi n ω) X ℓ x = diagonalChevalleyEilenbergValue D j ρi n ω X (ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x)) x)
def ExBot : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ), ExT D j ⊥
def ExBotOf : Prop := PoincareSymmetricSpaceChartStarShaped → ExBot
def ExUp : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D)), ExT D j ⊥ → ExT D j U
def PoincareLemmaOfUntwisting : Prop := UntwistByCoefficients → ExBot → ExUp → DeRhamPoincareLemma
end ArtinGalois.HarmonicFormComparison
