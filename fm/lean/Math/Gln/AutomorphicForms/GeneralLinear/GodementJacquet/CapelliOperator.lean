import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.ModerateGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def capelliDeterminant {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} (E : Fin n → Fin n → R) (u : ℂ) : R := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) •
  ((List.finRange n).map fun b => E (σ b) b + if σ b = b then algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod
def HasContinuousDerivativesAlong {k : Type} [Field k] [NumberField k] {n : ℕ} (j : GL (Fin n) ℝ →* G k n) (Φ : G k n → ℂ) : Prop :=
  SmoothAt j Φ ∧ ∀ w, Continuous fun g : G k n => wd w (fun x => Φ (g * j x)) 1

def St_lie : Prop := ∀ (n : ℕ) (f : GL (Fin n) ℝ → ℂ), IsSmoothOnRealGroup f → ∀ (a b c d : Fin n) x, wd [(a, b), (c, d)] f x - wd [(c, d), (a, b)] f x =
  (if b = c then wd [(a, d)] f x else 0) - if d = a then wd [(c, b)] f x else 0
def ColumnDeterminantConjInvariant : Prop := ∀ (R : Type) [Ring R] [Algebra ℂ R] (n : ℕ) (E : Fin n → Fin n → R) (y : GL (Fin n) ℂ),
  (∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - if d = a then E c b else 0) →
  ∀ u, capelliDeterminant (fun a b => ∑ c, ∑ d, (y.inv c a * y.val b d) • E c d) u = capelliDeterminant E u
def CapelliCommutesRightTranslation : Prop := ∀ (n : ℕ) (f : GL (Fin n) ℝ → ℂ) (u : ℂ) (x y : GL (Fin n) ℝ), IsSmoothOnRealGroup f →
  capelli (MonoidHom.id _) u (fun z => f (z * y)) x = capelli (MonoidHom.id _) u f (x * y)
def CapelliAsIteratedDerivatives : Prop := ∀ (n : ℕ) (u : ℂ), ∃ (s : Finset (List (Fin n × Fin n))) (c : List (Fin n × Fin n) → ℂ), ∀ f : GL (Fin n) ℝ → ℂ, IsSmoothOnRealGroup f →
  ∀ x, capelli (MonoidHom.id _) u f x = ∑ w ∈ s, c w * wd w f x
def RealConvolutionSmoothing : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (Φ Φ' : G k n → ℂ) β, Continuous Φ → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → Cnv volume (infinitePlaceEmbedding _ e) β Φ Φ' →
  HasContinuousDerivativesAlong (infinitePlaceEmbedding _ e) Φ' ∧ ∀ l, InfAt (infinitePlaceEmbedding _ e) Φ l → InfAt (infinitePlaceEmbedding _ e) Φ' l

end GeneralLinearForms.GodementJacquet
