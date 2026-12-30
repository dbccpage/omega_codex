import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPlaceFactorisation
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem gr_eq [IsTotallyReal k] (τ : k →+* ℂ) {g h : G k n} (e : glInfiniteComponent g = glInfiniteComponent h) : gr τ g = gr τ h := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  have := congrArg (fun u : GL (Fin n) (EE k) => u.val i j) e
  change pinf (g.val i j) = pinf (h.val i j) at this
  change (pinf (g.val i j)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ =
    (pinf (h.val i j)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩
  rw [this]

theorem gr_jFin [IsTotallyReal k] (Cm : AdelicGLComponentProperties k n) (τ : k →+* ℂ) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) :
    gr τ (finitePlaceEmbedding v x) = 1 := by
  rw [gr_eq τ (h := 1) (by rw [(Cm.jF v x).1, map_one]), map_one]

variable {T : Finset (Pl k)} {b : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ} {s : Pl k → Multiset ℂ}

end GeneralLinearForms.GodementJacquet.RealPlaceFactorisation
