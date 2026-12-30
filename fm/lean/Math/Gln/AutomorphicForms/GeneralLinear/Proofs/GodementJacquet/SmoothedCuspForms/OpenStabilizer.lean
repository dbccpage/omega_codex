import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.TwistsTranslateSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SmoothedCuspForms.GrowthAndCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.OpenStabilisers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LevelOpenStabiliser
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem comm (C : AdelicGLComponentProperties k m) (v : Pl k) (y : G k m) (h : GL (Fin m) (v.adicCompletion k)) :
    y * (finitePlaceEmbedding v (gv v y))⁻¹ * finitePlaceEmbedding v h = finitePlaceEmbedding v h * (y * (finitePlaceEmbedding v (gv v y))⁻¹) := by
  apply C.ext
  · simp only [map_mul, map_inv, (C.jF _ _).1, inv_one, mul_one, one_mul]
  · intro u
    by_cases hu : u = v
    · subst hu
      simp only [map_mul, map_inv, (C.jF _ _).2.1, mul_inv_cancel, one_mul, mul_one]
    · simp only [map_mul, map_inv, (C.jF v _).2.2 u hu, inv_one, mul_one, one_mul]

theorem open_of_lev (C : AdelicGLComponentProperties k m) (B : AdeleComponentProperties k) (v : Pl k) {M : (Ad k)ˣ} {F : G k m → ℂ} (hL : Lev Set.univ M F) :
    IsOpen {x | ∀ g, F (g * finitePlaceEmbedding v x) = F g} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hc : ContinuousAt (fun x' : GL (Fin m) (v.adicCompletion k) => x⁻¹ * x') x :=
    (continuous_const.mul continuous_id).continuousAt
  have hN : ∀ᶠ y in 𝓝 (x⁻¹ * x), Near Set.univ 0 M (finitePlaceEmbedding v y) := by
    rw [inv_mul_cancel]; exact GeneralLinearForms.Proofs₂.PureFormTranslates.near_jFin C B v M
  filter_upwards [hc.eventually hN] with x' hx' g
  have e : x' = x * (x⁻¹ * x') := by group
  rw [e, map_mul, ← mul_assoc, hL _ _ hx', hx g]

variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

end GeneralLinearForms.GodementJacquet.LevelOpenStabiliser
