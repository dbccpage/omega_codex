import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.ModerateGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.TwistsAndSmoothing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis
def pt {k : Type} [Field k] [NumberField k] (t : Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ℝ) : EE k :=
  ∑ j, t j • mixedEmbedding.latticeBasis k j
def RealBoxMeanFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (F : (ι → Ad k) → ℂ) (L : ℕ), L ≠ 0 → Continuous F → Per F →
  (∀ x y : ι → Ad k, (∀ i, pinf (y i) = 0 ∧ IsIntegralAdele₂ (y i)) → F (x + L • y) = F x) →
  ∫ t in Set.Icc (0 : ι → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ℝ) fun _ _ => L, F (fun i => infiniteInclusion (pt (t i))) =
    (L : ℂ) ^ (Fintype.card ι * Module.finrank ℚ k) * avg F
def St_cont : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (φ : G k n → ℂ) M, Lev Set.univ M φ → (∀ g : G k n, Continuous fun y : GL (Fin n) (EE k) => φ (jE y * g)) → Continuous φ
def IntegerLevelIdeleExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (N : ℕ), N ≠ 0 → (∃ M : (Ad k)ˣ, pinf M.val = 1 ∧ ∀ v, pv v M.val = N) ∧
  ∀ (S : Finset (Pl k)) (M : (Ad k)ˣ), IsModulus₂ (S : Set (Pl k)) M → (∀ v ∈ S, (N : 𝓞 k) ∈ v.asIdeal) → ∃ e : ℕ, ∀ v, ‖(N : v.adicCompletion k) ^ (e + 1)‖ ≤ ‖pv v M.val‖

end GeneralLinearForms.TwistsAndSmoothing
