import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAverages
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

abbrev RationalPointsSubgroup₂ (k : Type) [Field k] [NumberField k] (ι : Type) : AddSubgroup (ι → Ad k) :=
  AddSubgroup.pi Set.univ fun _ : ι => AdeleRing.principalSubgroup (𝓞 k) k

theorem ck (k : Type) [Field k] [NumberField k] : Countable k := by
  have h := Algebraic.countable ℚ k
  have e : {x : k | IsAlgebraic ℚ x} = Set.univ := Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
  rw [e] at h
  exact Set.countable_univ_iff.1 h

theorem mem_Gm (g : ι → Ad k) : g ∈ RationalPointsSubgroup₂ k ι ↔ ∃ ξ : ι → k, ra ξ = g := by
  simp only [RationalPointsSubgroup₂, AddSubgroup.mem_pi, Set.mem_univ, true_implies, AdeleRing.principalSubgroup,
    Subring.mem_toAddSubgroup, RingHom.mem_range]
  constructor
  · intro h; choose ξ hξ using h; exact ⟨ξ, funext hξ⟩
  · rintro ⟨ξ, rfl⟩ i; exact ⟨ξ i, rfl⟩

theorem cG : Countable (RationalPointsSubgroup₂ k ι) := by
  have := ck k
  have hs : Function.Surjective (fun ξ : ι → k => (⟨ra ξ, (mem_Gm _).2 ⟨ξ, rfl⟩⟩ : RationalPointsSubgroup₂ k ι)) := by
    rintro ⟨g, hg⟩; obtain ⟨ξ, rfl⟩ := (mem_Gm g).1 hg; exact ⟨ξ, rfl⟩
  exact hs.countable

theorem vaddInvariantMeasure_rational [(muA k).IsAddHaarMeasure] : VAddInvariantMeasure (RationalPointsSubgroup₂ k ι) (ι → Ad k) (muP k ι) := by
  have : (muP k ι).IsAddHaarMeasure := by unfold muP; infer_instance
  refine ⟨fun g s _ => ?_⟩
  exact measure_preimage_add (muP k ι) (g : ι → Ad k) s

end GeneralLinearForms.Proofs₂.AdelicAverages
