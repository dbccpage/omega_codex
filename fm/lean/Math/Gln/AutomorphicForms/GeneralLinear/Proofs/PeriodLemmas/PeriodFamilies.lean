import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.PeriodBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem boundedContinuous_period_of_bounded_family (hsl : ReductionTheory.St_sl) (hn : 0 < n) (Φ : G k n → G k n → ℂ) (hΦ : ∀ y, IsGoodIntegrand (Φ y))
    (hc : Continuous fun p : G k n × G k n => Φ p.1 p.2) (C : ℝ) (hC : ∀ y g, ‖Φ y g‖ ≤ C) :
    Bc (fun y => per 0 (Φ y)) := by
  obtain ⟨B, hB⟩ := sl_good (k := k) hsl hn
  refine ⟨?_, B * C, fun y => (hB _ (hΦ y) C (hC y)).1⟩
  have h1 : Integrable (fun _ : G k n => C) ((qm k n n).restrict S0) := by
    have := (Integrable.norm (hB (fun _ => (1 : ℂ)) (Gf_const_fun 1) 1 (fun _ => by simp)).2.1).const_mul C
    simpa using this
  simp only [period_zero_eq_setIntegral]
  exact continuous_of_dominated (fun y => (hΦ y).cont.aestronglyMeasurable) (fun y => ae_of_all _ (hC y)) h1
    (ae_of_all _ fun g => hc.comp (continuous_id.prodMk continuous_const))

theorem inverseTranspose_one₇ {R : Type} [CommRing R] : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by simp [transposeInverse₃])

theorem inverseTranspose_finiteEmbedding (hc : AdelicAnalysis.St_cmp) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) :
    transposeInverse₃ (finitePlaceEmbedding v x : G k n) = finitePlaceEmbedding v (transposeInverse₃ x) := by
  have C := hc k n
  have hi : ∀ y : G k n, glInfiniteComponent (transposeInverse₃ y) = transposeInverse₃ (glInfiniteComponent y) := fun y => map_tinv' _ y
  have hv : ∀ w (y : G k n), gv w (transposeInverse₃ y) = transposeInverse₃ (gv w y) := fun w y => map_tinv' _ y
  refine C.ext _ _ (by rw [hi, (C.jF v x).1, (C.jF v _).1, inverseTranspose_one₇]) fun w => ?_
  rw [hv]
  by_cases hw : w = v
  · subst hw; rw [(C.jF w x).2.1, (C.jF w _).2.1]
  · rw [(C.jF v x).2.2 w hw, (C.jF v _).2.2 w hw, inverseTranspose_one₇]

end GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound
