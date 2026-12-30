import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.TermContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem continuous_archimedeanNorm {n : ℕ} : Continuous (nm : GL (Fin n) (EE k) → ℝ) := by
  show Continuous fun y : GL (Fin n) (EE k) => ‖y.val‖ + ‖y.inv‖
  exact (continuous_norm.comp Units.continuous_val).add (continuous_norm.comp Units.continuous_coe_inv)

theorem part1 (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (hD : X.Dec) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) : ContinuousOn X.B (SmallerGroupLocus X.S) := by
  intro g1 h1
  have hC := K.cmp k (m + 1)
  obtain ⟨hh, g₀, hO, hi, eg⟩ := dec K X.S g1 h1
  obtain ⟨C, r, hC0, hU⟩ := unif K X hB hD C0 hP g₀ hO 0 (lnd hh)
  set W : Set (G k (m + 1)) := {g | Near Set.univ 1 X.M (g1⁻¹ * g)} ∩ {g | nm (glInfiniteComponent g) < nm (glInfiniteComponent g1) + 1} with hW
  have hWn : W ∈ 𝓝 g1 := by
    refine Filter.inter_mem ?_ ?_
    · have hc : ContinuousAt (fun g : G k (m + 1) => g1⁻¹ * g) g1 := (continuous_const.mul continuous_id).continuousAt
      have h0 : {y : G k (m + 1) | Near Set.univ 1 X.M y} ∈ 𝓝 (g1⁻¹ * g1) := by
        rw [inv_mul_cancel]
        exact hC.opn 1 X.M one_pos
      exact hc.preimage_mem_nhds h0
    · exact (isOpen_lt (continuous_archimedeanNorm.comp hC.cont.1) continuous_const).mem_nhds (by simp)
  have hb : ∀ (j : ℕ) (g : G k (m + 1)), g ∈ SmallerGroupLocus X.S ∩ W →
      ‖tm X j g‖ ≤ (1 / 2) ^ j * (C * (nm (glInfiniteComponent g1) + 1) ^ r) := by
    rintro j g ⟨hg, hN, hn⟩
    obtain ⟨a, ha⟩ := h1 X.v hB.mem
    obtain ⟨a', ha'⟩ := hg X.v hB.mem
    have hc : gv X.v (g1⁻¹ * g) = up m.le_succ (a⁻¹ * a') := by
      rw [map_mul, map_inv, ha, ha', map_mul, map_inv]
    have e1 : g = g1 * (g1⁻¹ * g) := by group
    have e2 : g1 * jE (glInfiniteComponent (g1⁻¹ * g)) = uh hh * (jE (glInfiniteComponent g) * g₀) := by
      have e3 : g₀ * jE (glInfiniteComponent (g1⁻¹ * g)) = jE (glInfiniteComponent (g1⁻¹ * g)) * g₀ :=
        comm K.cmp _ _ (Or.inl hi) (fun u => Or.inr ((hC.jE _).2 u))
      have e4 : glInfiniteComponent g = glInfiniteComponent g1 * glInfiniteComponent (g1⁻¹ * g) := by rw [← map_mul]; congr 1
      have e5 : g1 * jE (glInfiniteComponent (g1⁻¹ * g)) = uh hh * (jE (glInfiniteComponent g1) * g₀) * jE (glInfiniteComponent (g1⁻¹ * g)) :=
        congrArg (· * jE (glInfiniteComponent (g1⁻¹ * g))) eg
      rw [e5, mul_assoc, mul_assoc, e3, e4, map_mul jE, mul_assoc]
    have h2 := hU j (glInfiniteComponent g) hh le_rfl
    rw [← e2, ← red K X hB C0 hP j g1 _ 1 hN _ hc, ← e1] at h2
    refine h2.trans ?_
    have := nm0 (glInfiniteComponent g)
    have hn' : nm (glInfiniteComponent g) ≤ nm (glInfiniteComponent g1) + 1 := le_of_lt hn
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    gcongr
  have hs : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j * (C * (nm (glInfiniteComponent g1) + 1) ^ r) :=
    (hasSum_geometric_two.mul_right _).summable
  have hc : ContinuousOn (fun g => ∑' j, tm X j g) (SmallerGroupLocus X.S ∩ W) :=
    continuousOn_tsum (fun j => (continuous_series_term X hB C0 hP j).continuousOn) hs hb
  have hc2 : ContinuousOn X.B (SmallerGroupLocus X.S ∩ W) := by
    have : X.B = fun g => ((-X.α) ^ m)⁻¹ * √(q X.v) ^ m * ∑' j : ℕ, tm X j g := funext (series_eq_mul_tsum_term X)
    rw [this]
    exact continuousOn_const.mul hc
  exact (hc2 g1 ⟨h1, mem_of_mem_nhds hWn⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hWn)

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_hpR → St_Bcv := by
  intro K _ hR k _ _ _ _ m X hB hD
  obtain ⟨C0, hP⟩ := hpOf hR X hB
  exact ⟨part1 K X hB hD C0 hP, fun g₀ hg ν b => part2 K X hB hD C0 hP g₀ hg ν b⟩

end GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
