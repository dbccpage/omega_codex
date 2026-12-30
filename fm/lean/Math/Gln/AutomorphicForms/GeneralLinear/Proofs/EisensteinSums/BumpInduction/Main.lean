import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BumpInduction.RepresentationStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.BumpFunctionInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k]

theorem chi (hb : St_bas) (hp : St_psi) {c : k} (c0 : c ≠ 0) : Chi fun t : EE k => psi (algebraMap k _ c * infiniteInclusion t) := by
  have ce : ∀ t : EE k, algebraMap k (Ad k) c * infiniteInclusion t = infiniteInclusion (mixedEmbedding k c * t) := fun t => (hb k).ext _ _
    (by simp only [map_mul, ((hb k).alg c).1, ((hb k).infiniteEmbeddingComponents _).1]) fun v => by simp only [map_mul, ((hb k).infiniteEmbeddingComponents _).2, mul_zero]
  refine ⟨fun s t => by rw [map_add, mul_add, (hp k).1], ?_, (hp k).2.2.1.comp (continuous_const.mul (hb k).cont.2.1),
    mixedEmbedding k c⁻¹, fun t => ?_⟩
  · have := (hp k).2.2.2.1 0
    simpa using this
  · rw [ce, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul, psi_archimedean_inclusion (hb k) hp, archimedeanCharacter_eq_fourierChar_trace]

theorem all {χ : EE k → ℂ} (hχ : Chi χ) (l : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ a, Good χ l ε a ∧ Rep χ l a := by
  induction l with
  | zero =>
    refine fun ε e0 => ⟨fun _ => 1, ⟨continuous_const, rfl, fun u h _ => by simp [sup, hχ.zero], fun h _ =>
      ⟨1, 1, 1, fun a => a.elim0, by simpa using e0.le, Subsingleton.elim _ _, zero_le_one, by simp⟩⟩,
      fun n h B _ _ _ ρ φ _ sm => ⟨φ, sm, fun Λ _ g => by rw [Subsingleton.elim g 1, map_one, map_one]; simp⟩⟩
  | succ l ih =>
    intro ε e0
    obtain ⟨δ, d0, hd⟩ := rad (k := k) l e0
    obtain ⟨a, a1, a2⟩ := ih δ d0
    let β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k) := ⟨δ / 2, δ, by positivity, by linarith⟩
    exact ⟨stp χ β a, good_step hχ β hd a1, rep_step hχ β hd a2⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → ReductionTheory.St_mat → ArchimedeanKirillovLemma := by
  intro hb hp _ k _ _ m c ε c0 e0
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, a5⟩ := all (chi hb hp c0) m ε e0
  refine ⟨a, a1, a2, a3, a4, fun B _ _ _ ρ C r φ hC sm => a5 (m + 1) m.lt_succ_self B ρ φ ⟨|C|, r, fun y => (hC y).trans ?_⟩ sm⟩
  have n0 : 0 ≤ nm y := by unfold nm; positivity
  have n1 : nm y ≤ SmoothVectorOrbitMap.ht y := by
    show ‖y.val‖ + ‖y.inv‖ ≤ 1 + ‖y.val‖ + ‖y.inv‖
    linarith
  calc C * nm y ^ r ≤ |C| * nm y ^ r := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ _ := by gcongr

end GeneralLinearForms.Proofs₂.BumpFunctionInduction
