import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.AdelicPhase
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.BallIndicator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem locally_constant₂ {K : Type} [NormedField K] {Ψ : Mx n K → ℂ} (hΨ : Ψ ∈ TsF K n) : ∃ δ > 0, ∀ x z, dist x z < δ → Ψ x = Ψ z := by
  obtain ⟨hlc, hcs⟩ := hΨ
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun w : ℂ => Ψ ⁻¹' {w}) hcs.isCompact (fun w => hlc.isOpen_fiber w)
    (fun x _ => Set.mem_iUnion.2 ⟨Ψ x, rfl⟩)
  have key : ∀ x z, x ∈ tsupport Ψ → dist x z < δ → Ψ x = Ψ z := fun x z hx hd => by
    obtain ⟨i, hi⟩ := h x hx
    have h1 : Ψ x = i := hi (Metric.mem_ball_self hδ)
    have h2 : Ψ z = i := hi (by rwa [Metric.mem_ball, dist_comm])
    rw [h1, h2]
  refine ⟨δ, hδ, fun x z hd => ?_⟩
  by_cases hx : x ∈ tsupport Ψ
  · exact key x z hx hd
  · by_cases hz : z ∈ tsupport Ψ
    · exact (key z x hz (by rwa [dist_comm])).symm
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hz]

theorem decomp {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {Ψ : Mx n K → ℂ} (hΨ : Ψ ∈ TsF K n) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ → ∃ (X : Finset (Mx n K)) (c : Mx n K → ℂ), ∀ x, Ψ x = ∑ x₀ ∈ X, c x₀ * bl x₀ r x := by
  obtain ⟨δ, hδ, hc⟩ := locally_constant₂ hΨ
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨t, _, htf, hcov⟩ := hΨ.2.isCompact.finite_cover_balls hr
  let Q : Mx n K → Mx n K → Prop := fun x z => ∀ a b, ‖x a b - z a b‖ ≤ r
  have Qs : ∀ x z, Q x z → Q z x := fun x z h a b => by rw [norm_sub_rev]; exact h a b
  have Qt : ∀ x y z, Q x y → Q y z → Q x z := fun x y z h1 h2 a b => by
    have : x a b - z a b = (x a b - y a b) + (y a b - z a b) := by ring
    rw [this]; exact (hu _ _).trans (max_le (h1 a b) (h2 a b))
  have Qd : ∀ x z, Q x z → Ψ x = Ψ z := fun x z h => hc x z (by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((GeneralLinearForms.Proofs₂.LocalFourierIndicator.nle _ hr.le).2 h) hrδ)
  refine ⟨htf.toFinset, fun x₀ => Ψ x₀ / ((htf.toFinset.filter fun x' => Q x' x₀).card : ℂ), fun x => ?_⟩
  have e1 : ∑ x₀ ∈ htf.toFinset, Ψ x₀ / ((htf.toFinset.filter fun x' => Q x' x₀).card : ℂ) * bl x₀ r x =
      ∑ x₀ ∈ htf.toFinset.filter (fun x₀ => Q x x₀), Ψ x / ((htf.toFinset.filter fun x₀ => Q x x₀).card : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    unfold bl
    by_cases h : Q x x₀
    · rw [if_pos h, if_pos h, mul_one, Qd x₀ x (Qs _ _ h)]
      congr 3
      refine Finset.filter_congr fun x' _ => ⟨fun h' => Qt _ _ _ h (Qs _ _ h'), fun h' => Qt _ _ _ (Qs _ _ h') h⟩
    · rw [if_neg h, if_neg h, mul_zero]
  rw [e1, Finset.sum_const, nsmul_eq_mul]
  by_cases h0 : (htf.toFinset.filter fun x₀ => Q x x₀).card = 0
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    obtain ⟨x₀, hx₀, hb⟩ := Set.mem_iUnion₂.1 (hcov hx)
    have : x₀ ∈ htf.toFinset.filter fun x₀ => Q x x₀ := by
      rw [Finset.mem_filter]
      refine ⟨htf.mem_toFinset.2 hx₀, (GeneralLinearForms.Proofs₂.LocalFourierIndicator.nle (x - x₀) hr.le).1 ?_⟩
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hb).le
    rw [Finset.card_eq_zero] at h0
    rw [h0] at this; simp at this
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0)]

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
