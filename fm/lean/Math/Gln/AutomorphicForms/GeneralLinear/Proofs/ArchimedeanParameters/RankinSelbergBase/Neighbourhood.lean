import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.RankinSelbergNeighbourhood
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem nb {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (O : Set (GL (Fin n) 𝕜)) (hO : O ∈ 𝓝 (1 : GL (Fin n) 𝕜)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : GL (Fin n) 𝕜, (∀ i j, ‖(x.val - 1) i j‖ ≤ ε) → x ∈ O := by
  have he : Topology.IsOpenEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := Units.isOpenEmbedding_val
  have h1 : Units.val '' O ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) 𝕜) := by
    have := he.image_mem_nhds (x := 1) |>.2 hO
    simpa using this
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hp : 0 ≤ δ / (2 * ((n : ℝ) + 1)) := by positivity
  refine ⟨δ / (2 * (n + 1)), by positivity, fun x hx => ?_⟩
  have hx1 : x.val ∈ ball (1 : Matrix (Fin n) (Fin n) 𝕜) δ := by
    rw [mem_ball, dist_eq_norm]
    have : ‖x.val - 1‖ ≤ n * (δ / (2 * (n + 1))) := by
      rw [Matrix.linfty_opNorm_def]
      have h0 : ∀ i : Fin n, ∑ j, ‖(x.val - 1) i j‖₊ ≤ (n : NNReal) * ⟨δ / (2 * (n + 1)), hp⟩ := by
        intro i
        refine le_trans (Finset.sum_le_card_nsmul _ _ (⟨δ / (2 * (n + 1)), hp⟩ : NNReal) fun j _ => hx i j) ?_
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq rfl
      have h2 := Finset.sup_le (s := Finset.univ) (f := fun i : Fin n => ∑ j, ‖(x.val - 1) i j‖₊) fun i _ => h0 i
      exact_mod_cast h2
    have h3 : (n : ℝ) * (δ / (2 * (n + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨y, hy, e⟩ := hb hx1
  rwa [← Units.ext e]

theorem main : ArchimedeanWhittakerIntegrals.St_hg → LocalMeanNonvanishing := by
  intro hhg 𝕜 _ _ _ μ hμ n V hV hV1
  obtain ⟨ν, _, _, _, hν⟩ := hhg 𝕜 μ hμ n
  have hO : V ⁻¹' ball (V 1) (‖V 1‖ / 2) ∈ 𝓝 (1 : GL (Fin n) 𝕜) := hV.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos (norm_pos_iff.2 hV1)))
  obtain ⟨ε, hε, hn⟩ := nb n _ hO
  refine ⟨ε, hε, fun β hβ hβ0 hsup hi h1 => ?_⟩
  have iβ : Integrable (fun x => (β x : ℂ)) ν := (hν _).1.1 hi
  have e1 : ∫ x, (β x : ℂ) ∂ν = 1 := by rw [← (hν _).2]; exact h1
  have iβr : Integrable β ν := by
    have := iβ.re
    simpa using this
  have e1r : ∫ x, β x ∂ν = 1 := by
    have : ((∫ x, β x ∂ν : ℝ) : ℂ) = 1 := by rw [← e1]; exact integral_ofReal.symm
    exact_mod_cast this
  have bd : ∀ x, ‖(V x - V 1) * (β x : ℂ)‖ ≤ ‖V 1‖ / 2 * β x := by
    intro x
    by_cases hx : β x = 0
    · rw [hx]; simp
    · have h2 : V x ∈ ball (V 1) (‖V 1‖ / 2) := hn x (hsup x hx)
      rw [mem_ball, dist_eq_norm] at h2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ0 x)]
      exact mul_le_mul_of_nonneg_right h2.le (hβ0 x)
  have mV : AEStronglyMeasurable (fun x => (V x - V 1) * (β x : ℂ)) ν :=
    ((hV.sub continuous_const).aestronglyMeasurable).mul iβ.aestronglyMeasurable
  have i2 : Integrable (fun x => (V x - V 1) * (β x : ℂ)) ν := (iβr.const_mul (‖V 1‖ / 2)).mono' mV (Eventually.of_forall bd)
  have i3 : Integrable (fun x => V 1 * (β x : ℂ)) ν := iβ.const_mul _
  rw [(hν _).2]
  intro hz
  have e2 : (fun x => V x * (β x : ℂ)) = fun x => (V x - V 1) * (β x : ℂ) + V 1 * (β x : ℂ) := funext fun x => by ring
  rw [e2, integral_add i2 i3, integral_const_mul, e1, mul_one] at hz
  have n1 := norm_integral_le_of_norm_le (iβr.const_mul (‖V 1‖ / 2)) (Eventually.of_forall bd)
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg, integral_const_mul, e1r, mul_one] at n1
  have := norm_pos_iff.2 hV1
  linarith

end GeneralLinearForms.Proofs₂.RankinSelbergNeighbourhood
