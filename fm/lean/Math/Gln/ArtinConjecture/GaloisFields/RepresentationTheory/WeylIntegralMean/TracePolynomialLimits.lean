import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.SymplecticTorusIntegral
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.LocalMean.Marginal
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AW

def Appr {n : ℕ} {sp : Prop} (F : grp n sp → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∀ g, ‖F g - P g‖ ≤ ε

def ContinuousBoundedSubalgebra (n : ℕ) (sp : Prop) : Subalgebra ℂ (grp n sp → ℂ) where
  carrier := {f | Continuous f ∧ ∃ C, ∀ g, ‖f g‖ ≤ C}
  mul_mem' := by
    rintro f h ⟨hf, C, hC⟩ ⟨hh, D, hD⟩
    refine ⟨hf.mul hh, C * D, fun g => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hC g) (hD g) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
  add_mem' := by
    rintro f h ⟨hf, C, hC⟩ ⟨hh, D, hD⟩
    exact ⟨hf.add hh, C + D, fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hD g))⟩
  algebraMap_mem' := by
    intro c
    exact ⟨continuous_const, ‖c‖, fun g => le_refl _⟩

theorem cont_val {n : ℕ} {sp : Prop} : Continuous fun g : grp n sp => g.val.val :=
  continuous_subtype_val.comp continuous_subtype_val

theorem continuous_bounded_of_mem_tracePolynomials {n : ℕ} {sp : Prop} : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, Continuous P ∧ ∃ C, ∀ g, ‖P g‖ ≤ C := by
  intro P hP
  have : ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp ≤ ContinuousBoundedSubalgebra n sp := by
    unfold ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials
    refine Algebra.adjoin_le ?_
    rintro f ⟨m, rfl | rfl⟩
    · exact ⟨(cont_val.pow m).matrix_trace, 2 * n + 1, fun g => ArtinGaloisProofs.LocalTraceVariables.trace_unit_le g m⟩
    · refine ⟨continuous_star.comp (cont_val.pow m).matrix_trace, 2 * n + 1, fun g => ?_⟩
      simp only [norm_star]
      exact ArtinGaloisProofs.LocalTraceVariables.trace_unit_le g m
  exact this hP

theorem appr_of_mem_tracePolynomials {n : ℕ} {sp : Prop} {P : grp n sp → ℂ} (hP : P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) : Appr P :=
  fun ε hε => ⟨P, hP, fun g => by simp [hε.le]⟩

theorem appr_sub_const {n : ℕ} {sp : Prop} {F : grp n sp → ℂ} (hF : Appr F) (c : ℂ) :
    Appr fun g => F g - c := by
  intro ε hε
  obtain ⟨P, hP, h⟩ := hF ε hε
  refine ⟨P - algebraMap ℂ _ c, Subalgebra.sub_mem _ hP (Subalgebra.algebraMap_mem _ c), fun g => ?_⟩
  have := h g
  simp only [Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rwa [sub_sub_sub_cancel_right]

theorem appr_tsum {n : ℕ} {sp : Prop} {ι : Type} [Countable ι] (u : ι → grp n sp → ℂ)
    (hu : ∀ i, u i ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) (b : ι → ℝ) (hb : Summable b) (hub : ∀ i g, ‖u i g‖ ≤ b i) :
    Appr fun g => ∑' i, u i g := by
  intro ε hε
  have ht := tendsto_tsum_compl_atTop_zero b
  obtain ⟨S, hS⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  refine ⟨∑ i ∈ S, u i, Subalgebra.sum_mem _ fun i _ => hu i, fun g => ?_⟩
  have hsg : Summable fun i => u i g := Summable.of_norm_bounded hb fun i => hub i g
  rw [Finset.sum_apply]
  beta_reduce
  rw [← hsg.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  calc ‖∑' i : {x // x ∉ S}, u i g‖ ≤ ∑' i : {x // x ∉ S}, b i :=
        tsum_of_norm_bounded (hb.subtype _).hasSum fun i => hub i g
    _ ≤ ε := hS

theorem appr_exp {n : ℕ} {sp : Prop} {F : grp n sp → ℂ} (hF : Appr F) (M : ℝ) (hM : ∀ g, ‖F g‖ ≤ M) :
    Appr fun g => exp (F g) := by
  intro ε hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  set M' := M + 1 with hM'
  have hM'0 : 0 < M' := by linarith
  have h1 := FloorSemiring.tendsto_pow_div_factorial_atTop M'
  have h2 := tendsto_const_div_atTop_nhds_zero_nat M'
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := ((h1.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).and
    ((h2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and (eventually_ge_atTop 1))).exists
  set δ := min 1 (ε / (4 * Real.exp M')) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨P, hP, hPF⟩ := hF δ hδ0
  refine ⟨∑ m ∈ Finset.range J, ((m.factorial : ℂ)⁻¹) • P ^ m,
    Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hP m) _, fun g => ?_⟩
  have hPg : ‖P g‖ ≤ M' := by
    have := hPF g
    have h3 : ‖P g‖ ≤ ‖F g‖ + ‖F g - P g‖ := by
      have := norm_sub_le (F g) (F g - P g); simp at this; linarith [norm_sub_rev (F g) (P g)]
    linarith [hM g, min_le_left 1 (ε / (4 * Real.exp M'))]
  have hT : (∑ m ∈ Finset.range J, ((m.factorial : ℂ)⁻¹) • P ^ m) g =
      ∑ m ∈ Finset.range J, P g ^ m / m.factorial := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [div_eq_inv_mul]
  rw [hT]
  have e1 : ‖exp (F g) - exp (P g)‖ ≤ ε / 2 := by
    have : exp (F g) - exp (P g) = exp (P g) * (exp (F g - P g) - 1) := by
      rw [mul_sub, ← exp_add, add_sub_cancel, mul_one]
    rw [this, norm_mul]
    have a1 : ‖exp (P g)‖ ≤ Real.exp M' := (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hPg)
    have a2 : ‖exp (F g - P g) - 1‖ ≤ 2 * δ :=
      (norm_exp_sub_one_le ((hPF g).trans (min_le_left _ _))).trans (by linarith [hPF g])
    have a3 : 2 * δ ≤ 2 * (ε / (4 * Real.exp M')) := by linarith [min_le_right 1 (ε / (4 * Real.exp M'))]
    calc _ ≤ Real.exp M' * (2 * (ε / (4 * Real.exp M'))) :=
          mul_le_mul a1 (a2.trans a3) (norm_nonneg _) (Real.exp_pos _).le
      _ = ε / 2 := by field_simp; ring
  have e2 : ‖exp (P g) - ∑ m ∈ Finset.range J, P g ^ m / m.factorial‖ ≤ ε / 2 := by
    have hx : ‖P g‖ / (J.succ : ℝ) ≤ 1 / 2 := by
      have hJ : (1 : ℝ) ≤ J := by exact_mod_cast hJ3
      calc ‖P g‖ / (J.succ : ℝ) ≤ M' / (J : ℝ) := by
            rw [Nat.cast_succ]
            exact div_le_div₀ hM'0.le hPg (by linarith) (by linarith)
        _ ≤ 1 / 2 := hJ2
    refine (exp_bound' hx).trans ?_
    have : ‖P g‖ ^ J / J.factorial ≤ M' ^ J / J.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hPg J) (by positivity)
    linarith
  calc _ = ‖(exp (F g) - exp (P g)) + (exp (P g) - ∑ m ∈ Finset.range J, P g ^ m / m.factorial)‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add e1 e2
    _ = ε := by ring

end ArtinGaloisProofs.MatchedMeanOne
