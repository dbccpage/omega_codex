import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Continuity
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Coefficients
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Vanishing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Half Set Siegel Submodule Transfer
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F)

namespace Tower

theorem exists_generates (hD : A.Division) :
    ∃ (l : ℕ) (I : Type) (_ : Fintype I) (f : I → F), Generates A (8 * l) f := by
  obtain ⟨l₀, h₀⟩ := eventually_atTop.1 (eventually_forms_add hD)
  obtain ⟨r, l, S, hl, hS, -, hmem, h⟩ := exists_sections_eq_mul_theta_pow A l₀
  refine ⟨l, _, (hS.mul (A.isLinearSystem.pow (7 * l)).finite).fintype, Subtype.val, ?_, ?_⟩
  · rintro ⟨_, f, hf, g, hg, rfl⟩
    exact ((congrArg (forms A) (by omega)).trans (h₀ l hl (7 * l))).ge
      (mul_mem_mul (hmem hf) ((span_pow _ _).ge (subset_span hg)))
  · filter_upwards [eventually_ge_atTop r] with j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 8 * l + (r + j) = l + r + (7 * l + j) by omega, h₀ _ (by omega), forms, h, Subtype.range_coe,
      ← span_mul_span, ← span_pow, pow_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' (span_mono A.subset_range) j))

theorem evaluationsSpan_of_isEmpty [IsEmpty (Fin A.genus)] : A.EvaluationsSpan := by
  have ht : A.t = 1 := ((subsingleton_range A.θ).anti A.subset_range).eq_singleton_of_mem A.one_mem
  obtain ⟨z⟩ : Nonempty (Point F) := inferInstance
  refine ⟨1, one_pos, .of_forall fun j Λ _ => ?_⟩
  have h1 : 1 ∈ forms A (1 * j) := mem_sections_of_mem (by simp [ht]) (one_mem _)
  refine ⟨1, fun _ => z, 1, fun _ => Λ ⟨1, h1⟩, by simp [Point.InChart, ht], fun f => ?_⟩
  have : IsIntegral (Algebra.adjoin Qbar (∅ : Set F)) f.1 := (Point.isIntegral_iff finite_empty).2 fun z _ => by
    simpa using Point.InChart.div_mem (z := z) (s := 1) (by simp [Point.InChart, ht]) f.2
  have _ := Algebra.IsIntegral.adjoin (R := Qbar) (S := (∅ : Set F)) (by simp)
  have hf := isIntegral_trans (R := Qbar) _ this
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hf))
  rw [show f = c • ⟨1, h1⟩ from Subtype.ext (hc.symm.trans (Algebra.algebraMap_eq_smul_one c)), map_smul]
  simp [mul_comm c]

theorem eventually_exists_eqOn [Nonempty (Fin A.genus)] (hC : Continuity p (Fin A.genus)) (hD : A.Division)
    (hF : A.FibreDivision) : ∀ᶠ j in atTop, ∀ L ∈ finiteHeight A (8 * j),
      ∃ E ∈ evaluations A (8 * j), forms A (8 * j) ≤ (L - E).ker := by
  obtain ⟨l, I, _, f, hf⟩ := exists_generates A hD
  obtain ⟨n, hI, hn⟩ :=
    ((eventually_independentPowers (Index (Fin A.genus)) (weilUnit p)).and (eventually_gt_atTop 0)).exists
  rw [← map_add_atTop_eq_nat (n + l), eventually_map]
  filter_upwards [hf.eventually_exists_evaluations hD hF, (tendsto_add_atTop_nat n).eventually
    ((hf.eventually_eq_zero hC hD).and
      (eventually_finiteLeaves (Index (Fin A.genus)) (isWeilUnit_weilUnit p) (factor p (Fin A.genus))))]
    with m hE ⟨h0, leaves⟩
  rw [show 8 * (m + (n + l)) = 8 * l + 8 * (m + n) by omega]
  intro L hL
  choose G hG hσ using fun i =>
    leaves _ (isMoment_thetaMoment hC hL (hf.mem i)) (ae_isThetaIntegral hC hL (hf.mem i) (by omega))
  obtain ⟨σ, h1, h2⟩ :=
    ((eventually_all.2 fun i => ae_mem_powerMixtures hC hL (hf.mem i)).and (eventually_all.2 hσ)).exists
  obtain ⟨J, _, ϑ, c, e, hc⟩ := exists_coefficients hn hI σ.hom L f (half A.θ) hG h1 h2
  choose E hE e' using fun j => hE _ (c j) (ϑ j) (hc j).choose_spec (m + n) (by omega)
  have hsum := sum_mem fun j (_ : j ∈ Finset.univ) => hE j
  refine ⟨_, hsum, h0 _ (sub_mem hL (evaluations_le_finiteHeight A _ hsum)) fun i => (hG i).mono fun y hy => ?_⟩
  simpa [e, ← e', thetaMoment, sub_eq_zero] using hy

end Tower

open Tower in
theorem evaluationsSpan (hD : A.Division) (hF : A.FibreDivision) : A.EvaluationsSpan := by
  cases isEmpty_or_nonempty (Fin A.genus)
  · exact evaluationsSpan_of_isEmpty A
  refine ⟨8, by norm_num, (eventually_exists_eqOn A (Siegel.continuity _ _) hD hF).mono fun j hj Λ ⟨h, hi, H⟩ => ?_⟩
  obtain ⟨L, rfl⟩ := Λ.exists_extend
  obtain ⟨E, hE, e⟩ := hj L ⟨h, hi, H.mono fun w H f hf c hc => H ⟨f, hc.mem_sections hf⟩ c hc⟩
  obtain ⟨n, c, E, rfl⟩ := mem_span_set'.1 hE
  choose z s hz hE using fun i => (E i).2
  exact ⟨n, z, s, c, hz, fun f => by
    simpa [sub_eq_zero, hE, fun i => (hasValue_of_mem (hz i) f.2).evaluation_eq] using e f.2⟩

end MainClauses.AnabelianReciprocity.Forms.Theta
