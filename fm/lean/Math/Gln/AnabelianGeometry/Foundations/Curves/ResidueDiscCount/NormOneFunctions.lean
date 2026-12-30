import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.IntegralFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.WholeDisc
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem eval_integer_mem_subring_closure {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (u : F) (q : Polynomial b.O) :
    q.eval₂ (ArtinSchreierPicard.up b.O) u ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) := by
  induction q using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨a.1, a.2, rfl⟩)
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X]
    exact mul_mem h (Subring.subset_closure (Set.mem_insert _ _))

theorem eval_integer_mem_integralOverChart {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (u : F) (q : Polynomial b.O) : q.eval₂ (ArtinSchreierPicard.up b.O) u ∈ IntegralOverChart b u :=
  isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))))
    (x := ⟨_, eval_integer_mem_subring_closure u q⟩)

theorem exists_primitive_eq_C_mul {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (Y : Polynomial Ω)
    (hY : Y ≠ 0) : ∃ (γ : Ω) (q : Polynomial b.O), γ ≠ 0 ∧ q.map b.O.subtype = C γ * Y ∧ q.map b.r ≠ 0 := by
  set T : Finset Ω := Y.support.image Y.coeff with hT
  have hTne : T.Nonempty := ⟨Y.leadingCoeff, Finset.mem_image.2 ⟨Y.natDegree, natDegree_mem_support_of_nonzero hY, rfl⟩⟩
  obtain ⟨cs, hcsT, hmax⟩ := T.exists_max_image (fun c => ‖b.j c‖) hTne
  obtain ⟨k1, hk1s, hk1⟩ := Finset.mem_image.1 hcsT
  have hcs0 : cs ≠ 0 := by rw [← hk1]; exact mem_support_iff.1 hk1s
  have hnc : 0 < ‖b.j cs‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hcs0)
  have hcoef : ∀ k, cs⁻¹ * Y.coeff k ∈ b.O := by
    intro k
    by_cases h0 : Y.coeff k = 0
    · rw [h0, mul_zero]; exact b.O.zero_mem
    · apply (b.ok.2.2.1 _).2
      rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hnc, mul_one]
      exact hmax _ (Finset.mem_image.2 ⟨k, mem_support_iff.2 h0, rfl⟩)
  obtain ⟨q, hq0⟩ : C cs⁻¹ * Y ∈ lifts b.O.subtype :=
    (lifts_iff_coeff_lifts _).2 fun k => ⟨⟨cs⁻¹ * Y.coeff k, hcoef k⟩, by simp [coeff_C_mul]⟩
  have hq : q.map b.O.subtype = C cs⁻¹ * Y := hq0
  refine ⟨cs⁻¹, q, inv_ne_zero hcs0, hq, ?_⟩
  intro h0
  have hc1 : q.coeff k1 = 1 := by
    apply Subtype.ext
    have := congrArg (fun p => p.coeff k1) hq
    simp only [coeff_map, coeff_C_mul] at this
    rw [show (q.coeff k1 : Ω) = _ from this, hk1, inv_mul_cancel₀ hcs0]; rfl
  have := congrArg (fun p => p.coeff k1) h0
  simp only [coeff_map, hc1, map_one, coeff_zero] at this
  exact one_ne_zero this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem wholeDiscIdentityNormOne_of_noDefect (hND : NoDefect₂) (h1 : M1) : WholeDiscIdentityNormOne := by
  intro l _ Ω κ F _ _ _ _ b M hsep a E E' c hV hD hD'
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hIt := (h1 l Ω κ F b M M.t (Or.inl rfl)).1
  haveI : FiniteDimensional Ω⟮M.t⟯ F :=
    FunctionFieldTranscendence.fd M.ff.1.1 M.ff.1.2.1.choose_spec.1 M.ff.1.2.1.choose_spec.2 M.ff.2.1
  haveI : Algebra.IsAlgebraic (Algebra.adjoin Ω {M.t}) F :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin Ω {M.t}) Ω⟮M.t⟯ F
  obtain ⟨y, hy0, hyint⟩ := IsAlgebraic.exists_integral_multiple
    (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Ω {M.t}) a)
  obtain ⟨c0, hc0, hcIt⟩ := IntegralClosureFiniteness.scale h1 M (Or.inl rfl) hyint
  rw [Subalgebra.smul_def, smul_eq_mul] at hcIt
  obtain ⟨Y, hY⟩ : ∃ Y : Polynomial Ω, aeval M.t Y = (y : F) := by
    have h : (y : F) ∈ (Polynomial.aeval M.t : Polynomial Ω →ₐ[Ω] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
    obtain ⟨Y, hY⟩ := h
    exact ⟨Y, hY⟩
  have hyF : (y : F) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hY0 : C c0 * Y ≠ 0 := by
    refine mul_ne_zero (C_ne_zero.2 hc0) ?_
    rintro rfl; rw [map_zero] at hY; exact hyF hY.symm
  obtain ⟨γ, q, hγ, hq, hqr⟩ := exists_primitive_eq_C_mul b _ hY0
  have hqt : q.eval₂ (ArtinSchreierPicard.up b.O) M.t = algebraMap Ω F γ * (algebraMap Ω F c0 * y) := by
    rw [eval_integer_eq_aeval_map, hq, map_mul, map_mul, aeval_C, aeval_C, hY]
  have htV := fun i => (parameter_and_inv_mem_gaussValuation M i).1
  have haV : ∀ i, a ∈ M.V i := fun i => ((M.V i).valuation_le_one_iff _).1 (hV i).le
  have hqa : q.eval₂ (ArtinSchreierPicard.up b.O) M.t * a ∈ IntegralOverChart b M.t := by
    refine (hIt _).2 ⟨fun i => mul_mem (eval_mem_gaussValuation_and_red_eq_aeval M (htV i) q).1 (haV i), fun P hP => ?_⟩
    rw [hqt, mul_assoc, mul_assoc]
    exact mul_mem (P.2.1 γ) (((hIt _).1 hcIt).2 P hP)
  have hqIt : q.eval₂ (ArtinSchreierPicard.up b.O) M.t ∈ IntegralOverChart b M.t := eval_integer_mem_integralOverChart M.t q
  have hrq : ∀ i, M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) M.t) ≠ 0 := by
    intro i
    rw [(eval_mem_gaussValuation_and_red_eq_aeval M (htV i) q).2]
    intro h0; exact transcendental_red_parameter M i ⟨_, hqr, h0⟩
  have hq0 : q.eval₂ (ArtinSchreierPicard.up b.O) M.t ≠ 0 := by
    rw [hqt]
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hγ) (mul_ne_zero ((_root_.map_ne_zero _).2 hc0) hyF)
  obtain ⟨Eq, hEq⟩ := exists_isDivOf_of_ne_zero₂ M.ff.1 hq0
  have hEq1 : ∀ i, ∃ D : HDiv κ (M.Fb i), IsDivOf κ (M.Fb i) (M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) M.t)) D :=
    fun i => exists_isDivOf_of_ne_zero₂ (M.rd i).1 (hrq i)
  choose Eq' hEq' using hEq1
  have hredqa : ∀ i, M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) M.t * a) = M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) M.t) * M.red i a :=
    fun i => gaussModel_red_mul M i (eval_mem_gaussValuation_and_red_eq_aeval M (htV i) q).1 (haV i)
  have h_1 := divisor_sum_disc_eq_sum_reduced_divisors hND h1 b M hsep _ hqa (Eq + E) (fun i => Eq' i + E' i) c
    ⟨mul_ne_zero hq0 hD.1, isDivOf_mul_add₉ hEq hD.2⟩
    (fun i => ⟨by rw [hredqa]; exact mul_ne_zero (hrq i) (hD' i).1,
      by rw [hredqa]; exact isDivOf_mul_add₉ (hEq' i) (hD' i).2⟩)
  have h_2 := divisor_sum_disc_eq_sum_reduced_divisors hND h1 b M hsep _ hqIt Eq Eq' c ⟨hq0, hEq⟩ (fun i => ⟨hrq i, hEq' i⟩)
  rw [divisor_sum_ite_add] at h_1
  rw [Finset.sum_congr rfl (fun i _ => divisor_sum_ite_add _ (Eq' i) (E' i)), Finset.sum_add_distrib] at h_1
  linarith

end PadicSections.G.LocalCurveModels
