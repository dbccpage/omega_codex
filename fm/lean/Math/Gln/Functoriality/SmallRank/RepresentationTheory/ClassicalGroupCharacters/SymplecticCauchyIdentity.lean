import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.CharacterStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.SymplecticWeylFormula
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.UnipotentDecomposition
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.KoikeCauchyDeterminant
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SymplecticWeylCharacter
open SymplecticTransfer WhittakerFunctionals
open Polynomial in
def WW : ℕ → ℂ[X]
  | 0 => 2
  | 1 => X
  | j + 2 => X * WW (j + 1) - WW j
theorem WW_eval_add_inv {y : ℂ} (h : y ≠ 0) (j : ℕ) : (WW j).eval (y + y⁻¹) = y ^ j + y⁻¹ ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [WW]; norm_num
  | one => simp [WW]
  | more j a b =>
    have := mul_inv_cancel₀ h
    simp only [WW, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, pow_succ] at *
    linear_combination (y + y⁻¹) * b - a + (y ^ j + y⁻¹ ^ j) * this
open Polynomial in
theorem WW_monic_and_natDegree (j : ℕ) : (WW (j + 1)).Monic ∧ (WW (j + 1)).natDegree = j + 1 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [WW]
  | one =>
    have m := monic_X.mul (monic_X (R := ℂ))
    have d : ((X : ℂ[X]) * X).natDegree = 2 := by rw [natDegree_X_mul X_ne_zero, natDegree_X]
    have l : (WW 0).natDegree < ((X : ℂ[X]) * X).natDegree := by rw [d]; simp [WW]
    exact ⟨m.sub_of_left (degree_lt_degree l), (natDegree_sub_eq_left_of_natDegree_lt l).trans d⟩
  | more j a b =>
    have m := monic_X.mul b.1
    have d : (X * WW (j + 2)).natDegree = j + 3 := by rw [natDegree_X_mul b.1.ne_zero, b.2]
    have l : (WW (j + 1)).natDegree < (X * WW (j + 2)).natDegree := by omega
    exact ⟨m.sub_of_left (degree_lt_degree l), (natDegree_sub_eq_left_of_natDegree_lt l).trans d⟩
def MonicChebyshevPoly (j : ℕ) : Polynomial ℂ := if j = 0 then 1 else WW j
theorem VV_monic_and_natDegree (j : ℕ) : (MonicChebyshevPoly j).Monic ∧ (MonicChebyshevPoly j).natDegree = j := by
  rcases j with _ | j
  · simp [MonicChebyshevPoly]
  · simpa [MonicChebyshevPoly] using WW_monic_and_natDegree j
theorem denomS {n : ℕ} {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) :
    (Matrix.of fun k j : Fin n => if (j : ℕ) = 0 then y k ^ (n - 1) else y k ^ (n - 1 - j) + y k ^ (n - 1 + j)).det =
      alt (fun i => (n : ℤ) - 1 - i) y * ∏ i, ∏ j ∈ Ioi i, (1 - y i * y j) := by
  have e1 : (Matrix.of fun k j : Fin n => if (j : ℕ) = 0 then y k ^ (n - 1) else y k ^ (n - 1 - j) + y k ^ (n - 1 + j)) =
      Matrix.of fun k j => y k ^ (n - 1) * (Matrix.of fun k j : Fin n => (MonicChebyshevPoly j).eval (y k + (y k)⁻¹)) k j := by
    ext k j
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + j := ⟨n - 1 - j, by have := j.2; omega⟩
    simp only [of_apply, MonicChebyshevPoly]
    split_ifs with hj
    · simp
    · have i2 : y k ^ (j : ℕ) * (y k)⁻¹ ^ (j : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ (h0 k), one_pow]
      rw [WW_eval_add_inv (h0 k), hm, Nat.add_sub_cancel, pow_add, pow_add]
      linear_combination (-(y k ^ m)) * i2
  have e2 : alt (fun i => (n : ℤ) - 1 - i) y = ∏ i, ∏ j ∈ Ioi i, (y i - y j) := by
    have := det_projVandermonde (fun _ => 1) y
    simp only [one_mul] at this
    rw [← this, alt, ← det_transpose]
    congr 1; ext i j
    have := j.2
    rw [projVandermonde_apply, one_pow, one_mul, transpose_apply, of_apply, ← zpow_natCast, Fin.val_rev]
    congr 1; omega
  have e3 : ∏ i, ∏ j ∈ Ioi i, (y i * y j) = ∏ i, y i ^ (n - 1) := by
    simp only [prod_mul_distrib]
    rw [prod_comm' (s := univ) (t := fun i => Ioi i) (t' := univ) (s' := fun j => Iio j) (f := fun _ j => y j)
      (by simp), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := i.2
    rw [prod_const, prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]; congr 1; omega
  rw [e1, det_mul_column, ← det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin n => MonicChebyshevPoly j)
    (fun j => (VV_monic_and_natDegree j).2) fun j => (VV_monic_and_natDegree j).1, det_vandermonde, e2, ← e3]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have := h0 i; have := h0 j
  field_simp; ring
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def cs (n : ℕ) (t : ι → ℂ) (l : ℕ) (j : Fin n) : ℂ :=
  if (j : ℕ) = 0 then hc t (l - (n - 1 : ℕ)) else hc t (l - (n - 1 - j : ℕ)) + hc t (l - (n - 1 + j : ℕ))
theorem hasSum_symplecticCharacter_mul_schur_via_howe (t : ι → ℂ) {y : Fin n → ℂ} (h : ∀ a i, ‖t a * y i‖ < 1) (hi : Function.Injective y)
    (h0 : ∀ i, y i ≠ 0) : HasSum (fun μ : WhittakerFunctionals.Dom n => symplecticCharacter μ.1 t * schur μ.1 y)
      ((∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)) / ∏ a, ∏ i, (1 - t a * y i)) := by
  have s1 : ∀ k j, Summable fun l : ℕ => ‖y k ^ l * cs n t l j‖ := fun k j => by
    unfold cs; split_ifs
    · exact (hc_sum (h · k) _).1
    · exact ((hc_sum (h · k) _).1.add (hc_sum (h · k) _).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
        rw [mul_add]; exact norm_add_le _ _
  have nz : ∀ k, ∏ a, (1 - t a * y k) ≠ 0 := fun k => prod_ne_zero_iff.2 fun a _ e => by
    have := h a k
    rw [← sub_eq_zero.1 e] at this; simp at this
  have s2 : ∀ k j, ∑' l : ℕ, y k ^ l * cs n t l j = (∏ a, (1 - t a * y k))⁻¹ *
      (if (j : ℕ) = 0 then y k ^ (n - 1) else y k ^ (n - 1 - j) + y k ^ (n - 1 + j)) := fun k j => by
    unfold cs; split_ifs
    · rw [← (hc_sum (h · k) (n - 1)).2, mul_comm _ (∏ a, _), inv_mul_cancel_left₀ (nz k)]
    · simp only [mul_add]
      rw [(hc_sum (h · k) _).1.of_norm.tsum_add (hc_sum (h · k) _).1.of_norm, ← (hc_sum (h · k) (n - 1 - j)).2,
        ← (hc_sum (h · k) (n - 1 + j)).2]
      simp only [mul_comm _ (∏ a, (1 - t a * y k)), inv_mul_cancel_left₀ (nz k)]
  let G : (Fin n → ℕ) → ℂ := fun l => (∏ k, y k ^ l k) * (Matrix.of fun k j => cs n t (l k) j).det
  have s3 : HasSum G ((Matrix.of fun k j : Fin n => ∑' l : ℕ, y k ^ l * cs n t l j).det) := by
    rw [← det_transpose, det_apply']
    have := hasSum_sum (s := univ) fun (σ : Equiv.Perm (Fin n)) _ =>
      ((sum_pi n (fun k l => y k ^ l * cs n t l (σ k)) fun k => s1 k _).1.of_norm.hasSum.mul_left
        ((Equiv.Perm.sign σ : ℤ) : ℂ))
    refine hs_congr this (fun l => ?_) ?_
    · simp only [G]
      rw [← det_transpose, det_apply', mul_sum]
      exact sum_congr rfl fun σ _ => by simp only [prod_mul_distrib, transpose_apply, of_apply]; ring
    · exact sum_congr rfl fun σ _ => by
        rw [(sum_pi n (fun k l => y k ^ l * cs n t l (σ k)) fun k => s1 k _).2]; rfl
  have s4 := (eD_injective.hasSum_iff fun l hl => by
    obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 (mt mem_range_eD_of_injective hl)
    exact mul_eq_zero_of_right _ (det_zero_of_row_eq ab (by funext j; simp [e]))).2 s3
  have s5 := s4.prod_fiberwise (g := fun μ => alt (fun i => μ.1 i + (n - 1 - i)) y * symplecticCharacter μ.1 t) fun μ => by
    refine hs_congr (hasSum_fintype _) (fun _ => rfl) ?_
    have e : symplecticCharacter μ.1 t = (Matrix.of fun i j => cs n t (lamN μ i) j).det := by
      rw [symplecticCharacter]; congr 1; ext i j
      have := j.2; have := i.2
      simp only [of_apply, cs, shiftedWeight_cast]
      split_ifs
      · congr 1; omega
      · congr 1 <;> congr 1 <;> omega
    rw [alt, det_apply', sum_mul, e]
    refine sum_congr rfl fun σ _ => ?_
    have := det_permute σ (Matrix.of fun i j => cs n t (lamN μ i) j)
    simp only [Function.comp, G, eD, of_apply, ← shiftedWeight_cast, zpow_natCast]
    rw [mul_right_comm, ← this, mul_comm]; rfl
  obtain ⟨a, b⟩ := schur_alt hi h0
  refine hs_congr (s5.mul_right (alt (fun i => (n : ℤ) - 1 - i) y)⁻¹) (fun μ => ?_) ?_
  · rw [← b _ μ.2.1]; field_simp
  · simp only [s2]
    rw [show (Matrix.of fun k j : Fin n => (∏ a, (1 - t a * y k))⁻¹ *
        (if (j : ℕ) = 0 then y k ^ (n - 1) else y k ^ (n - 1 - j) + y k ^ (n - 1 + j))) =
      Matrix.of fun k j => (∏ a, (1 - t a * y k))⁻¹ * (Matrix.of fun k j : Fin n =>
        if (j : ℕ) = 0 then y k ^ (n - 1) else y k ^ (n - 1 - j) + y k ^ (n - 1 + j)) k j from rfl,
      det_mul_column, denomS h0, Finset.prod_comm (f := fun a i => 1 - t a * y i), prod_inv_distrib]
    field_simp
end UnitaryLift.SymplecticWeylCharacter
end
end
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SymplecticWeylCharacter
open SymplecticTransfer WhittakerFunctionals
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem norm_symplecticCharacter_mul_schur_le (t : ι → ℂ) {ρ r r' : ℝ} (h1 : ‖t‖ < ρ) (hρ : 1 ≤ ρ) (r0 : 0 ≤ r) (h2 : r < r') (h3 : r' ≤ 1) :
    ∃ C : ℝ, ∀ (μ : WhittakerFunctionals.Dom n) (y : Fin n → ℂ), ‖y‖ ≤ r →
      ‖symplecticCharacter μ.1 t * schur μ.1 y‖ ≤ C * ∏ i, (ρ * r') ^ (μ.1 i).toNat := by
  obtain ⟨C, C0, hC⟩ := hc_geo (Fintype.card ι) (norm_nonneg t) h1
  obtain ⟨D, D0, hD⟩ := hc_geo n r0 h2
  have p : 0 < r' := r0.trans_lt h2
  have pρ : 0 < ρ := one_pos.trans_le hρ
  refine ⟨n.factorial * (2 * C * ρ ^ (n : ℤ)) ^ n * (n.factorial * (D * r' ^ (-n : ℤ)) ^ n), fun μ y hy => ?_⟩
  have a : ‖symplecticCharacter μ.1 t‖ ≤ n.factorial * ∏ i, (2 * C * ρ ^ (n : ℤ) * ρ ^ μ.1 i) := det_rows fun i j => by
    have k : ∀ e : ℤ, e ≤ n + μ.1 i → ‖hc t e‖ ≤ C * (ρ ^ (n : ℤ) * ρ ^ μ.1 i) := fun e he =>
      (hC t rfl (norm_le_pi_norm t) e).trans (mul_le_mul_of_nonneg_left
        (by rw [← zpow_add₀ pρ.ne']; exact zpow_le_zpow_right₀ hρ he) C0)
    have := j.2
    have hX : 0 ≤ ρ ^ (n : ℤ) * ρ ^ μ.1 i := by positivity
    simp only [of_apply]
    split_ifs
    · exact (k _ (by omega)).trans (by nlinarith)
    · exact (norm_add_le _ _).trans ((add_le_add (k _ (by omega)) (k _ (by omega))).trans (le_of_eq (by ring)))
  have yb : ∀ i, ‖y i‖ ≤ r := fun i => (norm_le_pi_norm y i).trans hy
  have b : ‖(Matrix.of fun i j : Fin n => hc y (μ.1 i - lastZ μ.1 - i + j)).det‖ ≤
      n.factorial * ∏ i, (D * r' ^ (-n : ℤ) * r' ^ (μ.1 i - lastZ μ.1)) := det_rows fun i j => by
    have := i.2
    refine (hD y (by simp) yb _).trans ?_
    rw [mul_assoc, ← zpow_add₀ p.ne']
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ p h3 (by omega)) D0
  have c : ‖(∏ i, y i) ^ lastZ μ.1‖ ≤ ∏ _i : Fin n, r' ^ lastZ μ.1 := by
    rw [norm_zpow, norm_prod, prod_zpow]
    exact zpow_le_zpow_left₀ μ.2.2 (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (yb i).trans h2.le)
  rw [norm_mul, schur, norm_mul]
  refine (mul_le_mul a (mul_le_mul c b (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans
    (le_of_eq ?_)
  have e : ∏ i, (ρ * r') ^ (μ.1 i).toNat = (∏ i, ρ ^ μ.1 i) * ((∏ _i : Fin n, r' ^ lastZ μ.1) *
      ∏ i, r' ^ (μ.1 i - lastZ μ.1)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (μ.nonneg i), ← zpow_add₀ p.ne', mul_zpow]; simp
  rw [e, prod_mul_distrib, prod_mul_distrib (f := fun _ => D * r' ^ (-n : ℤ))]
  simp only [prod_const, card_univ, Fintype.card_fin]; ring
theorem symplecticCauchyIdentity_aux : SymplecticCauchyIdentity := by
  intro n z y h
  set s := symplecticEigenvalues z
  set S := max ‖s‖ 1
  have S1 : 1 ≤ S := le_max_right _ _
  have Sp : 0 < S := one_pos.trans_le S1
  have sS : ‖s‖ ≤ S := le_max_left _ _
  have h1 : ‖y‖ < S⁻¹ := (pi_norm_lt_iff (inv_pos.2 Sp)).2 fun i => by
    have s1 : 1 ≤ ‖s‖ := by
      by_cases hz : 1 ≤ ‖(z i : ℂ)‖
      · exact hz.trans (norm_le_pi_norm s (.inl i))
      · refine le_trans ?_ (norm_le_pi_norm s (.inr i))
        simp only [s, symplecticEigenvalues, Sum.elim_inr, Units.val_inv_eq_inv_val, norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.2 (z i).ne_zero)).2 (not_le.1 hz).le
    have sp : 0 < ‖s‖ := one_pos.trans_le s1
    rw [show S = ‖s‖ from max_eq_left s1]
    have := (pi_norm_lt_iff one_pos).2 (show ∀ a, ‖(y i • s) a‖ < 1 from fun a => by simpa [mul_comm] using h a i)
    rwa [norm_smul, ← lt_div_iff₀ sp, one_div] at this
  obtain ⟨r, a1, a2⟩ := exists_between h1
  obtain ⟨r', a3, a4⟩ := exists_between a2
  have r0 : 0 ≤ r := (norm_nonneg y).trans a1.le
  have p : 0 < r' := r0.trans_lt a3
  obtain ⟨ρ, b1, b2⟩ := exists_between (show S < r'⁻¹ from (lt_inv_comm₀ Sp p).2 a4)
  have q : ρ * r' < 1 := by rwa [← lt_div_iff₀ p, one_div]
  have q0 : 0 ≤ ρ * r' := mul_nonneg (Sp.le.trans b1.le) p.le
  obtain ⟨C, hC⟩ := norm_symplecticCharacter_mul_schur_le (n := n) s (sS.trans_lt b1) (S1.trans b1.le) r0 a3
    (a4.le.trans (inv_le_one_of_one_le₀ S1))
  have su : Summable fun μ : WhittakerFunctionals.Dom n => C * ∏ i, (ρ * r') ^ (μ.1 i).toNat := by
    have := (sum_pi n (fun _ l => ((ρ * r' : ℝ) : ℂ) ^ l) fun _ => by
      simpa [abs_of_nonneg q0, -Complex.ofReal_mul] using summable_geometric_of_lt_one q0 q).1.comp_injective
      (i := fun (μ : WhittakerFunctionals.Dom n) i => (μ.1 i).toNat) fun μ ν e => Subtype.ext (funext fun i => by
        have := congrFun e i; have := μ.nonneg i; have := ν.nonneg i; simp only at *; omega)
    refine (this.congr fun μ => ?_).mul_left C
    simp only [Function.comp, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0]
  have ct : ∀ μ : WhittakerFunctionals.Dom n, Continuous fun y => symplecticCharacter μ.1 s * schur μ.1 y := fun μ => by
    refine continuous_const.mul (Continuous.mul (Continuous.zpow₀ (by fun_prop) _ fun _ => Or.inr μ.2.2)
      (Continuous.matrix_det (continuous_matrix fun i j => ?_)))
    simp only [of_apply, hc]
    split_ifs
    · exact MvPolynomial.continuous_eval _
    · exact continuous_const
  have nb : {z : Fin n → ℂ | ‖z‖ ≤ r} ∈ 𝓝 y := continuous_norm.continuousAt.eventually (ge_mem_nhds a1)
  have c1 := (continuousOn_tsum (s := {z | ‖z‖ ≤ r}) (fun μ => (ct μ).continuousOn) su hC).continuousAt nb
  have sm : Summable fun μ : WhittakerFunctionals.Dom n => symplecticCharacter μ.1 s * schur μ.1 y := .of_norm_bounded su (hC · y a1.le)
  have nz : ∏ a, ∏ i, (1 - s a * y i) ≠ 0 := prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ e => by
    have := h a i
    rw [← sub_eq_zero.1 e] at this; simp at this
  have c2 : ContinuousAt (fun y : Fin n → ℂ => (∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)) / ∏ a, ∏ i, (1 - s a * y i)) y :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) nz
  have tt : Tendsto (fun (u : ℂ) (i : Fin n) => y i + u * (i + 1)) (𝓝[≠] 0) (𝓝 y) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have ne : ∀ a b : ℂ, b ≠ 0 → ∀ᶠ u in 𝓝[≠] (0 : ℂ), a + u * b ≠ 0 := fun a b hb => by
    by_cases e : a = 0
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa [e, hb] using hu
    · exact ((Continuous.tendsto' (f := fun u : ℂ => a + u * b) (by fun_prop) 0 a (by simp)).eventually_ne e).filter_mono
        nhdsWithin_le_nhds
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) (c2.tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, eventually_all.2 fun i : Fin n => ne (y i) (i + 1) (Nat.cast_add_one_ne_zero _),
    eventually_all.2 fun i : Fin n => eventually_all.2 fun j : Fin n => eventually_all.2 fun e : i ≠ j =>
      ne (y i - y j) (i - j) (sub_ne_zero.2 fun z => e (Fin.ext (by exact_mod_cast z)))] with u u1 u2 u3
  refine (hasSum_symplecticCharacter_mul_schur_via_howe s (fun a i => ?_) (fun i j z => ?_) u2).tsum_eq
  · rw [norm_mul]
    calc _ ≤ ‖s‖ * r := mul_le_mul (norm_le_pi_norm s a) ((norm_le_pi_norm _ i).trans u1) (norm_nonneg _)
          (norm_nonneg _)
      _ ≤ S * r := mul_le_mul_of_nonneg_right sS r0
      _ < 1 := by rwa [mul_comm, ← lt_div_iff₀ Sp, one_div]
  · by_contra e
    exact u3 i j e (by linear_combination z)
end UnitaryLift.SymplecticWeylCharacter
end
end
section
noncomputable section
namespace UnitaryLift
theorem symplecticWeylCharacterFormula_holds₂ : SymplecticWeylCharacterFormula := SymplecticWeylCharacter.symplecticWeylCharacterFormula_holds
theorem symplecticCauchyIdentity_holds : SymplecticCauchyIdentity := SymplecticWeylCharacter.symplecticCauchyIdentity_aux
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem norm_invSqrtResidueCard : ‖cE v‖ = residueCardAbove v ^ (-1 / 2 : ℝ) := by
  rw [cE, Complex.norm_cpow_eq_rpow_re_of_pos (residueCardAbove_pos₂ v)]; norm_num
theorem norm_invSqrtResidueCard_mul_lt_one {x : ℂ} (h : ‖x‖ < residueCardAbove v ^ (1 / 2 : ℝ)) : ‖cE v * x‖ < 1 := by
  rw [norm_mul, norm_invSqrtResidueCard]
  have Q := residueCardAbove_pos₂ v
  calc _ < residueCardAbove v ^ (-1 / 2 : ℝ) * residueCardAbove v ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos Q _)
    _ = 1 := by rw [← Real.rpow_add Q]; norm_num
theorem cE_mul_self : cE v * cE v = (residueCardAbove v : ℂ)⁻¹ := by
  rw [cE, ← Complex.cpow_add _ _ (by exact_mod_cast (residueCardAbove_pos₂ v).ne')]
  norm_num
  exact Complex.cpow_neg_one _
theorem one_sub_ne' {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h; simp at h
def gN (q : Dom n) : LocalCocharacter n v := fun _ => q.1
open Classical in
def gS (p : Ov v) (q : Dom n × Dom n) : LocalCocharacter n v := fun w => if w = p then q.1.1 else q.2.1
theorem gS_apply_self (p : Ov v) (q : Dom n × Dom n) : gS p q p = q.1.1 := if_pos rfl
theorem gS_apply_cO {p : Ov v} (h : cO p ≠ p) (q : Dom n × Dom n) : gS p q (cO p) = q.2.1 := if_neg h
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem inert (hI : IwasawaProperties n v) (h : ¬ Split v) {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) (hWh : IsUnitaryWhittakerFunction ψ W)
    {t : Ov v → Fin (2 * n + 1) → ℂ} {y : Ov v → Fin n → ℂ} {W' : FnL n v} {f : LocalEvenUnitary n v → FnL n v}
    (hCS : UnitaryCasselmanShalikaFormula t W) (hy : IsTensorCasselmanShalika ψ y W') (hf : IsSph W' f)
    (hb : ∀ w a i, ‖t w a * y w i‖ < qv w.1 ^ (1 / 2 : ℝ)) : zetaIntegrandNorm W f < ⊤ ∧
    EvenUnitaryZetaIntegral W f * ∏ w, ∏ a, ∏ i, (1 - t w a * y w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)) = invAsaiLValueAtOne y := by
  rw [UnitaryCasselmanShalikaFormula, if_neg h] at hCS
  obtain ⟨z, ht, hX⟩ := hCS
  obtain ⟨eZ, eN⟩ := evenUnitaryZetaIntegral_eq_tsum hI hW hWh hy hf
  set p := chosenPlaceAbove₂ v with hp
  set Y : Fin n → ℂ := fun i => cE v * y p i with hY
  have hT := zetaSummand_eq_mul_prod_schur hy (W := W) (fun μ => symplecticCharacter (μ p) (symplecticEigenvalues z)) hX
  have hsp : ∀ a i, ‖symplecticEigenvalues z a * Y i‖ < 1 := fun a i => by
    have := hb p (ixE n (.inl a)) i
    rw [ht, qv_placeOver_eq_qE] at this
    simp only [uEig, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl] at this
    rw [hY, mul_left_comm]; exact norm_invSqrtResidueCard_mul_lt_one this
  have S := symplecticCauchyIdentity_holds n z Y hsp
  have gi : Function.Injective (gN (v := v) (n := n)) := fun q q' e => Subtype.ext (congrFun e p)
  have gs : ∀ μ ∉ Set.range (gN (v := v) (n := n)), Tm W W' μ = 0 := fun μ hμ => by
    rw [hT]
    split_ifs with hd
    · exact absurd ⟨⟨μ p, hd p⟩, funext fun w => by rw [placeOver_eq_of_not_split h p w]; rfl⟩ hμ
    · rfl
  have e : (Tm W W' ∘ gN) = fun μ : Dom n => symplecticCharacter μ.1 (symplecticEigenvalues z) * schur μ.1 Y := by
    funext q
    simp only [Function.comp, hT]
    rw [if_pos (show IsDominantCocharacter (gN q) from fun w => q.2), prod_placesOver_of_not_split h p]
    rfl
  rw [← e, gi.hasSum_iff gs] at S
  have S' := S
  refine ⟨eN ▸ tsum_enorm_lt S'.summable, ?_⟩
  rw [eZ, S'.tsum_eq, prod_placesOver_of_not_split h p, ht, invAsaiLValueAtOne, if_neg h, qv_placeOver_eq_qE]
  have hU : ∏ a, ∏ i, (1 - uEig z a * y p i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) =
      (∏ a, ∏ i, (1 - symplecticEigenvalues z a * y p i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ))) * ∏ i, (1 - y p i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) := by
    rw [Fintype.prod_equiv (ixE n).symm (fun a => ∏ i, (1 - uEig z a * y p i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)))
      (fun b => ∏ i, (1 - Sum.elim (symplecticEigenvalues z) (fun _ => 1) b * y p i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ))) (fun a => rfl),
      Fintype.prod_sum_type]
    simp
  rw [hU, ← hp]
  rw [show ((residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) = cE v from rfl]
  have hD : ∏ a, ∏ i, (1 - symplecticEigenvalues z a * y p i * cE v) = ∏ a, ∏ i, (1 - symplecticEigenvalues z a * Y i) :=
    Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [hY]; ring
  have hN : ∏ i, ∏ j ∈ Finset.Ioi i, (1 - Y i * Y j) = ∏ i, ∏ j ∈ Finset.Ioi i, (1 - y p i * y p j / residueCardAbove v) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      rw [hY, div_eq_mul_inv, ← cE_mul_self]; ring
  have D0 : ∏ a, ∏ i, (1 - symplecticEigenvalues z a * Y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne' (hsp a i)
  rw [hD, hN]
  generalize ∏ a, ∏ i, (1 - symplecticEigenvalues z a * Y i) = D at D0 ⊢
  generalize ∏ i, ∏ j ∈ Finset.Ioi i, (1 - y p i * y p j / (residueCardAbove v : ℂ)) = N
  generalize ∏ i, (1 - y p i * cE v) = M
  field_simp
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem split (hI : IwasawaProperties n v) (h : Split v) {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) (hWh : IsUnitaryWhittakerFunction ψ W)
    {t : Ov v → Fin (2 * n + 1) → ℂ} {y : Ov v → Fin n → ℂ} {W' : FnL n v} {f : LocalEvenUnitary n v → FnL n v}
    (hCS : UnitaryCasselmanShalikaFormula t W) (hy : IsTensorCasselmanShalika ψ y W') (hf : IsSph W' f)
    (hb : ∀ w a i, ‖t w a * y w i‖ < qv w.1 ^ (1 / 2 : ℝ)) : zetaIntegrandNorm W f < ⊤ ∧
    EvenUnitaryZetaIntegral W f * ∏ w, ∏ a, ∏ i, (1 - t w a * y w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)) = invAsaiLValueAtOne y := by
  rw [UnitaryCasselmanShalikaFormula, if_pos h] at hCS
  obtain ⟨ht, hX⟩ := hCS
  obtain ⟨eZ, eN⟩ := evenUnitaryZetaIntegral_eq_tsum hI hW hWh hy hf
  set p := chosenPlaceAbove₂ v with hp
  have pn : cO p ≠ p := (split_iff' p).1 h
  set Y : Fin n → ℂ := fun i => cE v * y p i with hY
  set Y' : Fin n → ℂ := fun i => cE v * y (cO p) i with hY'
  have hT := zetaSummand_eq_mul_prod_schur hy (W := W) (fun μ => schur (mix (μ p) (μ (cO p))) (t p)) hX
  have t0 : ∀ a, t p a ≠ 0 := fun a => (ht p a).1
  have tc : ∀ a, t (cO p) a = (t p a)⁻¹ := fun a => (ht p a).2
  have hk : ∀ a i, ‖t p a * Y i‖ < 1 ∧ ‖(t p a)⁻¹ * Y' i‖ < 1 := fun a i => by
    have h1 := hb p a i
    have h2 := hb (cO p) a i
    rw [qv_placeOver_eq_qE] at h1 h2
    rw [tc] at h2
    exact ⟨by rw [hY, mul_left_comm]; exact norm_invSqrtResidueCard_mul_lt_one h1, by rw [hY', mul_left_comm]; exact norm_invSqrtResidueCard_mul_lt_one h2⟩
  have S := stKoike n (t p) Y Y' t0 hk
  have gi : Function.Injective (gS (n := n) p) := fun q q' e => Prod.ext
    (Subtype.ext (by rw [← gS_apply_self p q, ← gS_apply_self p q', e])) (Subtype.ext (by rw [← gS_apply_cO pn q, ← gS_apply_cO pn q', e]))
  have gs : ∀ μ ∉ Set.range (gS (n := n) p), Tm W W' μ = 0 := fun μ hμ => by
    rw [hT]
    split_ifs with hd
    · refine absurd ⟨(⟨μ p, hd p⟩, ⟨μ (cO p), hd (cO p)⟩), funext fun w => ?_⟩ hμ
      rcases placeOver_eq_or_eq_conj p w with rfl | rfl
      · exact gS_apply_self _ _
      · exact gS_apply_cO pn _
    · rfl
  have e : (Tm W W' ∘ gS p) = fun q : Dom n × Dom n =>
      schur (mix q.1.1 q.2.1) (t p) * schur q.1.1 Y * schur q.2.1 Y' := by
    funext q
    have hd : IsDominantCocharacter (gS p q) := fun w => by
      rcases placeOver_eq_or_eq_conj p w with rfl | rfl
      · rw [gS_apply_self]; exact q.1.2
      · rw [gS_apply_cO pn]; exact q.2.2
    simp only [Function.comp, hT]
    rw [if_pos hd, prod_placesOver_of_split h p, gS_apply_self, gS_apply_cO pn, mul_assoc]
  rw [← e, gi.hasSum_iff gs] at S
  refine ⟨eN ▸ tsum_enorm_lt S.summable, ?_⟩
  rw [eZ, S.tsum_eq, prod_placesOver_of_split h p, invAsaiLValueAtOne, if_pos h, qv_placeOver_eq_qE, qv_placeOver_eq_qE, ← hp]
  simp only [tc]
  rw [show ((residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) = cE v from rfl]
  have hD1 : ∏ a, ∏ i, (1 - t p a * y p i * cE v) = ∏ a, ∏ i, (1 - t p a * Y i) :=
    Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [hY]; ring
  have hD2 : ∏ a, ∏ i, (1 - (t p a)⁻¹ * y (cO p) i * cE v) = ∏ a, ∏ i, (1 - (t p a)⁻¹ * Y' i) :=
    Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [hY']; ring
  have hN : ∏ i, ∏ j, (1 - Y i * Y' j) = ∏ i, ∏ j, (1 - y p i * y (cO p) j / residueCardAbove v) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      rw [hY, hY', div_eq_mul_inv, ← cE_mul_self]; ring
  have D1 : ∏ a, ∏ i, (1 - t p a * Y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne' (hk a i).1
  have D2 : ∏ a, ∏ i, (1 - (t p a)⁻¹ * Y' i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne' (hk a i).2
  rw [hD1, hD2, hN]
  generalize ∏ a, ∏ i, (1 - t p a * Y i) = A at D1 ⊢
  generalize ∏ a, ∏ i, (1 - (t p a)⁻¹ * Y' i) = B at D2 ⊢
  field_simp
end UnitaryLift.UnramifiedZetaComputation₂
namespace UnitaryLift
theorem unramifiedZetaIntegralAll_of_TIwa (hI : IwasawaPropertiesAll) : UnramifiedZetaIntegralAll := by
  intro E _ _ _ n v ψ hn hok ho W t y W' f hW hWh hCS hy y0 hf hb
  have hI' : IwasawaProperties n v := hI E n v ψ hn hok
  by_cases h : Split v
  · exact UnramifiedZetaComputation₂.split hI' h hW hWh hCS hy hf hb
  · exact UnramifiedZetaComputation₂.inert hI' h hW hWh hCS hy hf hb
end UnitaryLift
end
end
