import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.HermitianPartForm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Matrix MeasureTheory ArtinSoluble.Z.K ArtinGalois.Z
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianCocycleRelation

def P {I : Type} [Fintype I] (t : I → ℝ) : ℝ := ∏ k, (1 + ‖t k‖) ^ (-(2 : ℝ))
def TwoSidedDecayWeight (M : ℕ) (r : ℝ) : ℝ := if r ≤ 1 then r ^ M else (r ^ M)⁻¹

theorem Bw_nonneg_of_pos (M : ℕ) {r : ℝ} (hr : 0 < r) : 0 ≤ TwoSidedDecayWeight M r := by
  unfold TwoSidedDecayWeight; split_ifs <;> positivity

theorem weight {I : Type} [Fintype I] [Nonempty I] (M : ℕ) (hM : 2 * Fintype.card I + 1 ≤ M) (t : I → ℝ) (ht : ∀ k, 0 < t k) :
    TwoSidedDecayWeight M (∑ k, t k) ≤ 4 ^ Fintype.card I * P t ∧ TwoSidedDecayWeight M (∑ k, t k) ≤ (∑ k, t k) * (4 ^ Fintype.card I * P t) := by
  set r := ∑ k, t k with hr
  set N := Fintype.card I
  have hle : ∀ k, t k ≤ r := fun k => Finset.single_le_sum (f := t) (fun j _ => (ht j).le) (Finset.mem_univ k)
  have r0 : 0 < r := Finset.sum_pos (fun k _ => ht k) Finset.univ_nonempty
  have hP : P t = (∏ k, (1 + t k) ^ 2)⁻¹ := by
    rw [P, ← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun k _ => ?_
    rw [Real.norm_of_nonneg (ht k).le, Real.rpow_neg (by linarith [ht k]), Real.rpow_two]
  have pos : 0 < ∏ k, (1 + t k) ^ 2 := Finset.prod_pos fun k _ => by have := ht k; positivity
  rw [hP]
  by_cases h1 : r ≤ 1
  · have hb : ∏ k, (1 + t k) ^ 2 ≤ 4 ^ N := by
      calc ∏ k, (1 + t k) ^ 2 ≤ ∏ _k : I, (4 : ℝ) :=
            Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => by nlinarith [hle k, ht k]
        _ = 4 ^ N := by rw [Finset.prod_const, Finset.card_univ]
    have one : 1 ≤ 4 ^ N * (∏ k, (1 + t k) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ pos, one_mul]; exact hb
    have rM : r ^ M ≤ r := by
      calc r ^ M ≤ r ^ 1 := pow_le_pow_of_le_one r0.le h1 (by omega)
        _ = r := pow_one r
    simp only [TwoSidedDecayWeight, h1, if_true]
    exact ⟨by linarith, by nlinarith⟩
  · push_neg at h1
    have hb : ∏ k, (1 + t k) ^ 2 ≤ 4 ^ N * r ^ (2 * N) := by
      calc ∏ k, (1 + t k) ^ 2 ≤ ∏ _k : I, (2 * r) ^ 2 :=
            Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => by nlinarith [hle k, ht k]
        _ = 4 ^ N * r ^ (2 * N) := by rw [Finset.prod_const, Finset.card_univ]; ring
    have k1 : (r ^ (2 * N))⁻¹ ≤ 4 ^ N * (∏ k, (1 + t k) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      calc (r ^ (2 * N))⁻¹ = 4 ^ N / (4 ^ N * r ^ (2 * N)) := by field_simp
        _ ≤ 4 ^ N / ∏ k, (1 + t k) ^ 2 := div_le_div_of_nonneg_left (by positivity) pos hb
    have k2 : (r ^ M)⁻¹ ≤ (r ^ (2 * N))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1.le (by omega))
    simp only [TwoSidedDecayWeight, not_le.2 h1, if_false]
    refine ⟨k2.trans k1, (k2.trans k1).trans (le_mul_of_one_le_left (by positivity) h1.le)⟩

variable {J : Type} [Fintype J] [DecidableEq J]

theorem det_bound (V : J → J → J → ℂ) (a : ℝ) (hV : ∀ i j k, ‖V i j k‖ ≤ a) (l : J → ℂ) :
    ‖(Matrix.of fun i => Matrix.of (V i) *ᵥ star l).det‖ ≤
      (Fintype.card J).factorial * ((Fintype.card J) * a * ‖l‖) ^ Fintype.card J := by
  have h := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ))
    (A := Matrix.of fun i => Matrix.of (V i) *ᵥ star l) (x := (Fintype.card J) * a * ‖l‖) fun i j => by
    show ‖∑ k, V i j k * star (l k)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖V i j k * star (l k)‖ ≤ ∑ k : J, a * ‖l‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, norm_star]
          exact mul_le_mul (hV i j k) (norm_le_pi_norm l k) (norm_nonneg _) ((norm_nonneg _).trans (hV i j k))
      _ = _ := by simp; ring
  simpa [nsmul_eq_mul] using h

theorem theta_smul_right (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (c : ℂ) :
    theta α H (c • A) = c ^ Fintype.card J * theta α H A := by
  simp only [theta, ← tsum_mul_left]
  congr 1; ext l
  have : (Matrix.of fun i => Matrix.of ((c • A) i) *ᵥ star l) = c • Matrix.of fun i => Matrix.of (A i) *ᵥ star l := by
    ext i j; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [this, det_smul]; ring

theorem poly_diff (Q : MvPolynomial (J ⊕ J) ℂ) (c : J → ℂ) :
    Differentiable ℂ (fun u : J → ℂ => MvPolynomial.eval (Sum.elim u c) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    cases k with
    | inl j => simp only [Sum.elim_inl]; fun_prop
    | inr j => simp

open Classical in
theorem good_diff {α : Frac J} (hα : Good α) (l : J → ℂ) : Differentiable ℂ (α l) := by
  obtain ⟨Λ, -, -, n, x, Q, h⟩ := hα
  rw [show α l = fun u => ∑ i, if l - x i ∈ Λ then MvPolynomial.eval (Sum.elim u (star l)) (Q i) else 0 from funext (h l)]
  refine Differentiable.fun_sum fun i _ => ?_
  by_cases hc : l - x i ∈ Λ
  · simpa [hc] using poly_diff (Q i) (star l)
  · simp [hc]

variable [Nonempty J]

theorem kb (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) {C : Set (J → J → ℂ)} (hC : C ⊆ Dom J) (cC : IsCompact C)
    (M : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ H ∈ C, ∀ A : J → J → J → ℂ, ∀ r : ℝ, 0 < r →
      ‖theta α (r • H) A‖ ≤ c * ‖A‖ ^ Fintype.card J * TwoSidedDecayWeight M r := by
  obtain ⟨c1, hc1⟩ := ((h1 J α hα).2 C hC cC).2 M
  obtain ⟨c2, hc2⟩ := h2 J α hα C hC cC M
  refine ⟨max (max c1 c2) 0, le_max_right _ _, fun H hH A r hr => ?_⟩
  have cp : 0 < Fintype.card J := Fintype.card_pos
  have base : ∀ A' : J → J → J → ℂ, ‖A'‖ ≤ 1 → ‖theta α (r • H) A'‖ ≤ max (max c1 c2) 0 * TwoSidedDecayWeight M r := by
    intro A' hA'
    unfold TwoSidedDecayWeight
    split_ifs with h
    · exact (hc2 H hH A' hA' r hr h).trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _))
    · push_neg at h
      refine (hc1 H hH A' hA' r h.le).trans ?_
      rw [div_eq_mul_inv]; gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  by_cases hA : A = 0
  · subst hA
    have : theta α (r • H) 0 = 0 := by
      rw [show (0 : J → J → J → ℂ) = (0 : ℂ) • 0 from (zero_smul ℂ _).symm, theta_smul_right, zero_pow cp.ne', zero_mul]
    rw [this, norm_zero]; have := Bw_nonneg_of_pos M hr; positivity
  have nA : 0 < ‖A‖ := norm_pos_iff.2 hA
  have e : A = ((‖A‖ : ℝ) : ℂ) • (((‖A‖⁻¹ : ℝ) : ℂ) • A) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ nA.ne', Complex.ofReal_one, one_smul]
  have n1 : ‖(((‖A‖⁻¹ : ℝ) : ℂ) • A)‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 nA.le), inv_mul_cancel₀ nA.ne']
  rw [e, theta_smul_right, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg nA.le, ← e]
  calc ‖A‖ ^ Fintype.card J * ‖theta α (r • H) (((‖A‖⁻¹ : ℝ) : ℂ) • A)‖ ≤ ‖A‖ ^ Fintype.card J * (max (max c1 c2) 0 * TwoSidedDecayWeight M r) :=
        by gcongr; exact base _ n1
    _ = _ := by ring

end ArtinGaloisProofs.GaussianCocycleRelation
