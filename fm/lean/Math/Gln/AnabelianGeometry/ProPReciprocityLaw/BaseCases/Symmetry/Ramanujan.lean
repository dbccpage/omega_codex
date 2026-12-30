import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Taylor
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Mobius
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Graded

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology Real
open UpperHalfPlane hiding I
open Filter PowerSeries Derivative
open ModularForm (E₄ E₆)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

section Field

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] {M : SL(2, K)} {κ w : K} {P Q R : K → K}

structure IsRamanujanAt (κ : K) (P Q R : K → K) (w : K) : Prop where
  two : HasDerivAt P (κ * (12⁻¹ * (P w * P w - Q w))) w
  four : HasDerivAt Q (κ * (3⁻¹ * (P w * Q w - R w))) w
  six : HasDerivAt R (κ * (2⁻¹ * (P w * R w - Q w * Q w))) w

def quasiSlash (κ : K) (M : SL(2, K)) (P : K → K) (w : K) : K :=
  slash 2 M P w - 12 / κ * M 1 0 * (factor M w)⁻¹

theorem IsRamanujanAt.comp (h : IsRamanujanAt κ P Q R (mobius M w)) (hκ : κ ≠ 0) (hw : factor M w ≠ 0) :
    IsRamanujanAt κ (quasiSlash κ M P) (slash 4 M Q) (slash 6 M R) w := by
  refine ⟨((hasDerivAt_slash hw h.two 2).fun_sub
    (((hasDerivAt_factor M w).fun_inv hw).const_mul (12 / κ * M 1 0))).congr_deriv ?_,
    (hasDerivAt_slash hw h.four 4).congr_deriv ?_, (hasDerivAt_slash hw h.six 6).congr_deriv ?_⟩ <;>
  · simp only [quasiSlash, slash, zpow_neg, zpow_ofNat, Int.cast_ofNat]
    field_simp
    ring

end Field

structure IsRamanujan (P Q R : ℍ → ℂ) : Prop where
  two : MDiff P ∧ D P = (12⁻¹ : ℂ) • (P * P - Q)
  four : MDiff Q ∧ D Q = (3⁻¹ : ℂ) • (P * Q - R)
  six : MDiff R ∧ D R = (2⁻¹ : ℂ) • (P * R - Q * Q)

theorem hasDerivAt_comp_ofComplex {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    HasDerivAt (f ∘ ofComplex) (2 * π * Complex.I * D f τ) τ := by
  rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hf τ)).hasDerivAt

theorem deriv_restrict {F : ℂ → ℂ} {g : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasDerivAt F (2 * π * Complex.I * g τ) τ) :
    MDiff (fun τ : ℍ => F τ) ∧ D (fun τ : ℍ => F τ) = g := by
  have H (τ : ℍ) : HasDerivAt ((fun τ : ℍ => F τ) ∘ ofComplex) (2 * π * Complex.I * g τ) τ :=
    (h τ).congr_of_eventuallyEq ((eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp F)
  refine ⟨fun τ => UpperHalfPlane.mdifferentiableAt_iff.mpr (H τ).differentiableAt, funext fun τ => ?_⟩
  rw [normalizedDerivOfComplex, (H τ).deriv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

theorem isRamanujanAt_eisenstein (τ : ℍ) : IsRamanujanAt (2 * π * Complex.I)
    (EisensteinSeries.E2 ∘ ofComplex) (E₄ ∘ ofComplex) (E₆ ∘ ofComplex) τ := by
  refine ⟨(hasDerivAt_comp_ofComplex E2_mdifferentiable τ).congr_deriv ?_,
    (hasDerivAt_comp_ofComplex (f := E₄) E₄.holo' τ).congr_deriv ?_,
    (hasDerivAt_comp_ofComplex (f := E₆) E₆.holo' τ).congr_deriv ?_⟩ <;>
  simp [normalizedDerivOfComplex_E₂, normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆, sq]

theorem exists_isRamanujan (χ : SL(2, ℚ)) :
    ∃ P, IsRamanujan P (⇑E₄ ∣[(4 : ℤ)] toReal χ) (⇑E₆ ∣[(6 : ℤ)] toReal χ) := by
  let M := Matrix.SpecialLinearGroup.map (Rat.castHom ℂ) χ
  have hd (τ : ℍ) : factor M τ = denom (toReal χ) τ := by simp [factor, denom, M]
  have hm (τ : ℍ) : mobius M τ = (toReal χ • τ : ℍ) := by
    rw [mobius, hd, coe_smul_of_det_pos (by simp)]; simp [num, M]
  have hs (k : ℤ) (f : ℍ → ℂ) : f ∣[k] toReal χ = fun τ : ℍ => slash k M (f ∘ ofComplex) τ := by
    ext τ
    rw [slash_toReal_apply, slash, hd, hm, Function.comp_apply, ofComplex_apply, mul_comm]
  have H (τ : ℍ) := IsRamanujanAt.comp (M := M) (w := τ)
    ((hm τ).symm ▸ isRamanujanAt_eisenstein (toReal χ • τ)) Complex.two_pi_I_ne_zero
    (hd τ ▸ denom_ne_zero _ _)
  rw [hs, hs]
  exact ⟨fun τ => quasiSlash (2 * π * Complex.I) M (EisensteinSeries.E2 ∘ ofComplex) τ,
    deriv_restrict fun τ => (H τ).two, deriv_restrict fun τ => (H τ).four,
    deriv_restrict fun τ => (H τ).six⟩

variable {q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]}

theorem twelve_inv_mem {S : Subring ℂ} (h6 : (6 : ℂ)⁻¹ ∈ S) : (12 : ℂ)⁻¹ ∈ S := by
  rw [show (12 : ℂ)⁻¹ = 3 * 6⁻¹ ^ 2 by norm_num]
  exact mul_mem (ofNat_mem S 3) (pow_mem h6 2)

theorem IsRamanujan.hasIntegralTaylor {P Q R : ℍ → ℂ} (h : IsRamanujan P Q R)
    (h6 : (6 : ℂ)⁻¹ ∈ integersAt j) (hQ : HasIntegralTaylor j Q) (hR : HasIntegralTaylor j R)
    (hΔ : ‖j (Q UpperHalfPlane.I ^ 3 - R UpperHalfPlane.I ^ 2)‖ = 1) : HasIntegralTaylor j P := by
  have hP := h.two.1
  refine ⟨hP, fun n => ?_⟩
  induction n using Nat.case_strong_induction_on with
  | hz =>
    have H := ((((hQ.pow 2).mul hQ.deriv).smul (ofNat_mem _ 3)).sub
      ((hR.mul hR.deriv).smul (ofNat_mem _ 2))).mem 0
    change ‖j (P _)‖ ≤ 1
    rw [← mul_one ‖_‖]
    nth_rw 1 [← hΔ]
    rw [← norm_mul, ← map_mul]
    refine le_of_eq_of_le (congrArg (‖j ·‖) ?_) H
    simp [h.four.2, h.six.2]
    ring
  | hi n ih =>
    have hm := iterate_deriv_mul_mem hP hP n ih ih
    rw [← sub_add_cancel (P * P) Q, iterate_deriv_add ((hP.mul hP).sub hQ.1) hQ.1] at hm
    rw [Function.iterate_succ_apply, h.two.2, iterate_deriv_smul ((hP.mul hP).sub hQ.1)]
    exact mul_mem (twelve_inv_mem h6) ((add_mem_cancel_right (hQ.2 n)).mp hm)

structure IsDiscSolution (P Q R : ℂ_[q] → ℂ_[q]) : Prop where
  two : ∃ p, HasDiscSeries p P
  four : ∃ p, HasDiscSeries p Q
  six : ∃ p, HasDiscSeries p R
  equation : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → IsRamanujanAt 1 P Q R w

theorem IsRamanujan.isDiscSolution {P Q R : ℍ → ℂ} (h : IsRamanujan P Q R) (hq : 3 ≤ q)
    (hP : HasIntegralTaylor j P) (hQ : HasIntegralTaylor j Q) (hR : HasIntegralTaylor j R) :
    IsDiscSolution (taylorSum j P) (taylorSum j Q) (taylorSum j R) := by
  refine ⟨⟨_, hP.hasDiscSeries hq⟩, ⟨_, hQ.hasDiscSeries hq⟩, ⟨_, hR.hasDiscSeries hq⟩, fun w hw => ?_⟩
  have H {f g : ℍ → ℂ} {c : ℂ} (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g)
      (he : D f = c • (P * f - g)) : HasDerivAt (taylorSum j f)
        (1 * (j c * (taylorSum j P w * taylorSum j f w - taylorSum j g w))) w := by
    rw [one_mul, ← hP.taylorSum_mul hf hq hw, ← (hP.mul hf).taylorSum_sub hg hq hw,
      ← taylorSum_smul j ((hP.mul hf).sub hg).1, ← he]
    exact hf.hasDerivAt hq hw
  refine ⟨(H hP hQ h.two.2).congr_deriv ?_, (H hQ hR h.four.2).congr_deriv ?_,
    (H hR (hQ.mul hQ) h.six.2).congr_deriv ?_⟩ <;>
  simp only [map_inv₀, map_ofNat, hQ.taylorSum_mul hQ hq hw]

variable {P Q R P' Q' R' : ℂ_[q] → ℂ_[q]}

theorem IsDiscSolution.comp (h : IsDiscSolution P Q R) {M : SL(2, ℂ_[q])} (hM : IsIwahori M) :
    IsDiscSolution (quasiSlash 1 M P) (slash 4 M Q) (slash 6 M R) := by
  obtain ⟨⟨_, hP⟩, ⟨_, hQ⟩, ⟨_, hR⟩, h⟩ := h
  obtain ⟨_, hP⟩ := hP.exists_slash hM 2
  obtain ⟨_, hd, -⟩ := gaussBounded_inv_factor hM
  exact ⟨⟨_, hP.sub (hd.const_mul _)⟩, hQ.exists_slash hM 4, hR.exists_slash hM 6,
    fun w hw => (h _ (norm_mobius_le hM hw)).comp one_ne_zero (factor_ne_zero hM hw)⟩

theorem X_pow_succ_dvd {K : Type*} [Field K] [CharZero K] {p p' : K⟦X⟧} {n : ℕ}
    (h0 : constantCoeff p = constantCoeff p') (h : X ^ n ∣ derivative p - derivative p') :
    X ^ (n + 1) ∣ p - p' := by
  rw [X_pow_dvd_iff] at *
  rintro (_ | m) hm
  · simp [h0]
  · simpa [coeff_derivative, sub_eq_zero, Nat.cast_add_one_ne_zero] using h m (by omega)

theorem IsDiscSolution.unique (h : IsDiscSolution P Q R) (h' : IsDiscSolution P' Q' R')
    (h2 : P 0 = P' 0) (h4 : Q 0 = Q' 0) (h6 : R 0 = R' 0) {w : ℂ_[q]} (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    Q w = Q' w ∧ R w = R' w := by
  obtain ⟨⟨a, hP⟩, ⟨b, hQ⟩, ⟨c, hR⟩, h⟩ := h
  obtain ⟨⟨a', hP'⟩, ⟨b', hQ'⟩, ⟨c', hR'⟩, h'⟩ := h'
  have H (n : ℕ) : X ^ n ∣ a - a' ∧ X ^ n ∣ b - b' ∧ X ^ n ∣ c - c' := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ha, hb, hc⟩ := ih
      have step {F G F' G' f g f' g'} {t : ℂ_[q]} (hF : HasDiscSeries f F) (hG : HasDiscSeries g G)
          (hF' : HasDiscSeries f' F') (hG' : HasDiscSeries g' G') (h0 : F 0 = F' 0)
          (hd : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → HasDerivAt F (1 * (t * (P w * F w - G w))) w)
          (hd' : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → HasDerivAt F' (1 * (t * (P' w * F' w - G' w))) w)
          (hf : X ^ n ∣ f - f') (hg : X ^ n ∣ g - g') : X ^ (n + 1) ∣ f - f' := by
        refine X_pow_succ_dvd (by rw [← hF.apply_zero, ← hF'.apply_zero, h0]) ?_
        rw [hF.derivative_eq ((((hP.mul hF).sub hG).const_mul t).const_mul 1) hd,
          hF'.derivative_eq ((((hP'.mul hF').sub hG').const_mul t).const_mul 1) hd',
          ← mul_sub, ← mul_sub, sub_sub_sub_comm]
        exact (((dvd_mul_sub_mul ha hf).sub hg).mul_left _).mul_left _
      exact ⟨step hP hQ hP' hQ' h2 (fun w hw => (h w hw).two) (fun w hw => (h' w hw).two) ha hb,
        step hQ hR hQ' hR' h4 (fun w hw => (h w hw).four) (fun w hw => (h' w hw).four) hb hc,
        step hR (hQ.mul hQ) hR' (hQ'.mul hQ') h6 (fun w hw => (h w hw).six)
          (fun w hw => (h' w hw).six) hc (dvd_mul_sub_mul hb hb)⟩
  have he {f f' : ℂ_[q]⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ f - f') : f = f' :=
    sub_eq_zero.mp (PowerSeries.ext fun n => X_pow_dvd_iff.mp (h (n + 1)) n n.lt_succ_self)
  obtain rfl := he fun n => (H n).2.1
  obtain rfl := he fun n => (H n).2.2
  exact ⟨hQ.apply_eq hQ' hw, hR.apply_eq hR' hw⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
