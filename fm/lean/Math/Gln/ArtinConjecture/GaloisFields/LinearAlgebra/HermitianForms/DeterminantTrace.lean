import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.HermitianForms.LoewnerOrder
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder MatrixOrder Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
variable {n : Type} [Fintype n] [DecidableEq n]

def qf (A : Matrix n n ℂ) (z : n → ℂ) : ℝ := (star z ⬝ᵥ (A *ᵥ z)).re

theorem qf_nonneg_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) (z : n → ℂ) : 0 ≤ qf A z :=
  (Complex.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg z)).1

theorem herm_dot {A : Matrix n n ℂ} (hA : A.IsHermitian) (y z : n → ℂ) :
    star y ⬝ᵥ (A *ᵥ z) = star (A *ᵥ y) ⬝ᵥ z := by
  rw [star_mulVec, hA.eq, dotProduct_mulVec]

theorem cs {A : Matrix n n ℂ} (hA : A.PosDef) (z w : n → ℂ) :
    (star z ⬝ᵥ w).re ^ 2 ≤ qf A z * qf A⁻¹ w := by
  set y := A⁻¹ *ᵥ w with hy
  have hAy : A *ᵥ y = w := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit), one_mulVec]
  have e1 : (star y ⬝ᵥ (A *ᵥ z)).re = (star z ⬝ᵥ w).re := by
    rw [herm_dot hA.1, hAy, show star w ⬝ᵥ z = star (star z ⬝ᵥ w) by rw [star_dotProduct], Complex.star_def, Complex.conj_re]
  have e2 : (star y ⬝ᵥ w).re = qf A⁻¹ w := by
    unfold qf
    rw [herm_dot hA.inv.1]
  have key : ∀ l : ℝ, 0 ≤ qf A⁻¹ w * (l * l) + (-2 * (star z ⬝ᵥ w).re) * l + qf A z := fun l => by
    refine le_trans (qf_nonneg_of_posSemidef hA.posSemidef (z - (l : ℂ) • y)) (le_of_eq ?_)
    unfold qf at e2 ⊢
    simp only [mulVec_sub, mulVec_smul, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hAy, smul_eq_mul, Complex.sub_re, Complex.star_def, Complex.conj_ofReal,
      Complex.re_ofReal_mul, e1, e2]
    ring
  have := discrim_le_zero key
  unfold discrim at this
  linarith

def ProjectionKillingLine (h : Matrix n n ℂ) (u : n → ℂ) : Matrix n n ℂ :=
  h - ((qf h u)⁻¹ : ℂ) • vecMulVec (h *ᵥ u) (star (h *ᵥ u))

theorem hermitianQuadraticForm_pos {h : Matrix n n ℂ} (hh : h.PosDef) {u : n → ℂ} (hu : u ≠ 0) : 0 < qf h u :=
  (Complex.pos_iff.1 (hh.dotProduct_mulVec_pos hu)).1

theorem star_dotProduct_mulVec_eq_qf {h : Matrix n n ℂ} (hh : h.PosDef) (u : n → ℂ) : star u ⬝ᵥ (h *ᵥ u) = (qf h u : ℂ) := by
  refine Complex.ext (by simp [qf]) ?_
  rw [Complex.ofReal_im]
  exact (Complex.nonneg_iff.1 (hh.posSemidef.dotProduct_mulVec_nonneg u)).2.symm

theorem star_dotProduct_Pm_mulVec_eq_shift {h : Matrix n n ℂ} (hh : h.PosDef) {u : n → ℂ} (hu : u ≠ 0) (z : n → ℂ) :
    star z ⬝ᵥ (ProjectionKillingLine h u *ᵥ z) = star (z - ((star (h *ᵥ u) ⬝ᵥ z) / (qf h u : ℂ)) • u) ⬝ᵥ
      (h *ᵥ (z - ((star (h *ᵥ u) ⬝ᵥ z) / (qf h u : ℂ)) • u)) := by
  have hb : (qf h u : ℂ) ≠ 0 := by exact_mod_cast (hermitianQuadraticForm_pos hh hu).ne'
  have e : star z ⬝ᵥ (h *ᵥ u) = star (star (h *ᵥ u) ⬝ᵥ z) := by
    rw [← star_dotProduct_star, star_star, dotProduct_comm]
  have e' : star u ⬝ᵥ (h *ᵥ z) = star (h *ᵥ u) ⬝ᵥ z := herm_dot hh.1 u z
  simp only [ProjectionKillingLine, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_sub, mulVec_smul, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e, e', star_dotProduct_mulVec_eq_qf hh]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
  field_simp
  ring

theorem posSemidef_Pm {h : Matrix n n ℂ} (hh : h.PosDef) {u : n → ℂ} (hu : u ≠ 0) : (ProjectionKillingLine h u).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · refine hh.1.sub (IsHermitian.ext fun i j => ?_)
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  · rw [star_dotProduct_Pm_mulVec_eq_shift hh hu]
    exact hh.posSemidef.dotProduct_mulVec_nonneg _

theorem posSemidef_sub_projectionKillingLine {h : Matrix n n ℂ} (hh : h.PosDef) {u : n → ℂ} (hu : u ≠ 0) : (h - ProjectionKillingLine h u).PosSemidef := by
  unfold ProjectionKillingLine
  rw [sub_sub_cancel]
  exact (posSemidef_vecMulVec_self_star _).smul (by
    exact_mod_cast inv_nonneg.2 (hermitianQuadraticForm_pos hh hu).le)

theorem cauchy_schwarz_Pm {h : Matrix n n ℂ} (hh : h.PosDef) {u : n → ℂ} (hu : u ≠ 0) (z : n → ℂ) {w : n → ℂ}
    (hw : star u ⬝ᵥ w = 0) : (star z ⬝ᵥ w).re ^ 2 ≤ qf (ProjectionKillingLine h u) z * qf h⁻¹ w := by
  have := cs hh (z - ((star (h *ᵥ u) ⬝ᵥ z) / (qf h u : ℂ)) • u) w
  rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hw, smul_zero, sub_zero] at this
  unfold qf at this ⊢
  rwa [star_dotProduct_Pm_mulVec_eq_shift hh hu]

theorem re_trace_inv_mul_Pm {h : Matrix n n ℂ} (hh : h.PosDef) {u : n → ℂ} (hu : u ≠ 0) :
    ((h⁻¹ * ProjectionKillingLine h u).trace).re = (Fintype.card n : ℝ) - 1 := by
  have hd : IsUnit h.det := (isUnit_iff_isUnit_det h).1 hh.isUnit
  have e : u ⬝ᵥ star (h *ᵥ u) = (qf h u : ℂ) := by
    rw [dotProduct_comm, ← herm_dot hh.1, star_dotProduct_mulVec_eq_qf hh]
  rw [ProjectionKillingLine, Matrix.mul_sub, Matrix.mul_smul, nonsing_inv_mul _ hd, mul_vecMulVec, mulVec_mulVec,
    nonsing_inv_mul _ hd, one_mulVec, trace_sub, trace_one, trace_smul, trace_vecMulVec, e, smul_eq_mul,
    inv_mul_cancel₀ (by exact_mod_cast (hermitianQuadraticForm_pos hh hu).ne')]
  simp

open scoped Matrix.Norms.L2Operator in
theorem trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  set S := CFC.sqrt A
  have hS0 : (0 : Matrix n n ℂ) ≤ S := CFC.sqrt_nonneg _
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hSh : Sᴴ = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have h := hB.conjTranspose_mul_mul_same S
  rw [hSh] at h
  rw [← hSS, Matrix.mul_assoc, trace_mul_comm]
  exact (Complex.nonneg_iff.1 (h.trace_nonneg)).1

theorem det_le_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (ht : A.trace.re ≤ N * c) : A.det.re ≤ c ^ N := by
  set ev := hA.isHermitian.eigenvalues with hev
  have h0 : ∀ i, 0 ≤ ev i := fun i => hA.eigenvalues_nonneg i
  have hs : ∑ i, ev i ≤ N * c := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa using ht
  have hd : A.det.re = ∏ i, ev i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    have : (∏ i, (RCLike.ofReal (ev i) : ℂ)) = ((∏ i, ev i : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; rfl
    rw [this, Complex.ofReal_re]
  rw [hd]
  calc ∏ i, ev i ≤ ∏ i, c * Real.exp (ev i / c - 1) := Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => by
        have := Real.add_one_le_exp (ev i / c - 1)
        calc ev i = c * (ev i / c) := by field_simp
          _ ≤ c * Real.exp (ev i / c - 1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = c ^ N * Real.exp (∑ i, (ev i / c - 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]
    _ ≤ c ^ N := by
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        have : (∑ i, ev i) / c ≤ N := (div_le_iff₀ hc).2 hs
        simpa using this

open scoped Matrix.Norms.L2Operator in
theorem det_trace {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c)
    (ht : ((A⁻¹ * B).trace).re ≤ N * c) : B.det.re ≤ c ^ N * A.det.re := by
  set S := CFC.sqrt A⁻¹
  have hS0 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ S := CFC.sqrt_nonneg _
  have hSS : S * S = A⁻¹ := CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg
  have hSh : Sᴴ = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hP : (S * B * S).PosSemidef := by
    have := hB.posSemidef.conjTranspose_mul_mul_same S
    rwa [hSh] at this
  have h := det_le_pow hP hc (by rw [trace_mul_comm, ← Matrix.mul_assoc, hSS]; exact ht)
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hSS, det_nonsing_inv, Ring.inverse_eq_inv'] at h
  obtain ⟨a, ha, hea⟩ : ∃ a : ℝ, 0 < a ∧ A.det = (a : ℂ) := by
    obtain ⟨h1, h2⟩ := Complex.pos_iff.1 hA.det_pos
    exact ⟨_, h1, Complex.ext rfl (by simpa using h2.symm)⟩
  rw [hea, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h
  rw [hea, Complex.ofReal_re]
  calc B.det.re = a * (a⁻¹ * B.det.re) := by field_simp
    _ ≤ a * c ^ N := mul_le_mul_of_nonneg_left h ha.le
    _ = c ^ N * a := by ring

end ArtinGaloisProofs.RelativeWhitneyForms
