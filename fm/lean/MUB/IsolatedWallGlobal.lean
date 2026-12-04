import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MUB.IsolatedWall
import MUB.RankLift

/-!
# Canonical Isolated Triple `T₀`, Pure-State Attainment, Mixed-State Obstruction & SOS Bridge

Discharges the analytic and Hilbert-space `Terms` of `MUB.IsolatedWall` over Mathlib `v4.33.0`:
1. **Explicit `T0`** as `Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))` and
   unconditional proof `t0_is_mub`.
2. **Pure-state agreement identity & wall-score equivalence** (`pure_state_agreement_identity`,
   `pure_state_wall_score_eq`) and connection to `MUB.IsolatedWall`.
3. **Exact attainment witness `v₀ ∈ EuclideanSpace ℂ (Fin 6)`**:
   `‖v₀‖ = 1`, `twoCopyAgreement T0 v₀ = (24 - Real.sqrt 6) / 120`, and
   `wallFeasibility T0 v₀ = (88 + 3 * Real.sqrt 6) / 100`.
4. **Mixed-state obstruction `rho ∈ Matrix (Fin 6) (Fin 6) ℂ`**:
   Hermitian, positive semidefinite, `trace = 1`, `trace (rho * rho) = 1 / 2`, uniform `1 / 6`
   overlaps on all 18 `T0` vectors, and `1 / 6 < (24 - Real.sqrt 6) / 120`.
5. **SDD congruence & global pure-state lower bound bridge**:
   `posDef_of_sdd`, `posSemidef_of_sdd`, `posSemidef_of_kernel_and_sdd_congruence` (plus mod-`p`
   wrapper via `RankLift.isUnit_of_zmod_det_ne_zero`), `sym2Lift`, `veroneseLift441`, and
   `global_wall_lower_bound_of_veronese_sos`.
-/

namespace MUBFullBridge.IsolatedWallGlobal

open scoped InnerProductSpace ComplexOrder Matrix

-- ============================================================================
-- Section 0: Algebraic & Radical Helpers (`√2`, `√3`, `√5`, `√6`, `ω`)
-- ============================================================================

section Helpers

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private lemma sqrt2_pow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sqrt2_sq]
private lemma sqrt3_pow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, sqrt3_sq]
private lemma sqrt5_pow3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, sqrt5_sq]
private lemma sqrt2_pow4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [sqrt2_sq]
private lemma sqrt3_pow4 : Real.sqrt 3 ^ 4 = 9 := by nlinarith [sqrt3_sq]
private lemma sqrt5_pow4 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [sqrt5_sq]
private lemma sqrt3_pow5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by rw [pow_succ, sqrt3_pow4]
private lemma sqrt3_pow6 : Real.sqrt 3 ^ 6 = 27 := by nlinarith [sqrt3_sq, sqrt3_pow4]
private lemma sqrt3_pow8 : Real.sqrt 3 ^ 8 = 81 := by nlinarith [sqrt3_pow4]
private lemma sqrt3_pow10 : Real.sqrt 3 ^ 10 = 243 := by nlinarith [sqrt3_sq, sqrt3_pow8]
private lemma sqrt3_pow12 : Real.sqrt 3 ^ 12 = 729 := by nlinarith [sqrt3_pow4, sqrt3_pow8]

private lemma sqrt2_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
private lemma sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
private lemma sqrt6_mul_self : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)

private lemma sqrt6_eq_mul : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]

private lemma inv_sqrt2_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h : (Real.sqrt 2) ≠ 0 := by positivity
  field_simp [h]
  linarith [sqrt2_mul_self]

private lemma inv_sqrt3_eq : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
  have h : (Real.sqrt 3) ≠ 0 := by positivity
  field_simp [h]
  linarith [sqrt3_mul_self]

/-- Primitive cube root of unity `ω = -1/2 + i √3 / 2`. -/
noncomputable def omegaC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- `1 / √2` in `ℂ`. -/
noncomputable def invSqrt2C : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- `1 / √3` in `ℂ`. -/
noncomputable def invSqrt3C : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)

@[simp]
lemma omegaC_re : omegaC.re = -1 / 2 := rfl

@[simp]
lemma omegaC_im : omegaC.im = Real.sqrt 3 / 2 := rfl

lemma omegaC_mul_star : omegaC * star omegaC = 1 := by
  apply Complex.ext
  · simp [omegaC]
    nlinarith [sqrt3_mul_self]
  · simp [omegaC]
    ring

lemma star_omegaC : star omegaC = omegaC ^ 2 := by
  apply Complex.ext
  · simp [omegaC, pow_two]
    nlinarith [sqrt3_mul_self]
  · simp [omegaC, pow_two]
    ring

lemma omegaC_cubed : omegaC ^ 3 = 1 := by
  apply Complex.ext
  · simp [omegaC, pow_three]
    ring_nf
    simp only [sqrt3_sq]
    ring
  · simp [omegaC, pow_three]
    ring_nf
    simp only [sqrt3_pow3]
    ring

/-- Reduced cube-root table `ω^(k mod 3)` avoiding nested powers in `simp`. -/
noncomputable def omegaPow : Fin 3 → ℂ
  | 0 => 1
  | 1 => omegaC
  | 2 => omegaC ^ 2

lemma omegaC_pow_eq (n : ℕ) :
    omegaC ^ n = omegaPow ⟨n % 3, Nat.mod_lt _ (by decide)⟩ := by
  have h : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_lhs => rw [h, pow_add, pow_mul, omegaC_cubed, one_pow, one_mul]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h0 | h0 <;> simp [h0, omegaPow]

lemma one_add_omegaC_add_sq : 1 + omegaC + omegaC ^ 2 = 0 := by
  apply Complex.ext
  · simp [omegaC, pow_two]
    nlinarith [sqrt3_mul_self]
  · simp [omegaC, pow_two]
    ring

end Helpers

-- ============================================================================
-- Section 1: Explicit Canonical Triple `T0` & Unconditional MUB Proof
-- ============================================================================

section CanonicalTriple

private noncomputable def qubitVec (b : Fin 3) (m : Fin 2) : Fin 2 → ℂ :=
  match b with
  | 0 => fun j => if j = m then 1 else 0
  | 1 => fun j => invSqrt2C * (if j.val * m.val = 1 then -1 else 1)
  | 2 => fun j => invSqrt2C * (if j = 0 then 1 else if m = 0 then Complex.I else -Complex.I)

private noncomputable def qutritVec (b : Fin 3) (m : Fin 3) : Fin 3 → ℂ :=
  match b with
  | 0 => fun j => if j = m then 1 else 0
  | 1 => fun j => invSqrt3C * omegaC ^ (j.val * m.val)
  | 2 => fun j => invSqrt3C * omegaC ^ (j.val * j.val + m.val * j.val)

private noncomputable def tensorEntry (u₂ : Fin 2 → ℂ) (u₃ : Fin 3 → ℂ) : Fin 6 → ℂ :=
  fun j => u₂ ⟨j.val / 3, by omega⟩ * u₃ ⟨j.val % 3, by omega⟩

private lemma inner_tensorEntry (u₂ v₂ : Fin 2 → ℂ) (u₃ v₃ : Fin 3 → ℂ) :
    (∑ j : Fin 6, tensorEntry v₂ v₃ j * star (tensorEntry u₂ u₃ j)) =
      (∑ j₂ : Fin 2, v₂ j₂ * star (u₂ j₂)) * (∑ j₃ : Fin 3, v₃ j₃ * star (u₃ j₃)) := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_three, tensorEntry]
  change v₂ 0 * v₃ 0 * star (u₂ 0 * u₃ 0) + v₂ 0 * v₃ 1 * star (u₂ 0 * u₃ 1) +
      v₂ 0 * v₃ 2 * star (u₂ 0 * u₃ 2) + v₂ 1 * v₃ 0 * star (u₂ 1 * u₃ 0) +
      v₂ 1 * v₃ 1 * star (u₂ 1 * u₃ 1) + v₂ 1 * v₃ 2 * star (u₂ 1 * u₃ 2) =
    (v₂ 0 * star (u₂ 0) + v₂ 1 * star (u₂ 1)) *
      (v₃ 0 * star (u₃ 0) + v₃ 1 * star (u₃ 1) + v₃ 2 * star (u₃ 2))
  simp only [star_mul]
  ring

private lemma qubitVec_inner_self (b : Fin 3) (m₁ m₂ : Fin 2) :
    (∑ j : Fin 2, qubitVec b m₂ j * star (qubitVec b m₁ j)) = if m₁ = m₂ then 1 else 0 := by
  fin_cases b <;> fin_cases m₁ <;> fin_cases m₂
  all_goals
    simp only [qubitVec, Fin.sum_univ_two, invSqrt2C]
    apply Complex.ext <;>
    · simp [inv_sqrt2_eq]
      try ring_nf
      try simp only [sqrt2_sq]
      try ring

private lemma qutritVec_inner_self (b : Fin 3) (m₁ m₂ : Fin 3) :
    (∑ j : Fin 3, qutritVec b m₂ j * star (qutritVec b m₁ j)) = if m₁ = m₂ then 1 else 0 := by
  fin_cases b
  · fin_cases m₁ <;> fin_cases m₂ <;> simp [qutritVec]
  all_goals
    fin_cases m₁ <;> fin_cases m₂
    all_goals
      simp only [qutritVec, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, invSqrt3C]
      simp only [omegaC_pow_eq]
      norm_num [omegaPow]
      apply Complex.ext <;>
      · simp [omegaC, pow_two]
        try simp only [inv_sqrt3_eq]
        try ring_nf
        try simp only [sqrt3_sq, sqrt3_pow3, sqrt3_pow4, sqrt3_pow5, sqrt3_pow6]
        try ring

private lemma qubitVec_mub (b₁ b₂ : Fin 3) (hb : b₁ ≠ b₂) (m₁ m₂ : Fin 2) :
    ‖∑ j : Fin 2, qubitVec b₂ m₂ j * star (qubitVec b₁ m₁ j)‖ ^ 2 = (1 / 2 : ℝ) := by
  fin_cases b₁ <;> fin_cases b₂ <;> try exact absurd rfl hb
  all_goals
    fin_cases m₁ <;> fin_cases m₂ <;>
    simp only [qubitVec, Fin.sum_univ_two, invSqrt2C] <;>
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    · simp [inv_sqrt2_eq]
      ring_nf
      simp only [sqrt2_sq, sqrt2_pow4]
      norm_num

private lemma qutritVec_mub (b₁ b₂ : Fin 3) (hb : b₁ ≠ b₂) (m₁ m₂ : Fin 3) :
    ‖∑ j : Fin 3, qutritVec b₂ m₂ j * star (qutritVec b₁ m₁ j)‖ ^ 2 = (1 / 3 : ℝ) := by
  fin_cases b₁ <;> fin_cases b₂ <;> try exact absurd rfl hb
  all_goals
    fin_cases m₁ <;> fin_cases m₂ <;>
    simp only [qutritVec, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, invSqrt3C] <;>
    simp only [omegaC_pow_eq] <;>
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    norm_num [omegaPow] <;>
    · simp [omegaC, pow_two]
      try simp only [inv_sqrt3_eq]
      ring_nf
      simp only [sqrt3_sq, sqrt3_pow4, sqrt3_pow6, sqrt3_pow8, sqrt3_pow10, sqrt3_pow12]
      norm_num

/-- Coordinate form of the canonical isolated MUB triple `T₀ = {Z₂⊗Z₃, X₂⊗Q₀, Y₂⊗Q₁}`. -/
noncomputable def t0EntryC (b : Fin 3) (m : Fin 6) : Fin 6 → ℂ :=
  tensorEntry (qubitVec b ⟨m.val / 3, by omega⟩) (qutritVec b ⟨m.val % 3, by omega⟩)

/-- Canonical isolated MUB triple vectors in `EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def t0Vec (b : Fin 3) (m : Fin 6) : EuclideanSpace ℂ (Fin 6) :=
  WithLp.toLp 2 (t0EntryC b m)

lemma t0Vec_orthonormal (b : Fin 3) : Orthonormal ℂ (t0Vec b) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  rw [t0Vec, t0Vec, EuclideanSpace.inner_toLp_toLp]
  change (∑ j : Fin 6, t0EntryC b m₂ j * star (t0EntryC b m₁ j)) = if m₁ = m₂ then 1 else 0
  simp only [t0EntryC, inner_tensorEntry, qubitVec_inner_self, qutritVec_inner_self]
  fin_cases m₁ <;> fin_cases m₂ <;> simp

lemma t0Vec_span_top (b : Fin 3) : ⊤ ≤ Submodule.span ℂ (Set.range (t0Vec b)) := by
  have hli : LinearIndependent ℂ (t0Vec b) := (t0Vec_orthonormal b).linearIndependent
  have hcard : Fintype.card (Fin 6) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 6)) := by
    simp
  exact (hli.span_eq_top_of_card_eq_finrank hcard).ge

/-- Explicit canonical isolated MUB triple `T₀` as three `OrthonormalBasis` instances on `ℂ⁶`. -/
noncomputable def T0 (b : Fin 3) : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) :=
  OrthonormalBasis.mk (t0Vec_orthonormal b) (t0Vec_span_top b)

@[simp]
lemma T0_apply (b : Fin 3) (m : Fin 6) : T0 b m = t0Vec b m := by
  rw [T0, OrthonormalBasis.coe_mk]

/-- Unconditional MUB property of `T0`: distinct bases satisfy `|⟨T₀ b₁ j, T₀ b₂ k⟩|² = 1/6`. -/
theorem t0_is_mub :
    ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ → ∀ j k : Fin 6, ‖⟪T0 b₁ j, T0 b₂ k⟫_ℂ‖ ^ 2 = (1 / 6 : ℝ) := by
  intro b₁ b₂ hb j k
  rw [T0_apply, T0_apply, t0Vec, t0Vec, EuclideanSpace.inner_toLp_toLp]
  change ‖∑ x : Fin 6, t0EntryC b₂ k x * star (t0EntryC b₁ j x)‖ ^ 2 = (1 / 6 : ℝ)
  simp only [t0EntryC, inner_tensorEntry, norm_mul, mul_pow]
  rw [qubitVec_mub b₁ b₂ hb, qutritVec_mub b₁ b₂ hb]
  norm_num

end CanonicalTriple

-- ============================================================================
-- Section 2: Pure-State Agreement Identity, Wall-Score & `MUB.IsolatedWall`
-- ============================================================================

section PureStateIdentities

/-- Mean two-copy agreement `C_T(v) = (1/3) ∑_{b,j} |⟨T b j, v⟩|⁴` on `ℂ⁶`. -/
noncomputable def twoCopyAgreement
    (T : Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    (v : EuclideanSpace ℂ (Fin 6)) : ℝ :=
  (1 / 3 : ℝ) * ∑ b : Fin 3, ∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2) ^ 2

/-- Feasibility score `f_T(v) = 1 - (6/5) ∑_{b,j} (|⟨T b j, v⟩|² - 1/6)²` on `ℂ⁶`. -/
noncomputable def wallFeasibility
    (T : Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    (v : EuclideanSpace ℂ (Fin 6)) : ℝ :=
  1 - (6 / 5 : ℝ) * ∑ b : Fin 3, ∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2 - 1 / 6) ^ 2

lemma sum_prob_eq_norm_sq
    (B : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    (v : EuclideanSpace ℂ (Fin 6)) :
    ∑ j : Fin 6, ‖⟪B j, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 :=
  B.sum_sq_norm_inner_right v

/-- Exact agreement-deviation identity for any triple of orthonormal bases and unit vector `v`. -/
theorem pure_state_agreement_identity
    (T : Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    {v : EuclideanSpace ℂ (Fin 6)} (hv : ‖v‖ = 1) :
    3 * (twoCopyAgreement T v - 1 / 6) =
      ∑ b : Fin 3, ∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2 - 1 / 6) ^ 2 := by
  have hsum : ∀ b : Fin 3, ∑ j : Fin 6, ‖⟪T b j, v⟫_ℂ‖ ^ 2 = 1 := fun b => by
    rw [sum_prob_eq_norm_sq, hv, one_pow]
  have hdev : ∀ b : Fin 3,
      ∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2 - 1 / 6) ^ 2 =
        (∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2) ^ 2) - 1 / 6 := by
    intro b
    have hexp : ∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2 - 1 / 6) ^ 2 =
        (∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2) ^ 2) -
        (1 / 3 : ℝ) * (∑ j : Fin 6, ‖⟪T b j, v⟫_ℂ‖ ^ 2) +
        (∑ _j : Fin 6, (1 / 36 : ℝ)) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
    rw [hexp, hsum b, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  simp only [twoCopyAgreement, hdev]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

/-- Exact affine equivalence `f_T(v) = (8 - 18 C_T(v)) / 5` for any unit vector `v`. -/
theorem pure_state_wall_score_eq
    (T : Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    {v : EuclideanSpace ℂ (Fin 6)} (hv : ‖v‖ = 1) :
    wallFeasibility T v = (8 - 18 * twoCopyAgreement T v) / 5 := by
  rw [wallFeasibility, ← pure_state_agreement_identity T hv]
  ring

/-- Real evaluation `a + b √6` of `MUB.IsolatedWall.QSqrt6`. -/
noncomputable def qSqrt6Eval (x : MUB.IsolatedWall.QSqrt6) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 6

lemma wallFromAgreement_eval (c : MUB.IsolatedWall.QSqrt6) :
    qSqrt6Eval (MUB.IsolatedWall.wallFromAgreement c) = (8 - 18 * qSqrt6Eval c) / 5 := by
  simp only [MUB.IsolatedWall.wallFromAgreement, MUB.IsolatedWall.QSqrt6.fromRat,
    MUB.IsolatedWall.QSqrt6.sub, MUB.IsolatedWall.QSqrt6.scale, qSqrt6Eval]
  push_cast
  ring

lemma agreementFromWall_eval (w : MUB.IsolatedWall.QSqrt6) :
    qSqrt6Eval (MUB.IsolatedWall.agreementFromWall w) = (8 - 5 * qSqrt6Eval w) / 18 := by
  simp only [MUB.IsolatedWall.agreementFromWall, MUB.IsolatedWall.QSqrt6.fromRat,
    MUB.IsolatedWall.QSqrt6.sub, MUB.IsolatedWall.QSqrt6.scale, qSqrt6Eval]
  push_cast
  ring

lemma matchFloor_eval : qSqrt6Eval MUB.IsolatedWall.matchFloor = (24 - Real.sqrt 6) / 120 := by
  simp only [MUB.IsolatedWall.matchFloor, qSqrt6Eval]
  push_cast
  ring

lemma wallScore_eval : qSqrt6Eval MUB.IsolatedWall.wallScore = (88 + 3 * Real.sqrt 6) / 100 := by
  simp only [MUB.IsolatedWall.wallScore, qSqrt6Eval]
  push_cast
  ring

lemma gapConst_eval : qSqrt6Eval MUB.IsolatedWall.gapConst = (4 - Real.sqrt 6) / 40 := by
  simp only [MUB.IsolatedWall.gapConst, qSqrt6Eval]
  push_cast
  ring

/-- Connects rational probability lists directly to `MUB.IsolatedWall.feasibility_eq_wall_of_agreement`
when a state's measurement probabilities on `T` agree with rational lists `p₀, p₁, p₂`. -/
theorem pure_state_rat_feasibility_bridge
    (T : Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    {v : EuclideanSpace ℂ (Fin 6)} (hv : ‖v‖ = 1)
    (p0 p1 p2 : List ℚ)
    (hl0 : p0.length = 6) (hl1 : p1.length = 6) (hl2 : p2.length = 6)
    (h0 : ∀ j : Fin 6, ‖⟪T 0 j, v⟫_ℂ‖ ^ 2 = (p0[j.val]'(by omega) : ℝ))
    (h1 : ∀ j : Fin 6, ‖⟪T 1 j, v⟫_ℂ‖ ^ 2 = (p1[j.val]'(by omega) : ℝ))
    (h2 : ∀ j : Fin 6, ‖⟪T 2 j, v⟫_ℂ‖ ^ 2 = (p2[j.val]'(by omega) : ℝ)) :
    wallFeasibility T v =
      (((1 : ℚ) - (6 / 5 : ℚ) *
        (MUB.IsolatedWall.devSqSum p0 + MUB.IsolatedWall.devSqSum p1 +
          MUB.IsolatedWall.devSqSum p2) : ℚ) : ℝ) := by
  have hsum_list : ∀ (b : Fin 3) (ps : List ℚ) (hl : ps.length = 6)
      (hp : ∀ j : Fin 6, ‖⟪T b j, v⟫_ℂ‖ ^ 2 = (ps[j.val]'(by omega) : ℝ)),
      ps.sum = 1 := by
    intro b ps hl hp
    have hreal : (ps.sum : ℝ) = 1 := by
      have hfin : (∑ j : Fin 6, (ps[j.val]'(by omega) : ℝ)) = 1 := by
        simp_rw [← hp]
        rw [sum_prob_eq_norm_sq, hv, one_pow]
      have hlist : (ps.sum : ℝ) = ∑ j : Fin 6, (ps[j.val]'(by omega) : ℝ) := by
        match ps, hl with
        | [x0, x1, x2, x3, x4, x5], _ =>
          simp [Fin.sum_univ_six]
          ring
      rw [hlist, hfin]
    exact_mod_cast hreal
  have hs0 := hsum_list 0 p0 hl0 h0
  have hs1 := hsum_list 1 p1 hl1 h1
  have hs2 := hsum_list 2 p2 hl2 h2
  have hrat := MUB.IsolatedWall.feasibility_eq_wall_of_agreement p0 p1 p2 hl0 hl1 hl2 hs0 hs1 hs2
  have hsq_list : ∀ (b : Fin 3) (ps : List ℚ) (hl : ps.length = 6)
      (hp : ∀ j : Fin 6, ‖⟪T b j, v⟫_ℂ‖ ^ 2 = (ps[j.val]'(by omega) : ℝ)),
      (∑ j : Fin 6, (‖⟪T b j, v⟫_ℂ‖ ^ 2) ^ 2) = (MUB.IsolatedWall.sqSum ps : ℝ) := by
    intro b ps hl hp
    simp_rw [hp]
    match ps, hl with
    | [x0, x1, x2, x3, x4, x5], _ =>
      simp [MUB.IsolatedWall.sqSum, Fin.sum_univ_six]
      ring
  rw [hrat, pure_state_wall_score_eq T hv, twoCopyAgreement, Fin.sum_univ_three,
    hsq_list 0 p0 hl0 h0, hsq_list 1 p1 hl1 h1, hsq_list 2 p2 hl2 h2]
  push_cast
  ring

end PureStateIdentities

-- ============================================================================
-- Section 3: Exact Attainment Witness `v₀ ∈ EuclideanSpace ℂ (Fin 6)`
-- ============================================================================

section Attainment

private noncomputable def z24_0 : ℂ := 1
private noncomputable def z24_2 : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩
private noncomputable def z24_4 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private noncomputable def z24_6 : ℂ := Complex.I

private noncomputable def w0Entry : Fin 6 → ℂ
  | 0 => z24_0 - z24_4 - z24_6
  | 1 => z24_0 - z24_4 - z24_6
  | 2 => z24_2 + z24_4
  | 3 => -z24_4
  | 4 => -z24_4
  | 5 => z24_0

private noncomputable def w1Entry : Fin 6 → ℂ
  | 0 => z24_4 - z24_6
  | 1 => z24_0 - z24_2 - z24_4 + z24_6
  | 2 => z24_0 - z24_2 - z24_4 + z24_6
  | 3 => -z24_0 + z24_4
  | 4 => z24_0
  | 5 => z24_0

private noncomputable def w2Entry : Fin 6 → ℂ
  | 0 => z24_2 + z24_4
  | 1 => -z24_0 - z24_2 + z24_6
  | 2 => z24_2 + z24_4
  | 3 => z24_0
  | 4 => -z24_0 + z24_4
  | 5 => z24_0

/-- Unnormalized joint `(U, g)`-eigenvectors `w₀, w₁, w₂` in `1/2 · ℤ[√3, i]`. -/
noncomputable def w0Vec : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 w0Entry
noncomputable def w1Vec : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 w1Entry
noncomputable def w2Vec : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 w2Entry

noncomputable def N0Val : ℝ := 9 + 3 * Real.sqrt 3
noncomputable def N1Val : ℝ := 9 - 3 * Real.sqrt 3
noncomputable def N2Val : ℝ := 9 + 3 * Real.sqrt 3

lemma N0Val_pos : 0 < N0Val := by
  have h : 0 < Real.sqrt 3 := by positivity
  unfold N0Val; linarith

lemma N1Val_pos : 0 < N1Val := by
  have hlt : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold N1Val; linarith

lemma N2Val_pos : 0 < N2Val := N0Val_pos

private lemma w0_inner_w0 : ⟪w0Vec, w0Vec⟫_ℂ = (N0Val : ℂ) := by
  rw [w0Vec, EuclideanSpace.inner_toLp_toLp]
  apply Complex.ext <;>
  · simp [dotProduct, Fin.sum_univ_six, w0Entry, z24_0, z24_2, z24_4, z24_6, N0Val]
    ring_nf
    try simp only [sqrt3_sq]
    try ring

private lemma w1_inner_w1 : ⟪w1Vec, w1Vec⟫_ℂ = (N1Val : ℂ) := by
  rw [w1Vec, EuclideanSpace.inner_toLp_toLp]
  apply Complex.ext <;>
  · simp [dotProduct, Fin.sum_univ_six, w1Entry, z24_0, z24_2, z24_4, z24_6, N1Val]
    ring_nf
    try simp only [sqrt3_sq]
    try ring

private lemma w2_inner_w2 : ⟪w2Vec, w2Vec⟫_ℂ = (N2Val : ℂ) := by
  rw [w2Vec, EuclideanSpace.inner_toLp_toLp]
  apply Complex.ext <;>
  · simp [dotProduct, Fin.sum_univ_six, w2Entry, z24_0, z24_2, z24_4, z24_6, N2Val]
    ring_nf
    try simp only [sqrt3_sq]
    try ring

private lemma w0_inner_w1 : ⟪w0Vec, w1Vec⟫_ℂ = 0 := by
  rw [w0Vec, w1Vec, EuclideanSpace.inner_toLp_toLp]
  apply Complex.ext <;>
  · simp [dotProduct, Fin.sum_univ_six, w0Entry, w1Entry, z24_0, z24_2, z24_4, z24_6]
    ring_nf
    try simp only [sqrt3_sq]
    try norm_num

private lemma w0_inner_w2 : ⟪w0Vec, w2Vec⟫_ℂ = 0 := by
  rw [w0Vec, w2Vec, EuclideanSpace.inner_toLp_toLp]
  apply Complex.ext <;>
  · simp [dotProduct, Fin.sum_univ_six, w0Entry, w2Entry, z24_0, z24_2, z24_4, z24_6]
    ring_nf
    try simp only [sqrt3_sq]
    try norm_num

private lemma w1_inner_w2 : ⟪w1Vec, w2Vec⟫_ℂ = 0 := by
  rw [w1Vec, w2Vec, EuclideanSpace.inner_toLp_toLp]
  apply Complex.ext <;>
  · simp [dotProduct, Fin.sum_univ_six, w1Entry, w2Entry, z24_0, z24_2, z24_4, z24_6]
    ring_nf
    try simp only [sqrt3_sq]
    try norm_num

/-- Exact spectral weights `n_a, n_b, n_c` in `ℚ(√6, √5)`. -/
noncomputable def naVal : ℝ := (13 - 2 * Real.sqrt 6 + (2 * Real.sqrt 6 - 3) * Real.sqrt 5) / 40
noncomputable def nbVal : ℝ := (13 - 2 * Real.sqrt 6 - (2 * Real.sqrt 6 - 3) * Real.sqrt 5) / 40
noncomputable def ncVal : ℝ := (7 + 2 * Real.sqrt 6) / 20

lemma na_add_nb_add_nc : naVal + nbVal + ncVal = 1 := by
  unfold naVal nbVal ncVal
  ring

lemma ncVal_pos : 0 < ncVal := by
  have h6 : 0 < Real.sqrt 6 := by positivity
  unfold ncVal; linarith

lemma na_mul_nb : naVal * nbVal = ((1 + Real.sqrt 6) / 20) ^ 2 := by
  unfold naVal nbVal
  ring_nf
  rw [sqrt5_sq, sqrt6_sq]
  ring

lemma na_add_nb_pos : 0 < naVal + nbVal := by
  have h6 : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold naVal nbVal; linarith

lemma na_mul_nb_pos : 0 < naVal * nbVal := by
  rw [na_mul_nb]
  positivity

lemma naVal_pos : 0 < naVal := by
  have hprod := na_mul_nb_pos
  have hsum := na_add_nb_pos
  nlinarith

lemma nbVal_pos : 0 < nbVal := by
  have hprod := na_mul_nb_pos
  have hsum := na_add_nb_pos
  nlinarith

lemma sqrt_na_nb_eq : Real.sqrt naVal * Real.sqrt nbVal = (1 + Real.sqrt 6) / 20 := by
  rw [← Real.sqrt_mul naVal_pos.le, na_mul_nb, Real.sqrt_sq (by positivity)]

lemma sqrt_na_nc_eq :
    Real.sqrt naVal * Real.sqrt ncVal =
      (-Real.sqrt 2 + 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40 := by
  rw [← Real.sqrt_mul naVal_pos.le]
  refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg naVal_pos.le ncVal_pos.le) ?_).mpr ?_
  · have h32 : Real.sqrt 2 < 3 * Real.sqrt 3 := by
      have : (Real.sqrt 2) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by nlinarith [sqrt2_sq, sqrt3_sq]
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    have hpos : 0 < (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5 := by positivity
    linarith
  · unfold naVal ncVal
    simp only [sqrt6_eq_mul]
    ring_nf
    simp only [sqrt2_sq, sqrt3_sq, sqrt5_sq]
    ring_nf

lemma sqrt_nb_nc_eq :
    Real.sqrt nbVal * Real.sqrt ncVal =
      (Real.sqrt 2 - 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40 := by
  rw [← Real.sqrt_mul nbVal_pos.le]
  refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg nbVal_pos.le ncVal_pos.le) ?_).mpr ?_
  · have hlt : 3 * Real.sqrt 3 < 3 * Real.sqrt 2 * Real.sqrt 5 := by
      have hsq : (3 * Real.sqrt 3) ^ 2 < (3 * Real.sqrt 2 * Real.sqrt 5) ^ 2 := by
        ring_nf
        rw [sqrt2_sq, sqrt3_sq, sqrt5_sq]
        norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 5,
        mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 5)]
    have h2 : 0 < Real.sqrt 2 := by positivity
    have h35 : 0 < Real.sqrt 3 * Real.sqrt 5 := by positivity
    linarith
  · unfold nbVal ncVal
    simp only [sqrt6_eq_mul]
    ring_nf
    simp only [sqrt2_sq, sqrt3_sq, sqrt5_sq]
    ring_nf

lemma sqrt_N0_N1_eq : Real.sqrt N0Val * Real.sqrt N1Val = 3 * Real.sqrt 6 := by
  rw [← Real.sqrt_mul N0Val_pos.le]
  refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg N0Val_pos.le N1Val_pos.le) (by positivity)).mpr ?_
  unfold N0Val N1Val
  ring_nf
  rw [sqrt3_sq, sqrt6_sq]
  norm_num

/-- Complex coefficients `λ₀, λ₁, λ₂` forming the extremal pure state `v₀ = ∑ λ_k w_k`. -/
noncomputable def lambda0 : ℂ :=
  ((Real.sqrt (nbVal / N0Val) : ℝ) : ℂ) * star z24_4

noncomputable def lambda1 : ℂ :=
  ((Real.sqrt (ncVal / N1Val) : ℝ) : ℂ) * z24_4

noncomputable def lambda2 : ℂ :=
  ((Real.sqrt (naVal / N2Val) : ℝ) : ℂ)

/-- Explicit attaining pure unit state `v₀ ∈ EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def v0 : EuclideanSpace ℂ (Fin 6) :=
  lambda0 • w0Vec + lambda1 • w1Vec + lambda2 • w2Vec

private lemma z24_4_mul_star : z24_4 * star z24_4 = 1 := by
  apply Complex.ext <;>
  · simp [z24_4]
    ring_nf
    try simp only [sqrt3_sq]
    try norm_num

private lemma star_z24_4_mul : star z24_4 * z24_4 = 1 := by
  rw [mul_comm]
  exact z24_4_mul_star

lemma v0_norm_one : ‖v0‖ = 1 := by
  have hsq : ‖v0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) v0]
    have hinn : ⟪v0, v0⟫_ℂ =
        star lambda0 * lambda0 * ⟪w0Vec, w0Vec⟫_ℂ +
        star lambda1 * lambda1 * ⟪w1Vec, w1Vec⟫_ℂ +
        star lambda2 * lambda2 * ⟪w2Vec, w2Vec⟫_ℂ := by
      simp only [v0, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
      have h10 : ⟪w1Vec, w0Vec⟫_ℂ = 0 := by rw [← inner_conj_symm, w0_inner_w1, map_zero]
      have h20 : ⟪w2Vec, w0Vec⟫_ℂ = 0 := by rw [← inner_conj_symm, w0_inner_w2, map_zero]
      have h21 : ⟪w2Vec, w1Vec⟫_ℂ = 0 := by rw [← inner_conj_symm, w1_inner_w2, map_zero]
      simp only [w0_inner_w1, w0_inner_w2, w1_inner_w2, h10, h20, h21, mul_zero, add_zero, zero_add]
      simp only [starRingEnd_apply]
      ring
    have hl0 : star lambda0 * lambda0 = (nbVal : ℂ) / (N0Val : ℂ) := by
      have hre : (Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ) =
          (nbVal : ℂ) / (N0Val : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg nbVal_pos.le N0Val_pos.le),
          Complex.ofReal_div]
      simp only [lambda0, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      calc (z24_4 * (Real.sqrt (nbVal / N0Val) : ℂ)) * ((Real.sqrt (nbVal / N0Val) : ℂ) * star z24_4)
          = (z24_4 * star z24_4) * ((Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ)) := by ring
        _ = (nbVal : ℂ) / (N0Val : ℂ) := by rw [z24_4_mul_star, hre, one_mul]
    have hl1 : star lambda1 * lambda1 = (ncVal : ℂ) / (N1Val : ℂ) := by
      have hre : (Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ) =
          (ncVal : ℂ) / (N1Val : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg ncVal_pos.le N1Val_pos.le),
          Complex.ofReal_div]
      simp only [lambda1, star_mul, Complex.star_def, Complex.conj_ofReal]
      calc (star z24_4 * (Real.sqrt (ncVal / N1Val) : ℂ)) * ((Real.sqrt (ncVal / N1Val) : ℂ) * z24_4)
          = (star z24_4 * z24_4) * ((Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ)) := by ring
        _ = (ncVal : ℂ) / (N1Val : ℂ) := by rw [star_z24_4_mul, hre, one_mul]
    have hl2 : star lambda2 * lambda2 = (naVal : ℂ) / (N2Val : ℂ) := by
      simp only [lambda2, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg naVal_pos.le N2Val_pos.le),
        Complex.ofReal_div]
    rw [hinn, hl0, hl1, hl2, w0_inner_w0, w1_inner_w1, w2_inner_w2]
    have hN0 : (N0Val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr N0Val_pos.ne'
    have hN1 : (N1Val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr N1Val_pos.ne'
    have hN2 : (N2Val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr N2Val_pos.ne'
    have hcalc : (nbVal / N0Val : ℂ) * (N0Val : ℂ) + (ncVal / N1Val : ℂ) * (N1Val : ℂ) +
        (naVal / N2Val : ℂ) * (N2Val : ℂ) = ((naVal + nbVal + ncVal : ℝ) : ℂ) := by
      push_cast
      field_simp [hN0, hN1, hN2]
      ring
    rw [hcalc, na_add_nb_add_nc]
    simp
  nlinarith [norm_nonneg v0]

/-- Exact overlap values `a, b, c` of the attaining pure state `v₀`. -/
noncomputable def overlapA : ℝ := (21 + 6 * Real.sqrt 2 - 3 * Real.sqrt 3 + Real.sqrt 6) / 120
noncomputable def overlapB : ℝ := (21 - 6 * Real.sqrt 2 + 3 * Real.sqrt 3 + Real.sqrt 6) / 120
noncomputable def overlapC : ℝ := (9 - Real.sqrt 6) / 60

private noncomputable def lamVec : Fin 3 → ℂ
  | 0 => lambda0
  | 1 => lambda1
  | 2 => lambda2

private noncomputable def wVec : Fin 3 → EuclideanSpace ℂ (Fin 6)
  | 0 => w0Vec
  | 1 => w1Vec
  | 2 => w2Vec

private noncomputable def lamPair (k l : Fin 3) : ℂ :=
  match k, l with
  | 0, 0 => ((nbVal / N0Val : ℝ) : ℂ)
  | 1, 1 => ((ncVal / N1Val : ℝ) : ℂ)
  | 2, 2 => ((naVal / N2Val : ℝ) : ℂ)
  | 0, 1 => ((((Real.sqrt 2 - 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
      (Real.sqrt 6 / 18) : ℝ) : ℂ) * (z24_4 * z24_4)
  | 1, 0 => star (((((Real.sqrt 2 - 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
      (Real.sqrt 6 / 18) : ℝ) : ℂ) * (z24_4 * z24_4))
  | 0, 2 => ((((1 + Real.sqrt 6) / 20 / N0Val : ℝ) : ℂ)) * z24_4
  | 2, 0 => star (((((1 + Real.sqrt 6) / 20 / N0Val : ℝ) : ℂ)) * z24_4)
  | 1, 2 => (((((-Real.sqrt 2 + 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
      (Real.sqrt 6 / 18) : ℝ) : ℂ) * star z24_4)
  | 2, 1 => star (((((-Real.sqrt 2 + 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
      (Real.sqrt 6 / 18) : ℝ) : ℂ) * star z24_4)

private lemma lamPair_eq (k l : Fin 3) :
    star (lamVec k) * lamVec l = lamPair k l := by
  have h_inv_n01 : (Real.sqrt N0Val)⁻¹ * (Real.sqrt N1Val)⁻¹ = Real.sqrt 6 / 18 := by
    have h0 : Real.sqrt N0Val ≠ 0 := (Real.sqrt_pos.mpr N0Val_pos).ne'
    have h1 : Real.sqrt N1Val ≠ 0 := (Real.sqrt_pos.mpr N1Val_pos).ne'
    rw [← mul_inv, sqrt_N0_N1_eq]
    field_simp
    nlinarith [sqrt6_mul_self]
  have h_inv_n02 : (Real.sqrt N0Val)⁻¹ * (Real.sqrt N2Val)⁻¹ = N0Val⁻¹ := by
    rw [show N2Val = N0Val from rfl, ← mul_inv, Real.mul_self_sqrt N0Val_pos.le]
  have hbc : Real.sqrt (nbVal / N0Val) * Real.sqrt (ncVal / N1Val) =
      ((Real.sqrt 2 - 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
        (Real.sqrt 6 / 18) := by
    rw [Real.sqrt_div nbVal_pos.le, Real.sqrt_div ncVal_pos.le]
    calc (Real.sqrt nbVal / Real.sqrt N0Val) * (Real.sqrt ncVal / Real.sqrt N1Val)
        = (Real.sqrt nbVal * Real.sqrt ncVal) * ((Real.sqrt N0Val)⁻¹ * (Real.sqrt N1Val)⁻¹) := by
            simp [div_eq_mul_inv]; ring
      _ = _ := by rw [sqrt_nb_nc_eq, h_inv_n01]
  have hab : Real.sqrt (nbVal / N0Val) * Real.sqrt (naVal / N2Val) =
      (1 + Real.sqrt 6) / 20 / N0Val := by
    rw [Real.sqrt_div nbVal_pos.le, Real.sqrt_div naVal_pos.le]
    calc (Real.sqrt nbVal / Real.sqrt N0Val) * (Real.sqrt naVal / Real.sqrt N2Val)
        = (Real.sqrt naVal * Real.sqrt nbVal) * ((Real.sqrt N0Val)⁻¹ * (Real.sqrt N2Val)⁻¹) := by
            simp [div_eq_mul_inv]; ring
      _ = _ := by rw [sqrt_na_nb_eq, h_inv_n02]; ring
  have hac : Real.sqrt (ncVal / N1Val) * Real.sqrt (naVal / N2Val) =
      ((-Real.sqrt 2 + 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
        (Real.sqrt 6 / 18) := by
    rw [Real.sqrt_div ncVal_pos.le, Real.sqrt_div naVal_pos.le]
    calc (Real.sqrt ncVal / Real.sqrt N1Val) * (Real.sqrt naVal / Real.sqrt N2Val)
        = (Real.sqrt naVal * Real.sqrt ncVal) * ((Real.sqrt N0Val)⁻¹ * (Real.sqrt N1Val)⁻¹) := by
            rw [show N2Val = N0Val from rfl]; simp [div_eq_mul_inv]; ring
      _ = _ := by rw [sqrt_na_nc_eq, h_inv_n01]
  fin_cases k <;> fin_cases l <;> dsimp [lamVec, lamPair]
  · have hre : (Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ) =
        ((nbVal / N0Val : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (div_nonneg nbVal_pos.le N0Val_pos.le)
    calc star lambda0 * lambda0
        = (z24_4 * star z24_4) * ((Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ)) := by
            simp only [lambda0, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      _ = ((nbVal / N0Val : ℝ) : ℂ) := by rw [z24_4_mul_star, hre, one_mul]
  · have hc : (Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ) =
        ((((Real.sqrt 2 - 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
          (Real.sqrt 6 / 18) : ℝ) : ℂ) := by
      exact_mod_cast hbc
    calc star lambda0 * lambda1
        = ((Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ)) * (z24_4 * z24_4) := by
            simp only [lambda0, lambda1, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      _ = _ := by rw [hc]
  · have hc : (Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (naVal / N2Val) : ℂ) =
        (((1 + Real.sqrt 6) / 20 / N0Val : ℝ) : ℂ) := by
      exact_mod_cast hab
    calc star lambda0 * lambda2
        = ((Real.sqrt (nbVal / N0Val) : ℂ) * (Real.sqrt (naVal / N2Val) : ℂ)) * z24_4 := by
            simp only [lambda0, lambda2, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      _ = _ := by rw [hc]
  · have hc : (Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ) =
        ((((Real.sqrt 2 - 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
          (Real.sqrt 6 / 18) : ℝ) : ℂ) := by
      exact_mod_cast (by rw [mul_comm]; exact hbc)
    calc star lambda1 * lambda0
        = ((Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ)) *
            (star z24_4 * star z24_4) := by
            simp only [lambda1, lambda0, Complex.star_def, map_mul, Complex.conj_ofReal]; ring
      _ = _ := by
            rw [hc]
            simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
  · have hre : (Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ) =
        ((ncVal / N1Val : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (div_nonneg ncVal_pos.le N1Val_pos.le)
    calc star lambda1 * lambda1
        = (star z24_4 * z24_4) * ((Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ)) := by
            simp only [lambda1, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = ((ncVal / N1Val : ℝ) : ℂ) := by rw [star_z24_4_mul, hre, one_mul]
  · have hc : (Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (naVal / N2Val) : ℂ) =
        ((((-Real.sqrt 2 + 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
          (Real.sqrt 6 / 18) : ℝ) : ℂ) := by
      exact_mod_cast hac
    calc star lambda1 * lambda2
        = ((Real.sqrt (ncVal / N1Val) : ℂ) * (Real.sqrt (naVal / N2Val) : ℂ)) * star z24_4 := by
            simp only [lambda1, lambda2, Complex.star_def, map_mul, Complex.conj_ofReal]; ring
      _ = _ := by rw [hc]; simp only [Complex.star_def]
  · have hc : (Real.sqrt (naVal / N2Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ) =
        (((1 + Real.sqrt 6) / 20 / N0Val : ℝ) : ℂ) := by
      exact_mod_cast (by rw [mul_comm]; exact hab)
    calc star lambda2 * lambda0
        = ((Real.sqrt (naVal / N2Val) : ℂ) * (Real.sqrt (nbVal / N0Val) : ℂ)) * star z24_4 := by
            simp only [lambda2, lambda0, Complex.star_def, Complex.conj_ofReal]; ring
      _ = _ := by
            rw [hc]
            simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
  · have hc : (Real.sqrt (naVal / N2Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ) =
        ((((-Real.sqrt 2 + 3 * Real.sqrt 3 + (3 * Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5) / 40) *
          (Real.sqrt 6 / 18) : ℝ) : ℂ) := by
      exact_mod_cast (by rw [mul_comm]; exact hac)
    calc star lambda2 * lambda1
        = ((Real.sqrt (naVal / N2Val) : ℂ) * (Real.sqrt (ncVal / N1Val) : ℂ)) * z24_4 := by
            simp only [lambda2, lambda1, Complex.star_def, Complex.conj_ofReal]; ring
      _ = _ := by
            rw [hc]
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  · simp only [lambda2, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt (div_nonneg naVal_pos.le N2Val_pos.le)

private lemma norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma norm_sq_inner_v0_eq (b : Fin 3) (m : Fin 6) :
    ‖⟪T0 b m, v0⟫_ℂ‖ ^ 2 =
      (∑ k : Fin 3, ∑ l : Fin 3,
        lamPair k l * (star ⟪T0 b m, wVec k⟫_ℂ * ⟪T0 b m, wVec l⟫_ℂ)).re := by
  have h1 : ⟪T0 b m, v0⟫_ℂ =
      lamVec 0 * ⟪T0 b m, wVec 0⟫_ℂ +
      lamVec 1 * ⟪T0 b m, wVec 1⟫_ℂ +
      lamVec 2 * ⟪T0 b m, wVec 2⟫_ℂ := by
    simp only [v0, lamVec, wVec, inner_add_right, inner_smul_right]
  rw [norm_sq_complex, h1]
  have hexp :
      star (lamVec 0 * ⟪T0 b m, wVec 0⟫_ℂ + lamVec 1 * ⟪T0 b m, wVec 1⟫_ℂ +
        lamVec 2 * ⟪T0 b m, wVec 2⟫_ℂ) *
      (lamVec 0 * ⟪T0 b m, wVec 0⟫_ℂ + lamVec 1 * ⟪T0 b m, wVec 1⟫_ℂ +
        lamVec 2 * ⟪T0 b m, wVec 2⟫_ℂ) =
      ∑ k : Fin 3, ∑ l : Fin 3,
        (star (lamVec k) * lamVec l) * (star ⟪T0 b m, wVec k⟫_ℂ * ⟪T0 b m, wVec l⟫_ℂ) := by
    simp only [Fin.sum_univ_three, star_add, star_mul]
    ring
  rw [hexp]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [lamPair_eq k l]

private noncomputable def expectedProfile (b : Fin 3) (m : Fin 6) : ℝ :=
  match b, m with
  | 0, 0 => overlapC | 0, 1 => overlapB | 0, 2 => overlapB
  | 0, 3 => overlapC | 0, 4 => overlapA | 0, 5 => overlapA
  | 1, 0 => overlapC | 1, 1 => overlapB | 1, 2 => overlapB
  | 1, 3 => overlapC | 1, 4 => overlapA | 1, 5 => overlapA
  | 2, 0 => overlapC | 2, 1 => overlapA | 2, 2 => overlapA
  | 2, 3 => overlapC | 2, 4 => overlapB | 2, 5 => overlapB

private lemma n0_inv_eq : N0Val⁻¹ = (3 - Real.sqrt 3) / 18 := by
  have hpos : N0Val ≠ 0 := N0Val_pos.ne'
  field_simp [hpos]
  unfold N0Val
  nlinarith [sqrt3_mul_self]

private lemma n1_inv_eq : N1Val⁻¹ = (3 + Real.sqrt 3) / 18 := by
  have hpos : N1Val ≠ 0 := N1Val_pos.ne'
  field_simp [hpos]
  unfold N1Val
  nlinarith [sqrt3_mul_self]

private lemma n2_inv_eq : N2Val⁻¹ = (3 - Real.sqrt 3) / 18 := n0_inv_eq

private noncomputable def wEntry : Fin 3 → Fin 6 → ℂ
  | 0 => w0Entry
  | 1 => w1Entry
  | 2 => w2Entry

private lemma t0_b0_inner_wVec (m : Fin 6) (k : Fin 3) :
    ⟪T0 0 m, wVec k⟫_ℂ = wEntry k m := by
  fin_cases k <;> fin_cases m <;>
    simp [T0_apply, t0Vec, t0EntryC, tensorEntry, qubitVec, qutritVec,
      wVec, w0Vec, w1Vec, w2Vec, wEntry, EuclideanSpace.inner_toLp_toLp,
      dotProduct, Fin.sum_univ_six]

private noncomputable def t0UnnormEntry (b : Fin 3) (m j : Fin 6) : ℂ :=
  match b with
  | 0 => t0EntryC 0 m j
  | 1 => (if (j.val / 3) * (m.val / 3) = 1 then -1 else 1) *
      omegaC ^ ((j.val % 3) * (m.val % 3))
  | 2 => (if j.val / 3 = 0 then 1 else if m.val / 3 = 0 then Complex.I else -Complex.I) *
      omegaC ^ ((j.val % 3) * (j.val % 3) + (m.val % 3) * (j.val % 3))

private lemma t0EntryC_unnorm (b : Fin 3) (hb : b = 1 ∨ b = 2) (m j : Fin 6) :
    t0EntryC b m j = (invSqrt2C * invSqrt3C) * t0UnnormEntry b m j := by
  rcases hb with rfl | rfl <;>
    simp [t0EntryC, tensorEntry, qubitVec, qutritVec, t0UnnormEntry, Fin.ext_iff] <;>
    split_ifs <;>
    ring

private lemma t0_unnorm_inner_wVec (b : Fin 3) (hb : b = 1 ∨ b = 2) (m : Fin 6) (k : Fin 3) :
    ⟪T0 b m, wVec k⟫_ℂ =
      (invSqrt2C * invSqrt3C) * (∑ j : Fin 6, wEntry k j * star (t0UnnormEntry b m j)) := by
  have hstar : star (invSqrt2C * invSqrt3C) = invSqrt2C * invSqrt3C := by
    simp [invSqrt2C, invSqrt3C]
  have hw : wVec k = WithLp.toLp 2 (wEntry k) := by
    fin_cases k <;> rfl
  rw [T0_apply, t0Vec, hw, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [t0EntryC_unnorm b hb m j, star_mul, hstar]
  ring

private noncomputable def t0UnnormDot (b : Fin 3) (m : Fin 6) (k : Fin 3) : ℂ :=
  ∑ j : Fin 6, wEntry k j * star (t0UnnormEntry b m j)

private noncomputable def lam00Val : ℝ :=
  (39 - 6 * Real.sqrt 2 * Real.sqrt 3 - 6 * Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 +
    9 * Real.sqrt 5 - 13 * Real.sqrt 3 + 6 * Real.sqrt 2 + 6 * Real.sqrt 2 * Real.sqrt 5 -
    3 * Real.sqrt 3 * Real.sqrt 5) / 720

private noncomputable def lam11Val : ℝ :=
  (21 + 6 * Real.sqrt 2 * Real.sqrt 3 + 7 * Real.sqrt 3 + 6 * Real.sqrt 2) / 360

private noncomputable def lam22Val : ℝ :=
  (39 - 6 * Real.sqrt 2 * Real.sqrt 3 + 6 * Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 -
    9 * Real.sqrt 5 - 13 * Real.sqrt 3 + 6 * Real.sqrt 2 - 6 * Real.sqrt 2 * Real.sqrt 5 +
    3 * Real.sqrt 3 * Real.sqrt 5) / 720

private noncomputable def lam01Re : ℝ :=
  (-2 * Real.sqrt 3 + 9 * Real.sqrt 2 - 6 * Real.sqrt 3 * Real.sqrt 5 -
    3 * Real.sqrt 2 * Real.sqrt 5) / 1440

private noncomputable def lam01Im : ℝ :=
  (6 - 9 * Real.sqrt 2 * Real.sqrt 3 + 18 * Real.sqrt 5 +
    3 * Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5) / 1440

private noncomputable def lam02Re : ℝ :=
  (3 + 3 * Real.sqrt 2 * Real.sqrt 3 - Real.sqrt 3 - 3 * Real.sqrt 2) / 720

private noncomputable def lam02Im : ℝ :=
  (3 * Real.sqrt 3 + 9 * Real.sqrt 2 - 3 - 3 * Real.sqrt 2 * Real.sqrt 3) / 720

private noncomputable def lam12Re : ℝ :=
  (-2 * Real.sqrt 3 + 9 * Real.sqrt 2 + 6 * Real.sqrt 3 * Real.sqrt 5 +
    3 * Real.sqrt 2 * Real.sqrt 5) / 1440

private noncomputable def lam12Im : ℝ :=
  (6 - 9 * Real.sqrt 2 * Real.sqrt 3 - 18 * Real.sqrt 5 -
    3 * Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5) / 1440

private lemma lamPair00_re_eq : (lamPair 0 0).re = lam00Val := by
  simp only [lamPair, nbVal, Complex.ofReal_re, div_eq_mul_inv, n0_inv_eq, sqrt6_eq_mul, lam00Val]
  ring_nf
  simp only [sqrt3_sq]
  ring

private lemma lamPair00_im_eq : (lamPair 0 0).im = 0 := by
  simp [lamPair]

private lemma lamPair11_re_eq : (lamPair 1 1).re = lam11Val := by
  simp only [lamPair, ncVal, Complex.ofReal_re, div_eq_mul_inv, n1_inv_eq, sqrt6_eq_mul, lam11Val]
  ring_nf
  simp only [sqrt3_sq]
  ring

private lemma lamPair11_im_eq : (lamPair 1 1).im = 0 := by
  simp [lamPair]

private lemma lamPair22_re_eq : (lamPair 2 2).re = lam22Val := by
  simp only [lamPair, naVal, Complex.ofReal_re, div_eq_mul_inv, n2_inv_eq, sqrt6_eq_mul, lam22Val]
  ring_nf
  simp only [sqrt3_sq]
  ring

private lemma lamPair22_im_eq : (lamPair 2 2).im = 0 := by
  simp [lamPair]

private lemma lamPair01_re_eq : (lamPair 0 1).re = lam01Re := by
  simp only [lamPair, z24_4, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sqrt6_eq_mul, lam01Re]
  ring_nf
  simp only [sqrt2_sq, sqrt3_sq, sqrt3_pow3, sqrt3_pow4]
  ring

private lemma lamPair01_im_eq : (lamPair 0 1).im = lam01Im := by
  simp only [lamPair, z24_4, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sqrt6_eq_mul, lam01Im]
  ring_nf
  simp only [sqrt2_sq, sqrt3_sq, sqrt3_pow3]
  ring

private lemma lamPair02_re_eq : (lamPair 0 2).re = lam02Re := by
  simp only [lamPair, z24_4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    div_eq_mul_inv, n0_inv_eq, sqrt6_eq_mul, lam02Re]
  ring_nf
  simp only [sqrt3_sq]
  ring

private lemma lamPair02_im_eq : (lamPair 0 2).im = lam02Im := by
  simp only [lamPair, z24_4, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    div_eq_mul_inv, n0_inv_eq, sqrt6_eq_mul, lam02Im]
  ring_nf
  simp only [sqrt3_sq, sqrt3_pow3]
  ring

private lemma lamPair12_re_eq : (lamPair 1 2).re = lam12Re := by
  simp only [lamPair, z24_4, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, sqrt6_eq_mul, lam12Re]
  ring_nf
  simp only [sqrt2_sq, sqrt3_sq]
  ring

private lemma lamPair12_im_eq : (lamPair 1 2).im = lam12Im := by
  simp only [lamPair, z24_4, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, sqrt6_eq_mul, lam12Im]
  ring_nf
  simp only [sqrt2_sq, sqrt3_sq, sqrt3_pow3]
  ring

private lemma re_lamPair_mul (k l : Fin 3) (z0 z1 : ℂ) :
    (lamPair k l * (star z0 * z1)).re =
      (lamPair k l).re * (z0.re * z1.re + z0.im * z1.im) -
      (lamPair k l).im * (z0.re * z1.im - z0.im * z1.re) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_lamPair_conj_symm (a b : Fin 3) (hconj : lamPair b a = star (lamPair a b))
    (z0 z1 : ℂ) :
    (lamPair a b * (star z0 * z1) + lamPair b a * (star z1 * z0)).re =
      2 * (lamPair a b * (star z0 * z1)).re := by
  rw [hconj]
  have h1 : lamPair a b * (star z0 * z1) + star (lamPair a b) * (star z1 * z0) =
      (lamPair a b * (star z0 * z1)) + star (lamPair a b * (star z0 * z1)) := by
    simp only [star_mul, star_star]
    ring
  rw [h1, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private lemma norm_sq_inner_v0_herm (b : Fin 3) (m : Fin 6) :
    ‖⟪T0 b m, v0⟫_ℂ‖ ^ 2 =
      lam00Val * ((⟪T0 b m, wVec 0⟫_ℂ).re ^ 2 + (⟪T0 b m, wVec 0⟫_ℂ).im ^ 2) +
      lam11Val * ((⟪T0 b m, wVec 1⟫_ℂ).re ^ 2 + (⟪T0 b m, wVec 1⟫_ℂ).im ^ 2) +
      lam22Val * ((⟪T0 b m, wVec 2⟫_ℂ).re ^ 2 + (⟪T0 b m, wVec 2⟫_ℂ).im ^ 2) +
      2 * (lam01Re * ((⟪T0 b m, wVec 0⟫_ℂ).re * (⟪T0 b m, wVec 1⟫_ℂ).re +
          (⟪T0 b m, wVec 0⟫_ℂ).im * (⟪T0 b m, wVec 1⟫_ℂ).im) -
        lam01Im * ((⟪T0 b m, wVec 0⟫_ℂ).re * (⟪T0 b m, wVec 1⟫_ℂ).im -
          (⟪T0 b m, wVec 0⟫_ℂ).im * (⟪T0 b m, wVec 1⟫_ℂ).re)) +
      2 * (lam02Re * ((⟪T0 b m, wVec 0⟫_ℂ).re * (⟪T0 b m, wVec 2⟫_ℂ).re +
          (⟪T0 b m, wVec 0⟫_ℂ).im * (⟪T0 b m, wVec 2⟫_ℂ).im) -
        lam02Im * ((⟪T0 b m, wVec 0⟫_ℂ).re * (⟪T0 b m, wVec 2⟫_ℂ).im -
          (⟪T0 b m, wVec 0⟫_ℂ).im * (⟪T0 b m, wVec 2⟫_ℂ).re)) +
      2 * (lam12Re * ((⟪T0 b m, wVec 1⟫_ℂ).re * (⟪T0 b m, wVec 2⟫_ℂ).re +
          (⟪T0 b m, wVec 1⟫_ℂ).im * (⟪T0 b m, wVec 2⟫_ℂ).im) -
        lam12Im * ((⟪T0 b m, wVec 1⟫_ℂ).re * (⟪T0 b m, wVec 2⟫_ℂ).im -
          (⟪T0 b m, wVec 1⟫_ℂ).im * (⟪T0 b m, wVec 2⟫_ℂ).re)) := by
  rw [norm_sq_inner_v0_eq]
  simp only [Fin.sum_univ_three]
  have h10 : lamPair 1 0 = star (lamPair 0 1) := rfl
  have h20 : lamPair 2 0 = star (lamPair 0 2) := rfl
  have h21 : lamPair 2 1 = star (lamPair 1 2) := rfl
  have hre :
      (lamPair 0 0 * (star ⟪T0 b m, wVec 0⟫_ℂ * ⟪T0 b m, wVec 0⟫_ℂ) +
       lamPair 0 1 * (star ⟪T0 b m, wVec 0⟫_ℂ * ⟪T0 b m, wVec 1⟫_ℂ) +
       lamPair 0 2 * (star ⟪T0 b m, wVec 0⟫_ℂ * ⟪T0 b m, wVec 2⟫_ℂ) +
       (lamPair 1 0 * (star ⟪T0 b m, wVec 1⟫_ℂ * ⟪T0 b m, wVec 0⟫_ℂ) +
        lamPair 1 1 * (star ⟪T0 b m, wVec 1⟫_ℂ * ⟪T0 b m, wVec 1⟫_ℂ) +
        lamPair 1 2 * (star ⟪T0 b m, wVec 1⟫_ℂ * ⟪T0 b m, wVec 2⟫_ℂ)) +
       (lamPair 2 0 * (star ⟪T0 b m, wVec 2⟫_ℂ * ⟪T0 b m, wVec 0⟫_ℂ) +
        lamPair 2 1 * (star ⟪T0 b m, wVec 2⟫_ℂ * ⟪T0 b m, wVec 1⟫_ℂ) +
        lamPair 2 2 * (star ⟪T0 b m, wVec 2⟫_ℂ * ⟪T0 b m, wVec 2⟫_ℂ))).re =
      (lamPair 0 0 * (star ⟪T0 b m, wVec 0⟫_ℂ * ⟪T0 b m, wVec 0⟫_ℂ)).re +
      (lamPair 1 1 * (star ⟪T0 b m, wVec 1⟫_ℂ * ⟪T0 b m, wVec 1⟫_ℂ)).re +
      (lamPair 2 2 * (star ⟪T0 b m, wVec 2⟫_ℂ * ⟪T0 b m, wVec 2⟫_ℂ)).re +
      (lamPair 0 1 * (star ⟪T0 b m, wVec 0⟫_ℂ * ⟪T0 b m, wVec 1⟫_ℂ) +
       lamPair 1 0 * (star ⟪T0 b m, wVec 1⟫_ℂ * ⟪T0 b m, wVec 0⟫_ℂ)).re +
      (lamPair 0 2 * (star ⟪T0 b m, wVec 0⟫_ℂ * ⟪T0 b m, wVec 2⟫_ℂ) +
       lamPair 2 0 * (star ⟪T0 b m, wVec 2⟫_ℂ * ⟪T0 b m, wVec 0⟫_ℂ)).re +
      (lamPair 1 2 * (star ⟪T0 b m, wVec 1⟫_ℂ * ⟪T0 b m, wVec 2⟫_ℂ) +
       lamPair 2 1 * (star ⟪T0 b m, wVec 2⟫_ℂ * ⟪T0 b m, wVec 1⟫_ℂ)).re := by
    simp only [Complex.add_re]
    ring
  rw [hre,
    re_lamPair_conj_symm 0 1 h10,
    re_lamPair_conj_symm 0 2 h20,
    re_lamPair_conj_symm 1 2 h21,
    re_lamPair_mul 0 0, re_lamPair_mul 1 1, re_lamPair_mul 2 2,
    re_lamPair_mul 0 1, re_lamPair_mul 0 2, re_lamPair_mul 1 2,
    lamPair00_re_eq, lamPair00_im_eq, lamPair11_re_eq, lamPair11_im_eq,
    lamPair22_re_eq, lamPair22_im_eq, lamPair01_re_eq, lamPair01_im_eq,
    lamPair02_re_eq, lamPair02_im_eq, lamPair12_re_eq, lamPair12_im_eq]
  ring

private lemma norm_sq_inner_v0_herm_scaled (b : Fin 3) (hb : b = 1 ∨ b = 2) (m : Fin 6) :
    ‖⟪T0 b m, v0⟫_ℂ‖ ^ 2 = (1 / 6 : ℝ) *
      (lam00Val * ((t0UnnormDot b m 0).re ^ 2 + (t0UnnormDot b m 0).im ^ 2) +
       lam11Val * ((t0UnnormDot b m 1).re ^ 2 + (t0UnnormDot b m 1).im ^ 2) +
       lam22Val * ((t0UnnormDot b m 2).re ^ 2 + (t0UnnormDot b m 2).im ^ 2) +
       2 * (lam01Re * ((t0UnnormDot b m 0).re * (t0UnnormDot b m 1).re +
           (t0UnnormDot b m 0).im * (t0UnnormDot b m 1).im) -
         lam01Im * ((t0UnnormDot b m 0).re * (t0UnnormDot b m 1).im -
           (t0UnnormDot b m 0).im * (t0UnnormDot b m 1).re)) +
       2 * (lam02Re * ((t0UnnormDot b m 0).re * (t0UnnormDot b m 2).re +
           (t0UnnormDot b m 0).im * (t0UnnormDot b m 2).im) -
         lam02Im * ((t0UnnormDot b m 0).re * (t0UnnormDot b m 2).im -
           (t0UnnormDot b m 0).im * (t0UnnormDot b m 2).re)) +
       2 * (lam12Re * ((t0UnnormDot b m 1).re * (t0UnnormDot b m 2).re +
           (t0UnnormDot b m 1).im * (t0UnnormDot b m 2).im) -
         lam12Im * ((t0UnnormDot b m 1).re * (t0UnnormDot b m 2).im -
           (t0UnnormDot b m 1).im * (t0UnnormDot b m 2).re))) := by
  rw [norm_sq_inner_v0_herm]
  have hmul : ∀ k : Fin 3,
      (⟪T0 b m, wVec k⟫_ℂ).re = ((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹) * (t0UnnormDot b m k).re ∧
      (⟪T0 b m, wVec k⟫_ℂ).im = ((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹) * (t0UnnormDot b m k).im := by
    intro k
    have hk : ⟪T0 b m, wVec k⟫_ℂ = (((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) * t0UnnormDot b m k := by
      rw [t0_unnorm_inner_wVec b hb m k]
      simp only [t0UnnormDot, invSqrt2C, invSqrt3C, Complex.ofReal_mul]
    rw [hk]
    exact ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩
  rcases hmul 0 with ⟨hr0, hi0⟩
  rcases hmul 1 with ⟨hr1, hi1⟩
  rcases hmul 2 with ⟨hr2, hi2⟩
  rw [hr0, hi0, hr1, hi1, hr2, hi2]
  have hsq : ((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹) ^ 2 = (1 / 6 : ℝ) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, sqrt2_mul_self]; norm_num
    have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
      rw [← mul_inv, sqrt3_mul_self]; norm_num
    calc ((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹) ^ 2
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) := by ring
      _ = 1 / 6 := by rw [h2, h3]; norm_num
  rw [← hsq]
  ring

private lemma t0_attainment_overlaps_b0_lo (m : Fin 6) (hm : m.val < 3) :
    ‖⟪T0 0 m, v0⟫_ℂ‖ ^ 2 = expectedProfile 0 m := by
  rw [norm_sq_inner_v0_herm]
  simp_rw [t0_b0_inner_wVec]
  fin_cases m <;> (dsimp at hm; try omega)
  all_goals
    simp only [expectedProfile, overlapB, overlapC, wEntry, w0Entry, w1Entry, w2Entry,
      z24_0, z24_2, z24_4, z24_6, lam00Val, lam11Val, lam22Val, lam01Re, lam01Im, lam02Re,
      lam02Im, lam12Re, lam12Im]
    try simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.add_im, Complex.sub_im,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num
    ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try simp only [sqrt6_eq_mul]
    try ring

private lemma t0_attainment_overlaps_b0_hi (m : Fin 6) (hm : 3 ≤ m.val) :
    ‖⟪T0 0 m, v0⟫_ℂ‖ ^ 2 = expectedProfile 0 m := by
  rw [norm_sq_inner_v0_herm]
  simp_rw [t0_b0_inner_wVec]
  fin_cases m <;> (dsimp at hm; try omega)
  all_goals
    simp only [expectedProfile, overlapA, overlapC, wEntry, w0Entry, w1Entry, w2Entry,
      z24_0, z24_4, lam00Val, lam11Val, lam22Val, lam01Re, lam01Im, lam02Re,
      lam02Im, lam12Re, lam12Im]
    try simp only [Complex.add_re, Complex.neg_re, Complex.add_im,
      Complex.neg_im, Complex.one_re, Complex.one_im]
    norm_num
    ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try simp only [sqrt6_eq_mul]
    try ring

private lemma t0_attainment_overlaps_b1_lo (m : Fin 6) (hm : m.val < 3) :
    ‖⟪T0 1 m, v0⟫_ℂ‖ ^ 2 = expectedProfile 1 m := by
  rw [norm_sq_inner_v0_herm_scaled 1 (Or.inl rfl) m]
  fin_cases m <;> (dsimp at hm; try omega)
  all_goals
    rw [show (t0UnnormDot _ _ 0).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 0).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    simp only [expectedProfile, overlapB, overlapC, lam00Val, lam11Val, lam22Val,
      lam01Re, lam01Im, lam02Re, lam02Im, lam12Re, lam12Im]
    ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try rw [sqrt3_pow4]
    try simp only [sqrt6_eq_mul]
    try ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try ring

private lemma t0_attainment_overlaps_b1_hi (m : Fin 6) (hm : 3 ≤ m.val) :
    ‖⟪T0 1 m, v0⟫_ℂ‖ ^ 2 = expectedProfile 1 m := by
  rw [norm_sq_inner_v0_herm_scaled 1 (Or.inl rfl) m]
  fin_cases m <;> (dsimp at hm; try omega)
  all_goals
    rw [show (t0UnnormDot _ _ 0).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 0).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    simp only [expectedProfile, overlapA, overlapC, lam00Val, lam11Val, lam22Val,
      lam01Re, lam01Im, lam02Re, lam02Im, lam12Re, lam12Im]
    ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try rw [sqrt3_pow4]
    try simp only [sqrt6_eq_mul]
    try ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try ring

private lemma t0_attainment_overlaps_b2_lo (m : Fin 6) (hm : m.val < 3) :
    ‖⟪T0 2 m, v0⟫_ℂ‖ ^ 2 = expectedProfile 2 m := by
  rw [norm_sq_inner_v0_herm_scaled 2 (Or.inr rfl) m]
  fin_cases m <;> (dsimp at hm; try omega)
  all_goals
    rw [show (t0UnnormDot _ _ 0).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 0).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    simp only [expectedProfile, overlapA, overlapC, lam00Val, lam11Val, lam22Val,
      lam01Re, lam01Im, lam02Re, lam02Im, lam12Re, lam12Im]
    ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try rw [sqrt3_pow4]
    try simp only [sqrt6_eq_mul]
    try ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try ring

private lemma t0_attainment_overlaps_b2_hi (m : Fin 6) (hm : 3 ≤ m.val) :
    ‖⟪T0 2 m, v0⟫_ℂ‖ ^ 2 = expectedProfile 2 m := by
  rw [norm_sq_inner_v0_herm_scaled 2 (Or.inr rfl) m]
  fin_cases m <;> (dsimp at hm; try omega)
  all_goals
    rw [show (t0UnnormDot _ _ 0).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 0).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w0Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 1).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w1Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).re = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    rw [show (t0UnnormDot _ _ 2).im = _ from by
      simp only [t0UnnormDot, Fin.sum_univ_six, wEntry, w2Entry, t0UnnormEntry, omegaC_pow_eq]
      norm_num [omegaPow]
      simp only [z24_0, z24_2, z24_4, z24_6, omegaC, pow_two]
      try simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      try ring_nf
      try simp only [sqrt3_sq]
      try rw [sqrt3_pow3]
      try ring_nf
      try rfl]
    simp only [expectedProfile, overlapB, overlapC, lam00Val, lam11Val, lam22Val,
      lam01Re, lam01Im, lam02Re, lam02Im, lam12Re, lam12Im]
    ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try rw [sqrt3_pow4]
    try simp only [sqrt6_eq_mul]
    try ring_nf
    try simp only [sqrt3_sq]
    try rw [sqrt3_pow3]
    try ring

/-- All 18 measurement probabilities `|⟨T₀ b m, v₀⟩|²` equal the democratic `{a, a, b, b, c, c}`
profile of `isolated_wall.rs`. -/
theorem t0_attainment_overlaps (b : Fin 3) (m : Fin 6) :
    ‖⟪T0 b m, v0⟫_ℂ‖ ^ 2 = expectedProfile b m := by
  fin_cases b
  · by_cases hm : m.val < 3
    · exact t0_attainment_overlaps_b0_lo m hm
    · exact t0_attainment_overlaps_b0_hi m (by omega)
  · by_cases hm : m.val < 3
    · exact t0_attainment_overlaps_b1_lo m hm
    · exact t0_attainment_overlaps_b1_hi m (by omega)
  · by_cases hm : m.val < 3
    · exact t0_attainment_overlaps_b2_lo m hm
    · exact t0_attainment_overlaps_b2_hi m (by omega)

/-- Exact two-copy agreement attainment `C_{T₀}(v₀) = (24 - √6) / 120`. -/
theorem t0_attainment_agreement :
    twoCopyAgreement T0 v0 = (24 - Real.sqrt 6) / 120 := by
  simp only [twoCopyAgreement, t0_attainment_overlaps, Fin.sum_univ_three, Fin.sum_univ_six,
    expectedProfile, overlapA, overlapB, overlapC]
  ring_nf
  rw [sqrt2_sq, sqrt3_sq, sqrt6_sq]
  simp only [sqrt6_eq_mul]
  ring_nf

/-- Exact feasibility wall attainment `f_{T₀}(v₀) = (88 + 3 √6) / 100`. -/
theorem t0_attainment_wall :
    wallFeasibility T0 v0 = (88 + 3 * Real.sqrt 6) / 100 := by
  rw [pure_state_wall_score_eq T0 v0_norm_one, t0_attainment_agreement]
  ring

end Attainment

-- ============================================================================
-- Section 4: Mixed-State Obstruction `ρ = (I₂ / 2) ⊗ (e e*)`
-- ============================================================================

section MixedStateCountermodel

/-- Unnormalized rank-1 factor `u₀ = 2 · (e₀, 0)` where `e = (1, ω², ω²)`. -/
noncomputable def u0Vec : Fin 6 → ℂ
  | 0 => 2
  | 1 => 2 * omegaC ^ 2
  | 2 => 2 * omegaC ^ 2
  | _ => 0

/-- Unnormalized rank-1 factor `u₁ = 2 · (0, e₀)` where `e = (1, ω², ω²)`. -/
noncomputable def u1Vec : Fin 6 → ℂ
  | 3 => 2
  | 4 => 2 * omegaC ^ 2
  | 5 => 2 * omegaC ^ 2
  | _ => 0

/-- Explicit mixed density matrix `ρ = (1/24)(u₀ u₀* + u₁ u₁*) = (I₂/2) ⊗ (e e*)`. -/
noncomputable def rho : Matrix (Fin 6) (Fin 6) ℂ :=
  ((1 / 24 : ℝ) : ℂ) • (Matrix.vecMulVec u0Vec (star u0Vec) + Matrix.vecMulVec u1Vec (star u1Vec))

theorem rho_posSemidef : rho.PosSemidef := by
  have h0 : (Matrix.vecMulVec u0Vec (star u0Vec)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star u0Vec
  have h1 : (Matrix.vecMulVec u1Vec (star u1Vec)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star u1Vec
  have hsum : (Matrix.vecMulVec u0Vec (star u0Vec) + Matrix.vecMulVec u1Vec (star u1Vec)).PosSemidef :=
    h0.add h1
  have hpos : (0 : ℝ) ≤ (1 / 24 : ℝ) := by norm_num
  have hsmul : rho = (1 / 24 : ℝ) •
      (Matrix.vecMulVec u0Vec (star u0Vec) + Matrix.vecMulVec u1Vec (star u1Vec)) := by
    ext i j
    simp [rho, Complex.real_smul]
    ring
  rw [hsmul]
  exact hsum.smul hpos

theorem rho_isHermitian : rho.IsHermitian :=
  rho_posSemidef.isHermitian

private lemma star_omegaSq_mul : star (omegaC ^ 2) * omegaC ^ 2 = 1 := by
  rw [star_pow, ← mul_pow, mul_comm (star omegaC) omegaC, omegaC_mul_star, one_pow]

private lemma u0_dot_u0 : star u0Vec ⬝ᵥ u0Vec = 12 := by
  calc star u0Vec ⬝ᵥ u0Vec
      = 4 + 4 * (star (omegaC ^ 2) * omegaC ^ 2) + 4 * (star (omegaC ^ 2) * omegaC ^ 2) := by
          simp only [dotProduct, Fin.sum_univ_six, Pi.star_apply, u0Vec,
            star_zero, mul_zero, add_zero, star_mul, star_ofNat]
          ring
    _ = 12 := by rw [star_omegaSq_mul]; norm_num

private lemma u1_dot_u1 : star u1Vec ⬝ᵥ u1Vec = 12 := by
  calc star u1Vec ⬝ᵥ u1Vec
      = 4 + 4 * (star (omegaC ^ 2) * omegaC ^ 2) + 4 * (star (omegaC ^ 2) * omegaC ^ 2) := by
          simp only [dotProduct, Fin.sum_univ_six, Pi.star_apply, u1Vec,
            star_zero, mul_zero, zero_add, star_mul, star_ofNat]
          ring
    _ = 12 := by rw [star_omegaSq_mul]; norm_num

theorem rho_trace_one : rho.trace = 1 := by
  have htr0 : (Matrix.vecMulVec u0Vec (star u0Vec)).trace = 12 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, u0_dot_u0]
  have htr1 : (Matrix.vecMulVec u1Vec (star u1Vec)).trace = 12 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, u1_dot_u1]
  simp only [rho, Matrix.trace_smul, Matrix.trace_add, htr0, htr1, smul_eq_mul]
  norm_num

theorem rho_sq_trace_half : (rho * rho).trace = 1 / 2 := by
  have h01 : star u0Vec ⬝ᵥ u1Vec = 0 := by
    simp [dotProduct, u0Vec, u1Vec, Fin.sum_univ_six]
  have h10 : star u1Vec ⬝ᵥ u0Vec = 0 := by
    simp [dotProduct, u0Vec, u1Vec, Fin.sum_univ_six]
  have hmul_outer : ∀ a b c d : Fin 6 → ℂ,
      Matrix.vecMulVec a (star b) * Matrix.vecMulVec c (star d) =
        (star b ⬝ᵥ c) • Matrix.vecMulVec a (star d) := by
    intro a b c d
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [rho, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hmul_outer,
    u0_dot_u0, u1_dot_u1, h01, h10, zero_smul, add_zero, zero_add, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm u0Vec (star u0Vec), u0_dot_u0, dotProduct_comm u1Vec (star u1Vec), u1_dot_u1]
  norm_num

private lemma rho_t0_overlap_b0 (j : Fin 6) :
    star (T0 0 j : Fin 6 → ℂ) ⬝ᵥ (rho *ᵥ (T0 0 j : Fin 6 → ℂ)) = (1 / 6 : ℂ) := by
  have hquad : ∀ u v : Fin 6 → ℂ,
      star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = (star v ⬝ᵥ u) * (star u ⬝ᵥ v) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [rho, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hquad, smul_eq_mul]
  fin_cases j
  all_goals
    simp only [T0_apply, t0Vec, t0EntryC, tensorEntry, qubitVec, qutritVec, u0Vec, u1Vec,
      dotProduct, Fin.sum_univ_six, Pi.star_apply]
    norm_num
    try
      apply Complex.ext <;>
      · simp [omegaC, pow_two]
        try ring_nf
        try simp only [sqrt3_sq, sqrt3_pow4]
        try norm_num

private lemma rho_t0_overlap_b1 (j : Fin 6) :
    star (T0 1 j : Fin 6 → ℂ) ⬝ᵥ (rho *ᵥ (T0 1 j : Fin 6 → ℂ)) = (1 / 6 : ℂ) := by
  have hquad : ∀ u v : Fin 6 → ℂ,
      star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = (star v ⬝ᵥ u) * (star u ⬝ᵥ v) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [rho, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hquad, smul_eq_mul]
  fin_cases j
  all_goals
    simp only [T0_apply, t0Vec, t0EntryC, tensorEntry, qubitVec, qutritVec, u0Vec, u1Vec,
      dotProduct, Fin.sum_univ_six, Pi.star_apply, invSqrt2C, invSqrt3C, omegaC_pow_eq]
    norm_num [omegaPow]
    apply Complex.ext <;>
    · simp [omegaC, pow_two]
      try simp only [inv_sqrt2_eq, inv_sqrt3_eq]
      try ring_nf
      try simp only [sqrt2_sq, sqrt3_sq, sqrt3_pow4, sqrt3_pow6, sqrt3_pow8, sqrt3_pow10]
      try norm_num

private lemma rho_t0_overlap_b2 (j : Fin 6) :
    star (T0 2 j : Fin 6 → ℂ) ⬝ᵥ (rho *ᵥ (T0 2 j : Fin 6 → ℂ)) = (1 / 6 : ℂ) := by
  have hquad : ∀ u v : Fin 6 → ℂ,
      star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = (star v ⬝ᵥ u) * (star u ⬝ᵥ v) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [rho, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hquad, smul_eq_mul]
  fin_cases j
  all_goals
    simp only [T0_apply, t0Vec, t0EntryC, tensorEntry, qubitVec, qutritVec, u0Vec, u1Vec,
      dotProduct, Fin.sum_univ_six, Pi.star_apply, invSqrt2C, invSqrt3C, omegaC_pow_eq]
    norm_num [omegaPow]
    apply Complex.ext <;>
    · simp [omegaC, pow_two]
      try simp only [inv_sqrt2_eq, inv_sqrt3_eq]
      try ring_nf
      try simp only [sqrt2_sq, sqrt3_sq, sqrt3_pow4, sqrt3_pow6, sqrt3_pow8, sqrt3_pow10]
      try norm_num

/-- All 18 measurement outcomes of `T0` on `rho` have exact probability `1 / 6`. -/
theorem rho_t0_overlap_one_sixth (b : Fin 3) (j : Fin 6) :
    star (T0 b j : Fin 6 → ℂ) ⬝ᵥ (rho *ᵥ (T0 b j : Fin 6 → ℂ)) = (1 / 6 : ℂ) := by
  fin_cases b
  · exact rho_t0_overlap_b0 j
  · exact rho_t0_overlap_b1 j
  · exact rho_t0_overlap_b2 j

/-- Mean two-copy agreement of `rho` against `T0` is `1 / 6`. -/
theorem rho_agreement_one_sixth :
    (1 / 3 : ℝ) * ∑ b : Fin 3, ∑ j : Fin 6,
      ((star (T0 b j : Fin 6 → ℂ) ⬝ᵥ (rho *ᵥ (T0 b j : Fin 6 → ℂ))).re) ^ 2 = (1 / 6 : ℝ) := by
  simp_rw [rho_t0_overlap_one_sixth]
  norm_num

/-- Strict separation `1 / 6 < (24 - √6) / 120` between mixed and pure floors. -/
theorem one_sixth_lt_match_floor : (1 / 6 : ℝ) < (24 - Real.sqrt 6) / 120 := by
  have hsqrt : Real.sqrt 6 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Strict separation `(88 + 3 √6) / 100 < 1` showing `T0` has an isolated pure-state wall. -/
theorem wall_score_lt_one : (88 + 3 * Real.sqrt 6) / 100 < 1 := by
  have hsqrt : Real.sqrt 6 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end MixedStateCountermodel

-- ============================================================================
-- Section 5: SDD Congruence & Global Pure-State Lower Bound Bridge
-- ============================================================================

section GlobalBridge

/-- **Gershgorin / Strictly Diagonally Dominant (SDD) Positivity**:
Any real symmetric matrix with positive diagonal and strict row diagonal dominance
is strictly positive definite. -/
theorem posDef_of_sdd {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.IsHermitian)
    (_hdiag : ∀ k : Fin m, 0 < S k k)
    (hsdd : ∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, |S k j| < S k k) :
    S.PosDef := by
  rw [hS.posDef_iff_eigenvalues_pos]
  intro i
  have h_eq : Matrix.toLin' S ⇑(hS.eigenvectorBasis i) =
      (hS.eigenvalues i) • ⇑(hS.eigenvectorBasis i) := by
    simpa [Matrix.toLin'_apply] using hS.mulVec_eigenvectorBasis i
  have hne : (⇑(hS.eigenvectorBasis i) : Fin m → ℝ) ≠ 0 := by
    intro h0
    have hnorm1 : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.norm_eq_one i
    have hvec0 : hS.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [hvec0, norm_zero] at hnorm1
    norm_num at hnorm1
  have heig : Module.End.HasEigenvalue (Matrix.toLin' S) (hS.eigenvalues i) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h_eq, hne⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have hk' : |hS.eigenvalues i - S k k| ≤ ∑ j ∈ Finset.univ.erase k, |S k j| := by
    simpa [Real.norm_eq_abs] using hk
  have hlt : S k k - (∑ j ∈ Finset.univ.erase k, |S k j|) > 0 := sub_pos.mpr (hsdd k)
  have hsub : S k k - hS.eigenvalues i ≤ |hS.eigenvalues i - S k k| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- Any real symmetric SDD matrix with positive diagonal is positive semidefinite. -/
theorem posSemidef_of_sdd {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.IsHermitian)
    (hdiag : ∀ k : Fin m, 0 < S k k)
    (hsdd : ∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, |S k j| < S k k) :
    S.PosSemidef :=
  (posDef_of_sdd hS hdiag hsdd).posSemidef

/-- Horizontal concatenation `[W | K]` of `W : Matrix (Fin (m + k)) (Fin m) ℝ` and
`K : Matrix (Fin (m + k)) (Fin k) ℝ` into a square `(m + k) × (m + k)` matrix. -/
def concatCols {m k : ℕ}
    (W : Matrix (Fin (m + k)) (Fin m) ℝ)
    (K : Matrix (Fin (m + k)) (Fin k) ℝ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  fun i j =>
    match finSumFinEquiv.symm j with
    | Sum.inl a => W i a
    | Sum.inr b => K i b

private lemma concatCols_mulVec {m k : ℕ}
    (W : Matrix (Fin (m + k)) (Fin m) ℝ)
    (K : Matrix (Fin (m + k)) (Fin k) ℝ)
    (u : Fin (m + k) → ℝ) :
    concatCols W K *ᵥ u =
      W *ᵥ (fun a => u (finSumFinEquiv (Sum.inl a))) +
      K *ᵥ (fun b => u (finSumFinEquiv (Sum.inr b))) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, concatCols]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]

/-- **SDD Congruence Certification (`[C1]`–`[C3]`)**:
If `Q` is real symmetric, `[C1]` `Q * K = 0`, `[C2]` `S = Wᵀ * Q * W` has positive diagonal
and strict diagonal dominance, and `[C3]` `det [W | K] ≠ 0`, then `Q.PosSemidef`. -/
theorem posSemidef_of_kernel_and_sdd_congruence {m k : ℕ}
    {Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ}
    (hQ : Q.IsHermitian)
    (W : Matrix (Fin (m + k)) (Fin m) ℝ)
    (K : Matrix (Fin (m + k)) (Fin k) ℝ)
    (hC1 : Q * K = 0)
    (hC2_diag : ∀ i : Fin m, 0 < (Wᵀ * Q * W) i i)
    (hC2_sdd : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |(Wᵀ * Q * W) i j| < (Wᵀ * Q * W) i i)
    (hC3 : (concatCols W K).det ≠ 0) :
    Q.PosSemidef := by
  have hS_herm : (Wᵀ * Q * W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ ⊢
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hQ]
  have hS_psd : (Wᵀ * Q * W).PosSemidef := posSemidef_of_sdd hS_herm hC2_diag hC2_sdd
  have hunit_det : IsUnit (concatCols W K).det := isUnit_iff_ne_zero.mpr hC3
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ fun x => ?_
  let M := concatCols W K
  let u : Fin (m + k) → ℝ := M⁻¹ *ᵥ x
  have hMx : M *ᵥ u = x := by
    simp only [u, M, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit_det, Matrix.one_mulVec]
  let a : Fin m → ℝ := fun i => u (finSumFinEquiv (Sum.inl i))
  let b : Fin k → ℝ := fun j => u (finSumFinEquiv (Sum.inr j))
  have hx : x = W *ᵥ a + K *ᵥ b := by
    rw [← hMx]
    exact concatCols_mulVec W K u
  have hQK_vec : Q *ᵥ (K *ᵥ b) = 0 := by
    rw [Matrix.mulVec_mulVec, hC1, Matrix.zero_mulVec]
  have hK_orth : (K *ᵥ b) ⬝ᵥ (Q *ᵥ (W *ᵥ a)) = 0 := by
    have hQT : Qᵀ = Q := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
    calc (K *ᵥ b) ⬝ᵥ (Q *ᵥ (W *ᵥ a))
        = ((K *ᵥ b) ᵥ* Q) ⬝ᵥ (W *ᵥ a) := Matrix.dotProduct_mulVec _ _ _
      _ = (Qᵀ *ᵥ (K *ᵥ b)) ⬝ᵥ (W *ᵥ a) := by rw [← Matrix.mulVec_transpose]
      _ = (Q *ᵥ (K *ᵥ b)) ⬝ᵥ (W *ᵥ a) := by rw [hQT]
      _ = 0 := by rw [hQK_vec, zero_dotProduct]
  have hquad : star x ⬝ᵥ (Q *ᵥ x) = star a ⬝ᵥ ((Wᵀ * Q * W) *ᵥ a) := by
    simp only [star_trivial]
    rw [hx, Matrix.mulVec_add, hQK_vec, add_zero, add_dotProduct, hK_orth, add_zero]
    calc (W *ᵥ a) ⬝ᵥ (Q *ᵥ (W *ᵥ a))
        = ((W *ᵥ a) ᵥ* Q) ⬝ᵥ (W *ᵥ a) := Matrix.dotProduct_mulVec _ _ _
      _ = ((a ᵥ* Wᵀ) ᵥ* Q) ⬝ᵥ (W *ᵥ a) := by rw [← Matrix.vecMul_transpose]
      _ = (a ᵥ* (Wᵀ * Q)) ⬝ᵥ (W *ᵥ a) := by rw [Matrix.vecMul_vecMul]
      _ = a ⬝ᵥ ((Wᵀ * Q) *ᵥ (W *ᵥ a)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = a ⬝ᵥ ((Wᵀ * Q * W) *ᵥ a) := by rw [Matrix.mulVec_mulVec]
  rw [hquad]
  exact hS_psd.dotProduct_mulVec_nonneg a

/-- Modular `[C3]` wrapper using `RankLift.isUnit_of_zmod_det_ne_zero`: if `concatCols W K`
is scaled from an integer matrix `M_int` with `(D : ZMod p) ≠ 0` and `det(M_int mod p) ≠ 0`,
then `[C3]` holds over `ℝ`, hence `Q.PosSemidef`. -/
theorem posSemidef_of_kernel_and_sdd_congruence_zmod {m k : ℕ}
    {Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ}
    (hQ : Q.IsHermitian)
    (W : Matrix (Fin (m + k)) (Fin m) ℝ)
    (K : Matrix (Fin (m + k)) (Fin k) ℝ)
    (hC1 : Q * K = 0)
    (hC2_diag : ∀ i : Fin m, 0 < (Wᵀ * Q * W) i i)
    (hC2_sdd : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |(Wᵀ * Q * W) i j| < (Wᵀ * Q * W) i i)
    (p : ℕ) (D : ℤ) (M_int : Matrix (Fin (m + k)) (Fin (m + k)) ℤ)
    (hD : (D : ZMod p) ≠ 0)
    (hscale : ∀ i j, (D : ℝ) * concatCols W K i j = (M_int i j : ℝ))
    (hmod : (M_int.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Q.PosSemidef := by
  have hunit : IsUnit (concatCols W K) :=
    MUBFullBridge.RankLift.isUnit_of_scaled_zmod_det_ne_zero p (concatCols W K) D M_int hD hscale hmod
  have hdet : (concatCols W K).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  exact posSemidef_of_kernel_and_sdd_congruence hQ W K hC1 hC2_diag hC2_sdd hdet

/-- The 21 upper-triangular pairs `(i, j)` with `0 ≤ i ≤ j < 6`. -/
def pair21 : Fin 21 → Fin 6 × Fin 6 :=
  ![ (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
     (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
     (2, 2), (2, 3), (2, 4), (2, 5),
     (3, 3), (3, 4), (3, 5),
     (4, 4), (4, 5),
     (5, 5) ]

/-- Enumeration of the 210 strictly upper-triangular pairs `(a, b)` with `0 ≤ a < b < 21`. -/
def iu21List : List (Fin 21 × Fin 21) :=
  (List.finRange 21).flatMap fun a =>
    ((List.finRange 21).filter fun b => a.val < b.val).map fun b => (a, b)

lemma iu21List_length : iu21List.length = 210 := by
  have hrow : ∀ a : Fin 21,
      ((List.finRange 21).filter fun b => decide (a.val < b.val)).length = 20 - a.val := by
    intro a
    fin_cases a <;> decide
  simp only [iu21List, List.length_flatMap, List.length_map]
  have hsum : (List.map (fun a => ((List.finRange 21).filter fun b => decide (a.val < b.val)).length)
      (List.finRange 21)).sum =
      (List.map (fun a : Fin 21 => 20 - a.val) (List.finRange 21)).sum := by
    rw [List.map_congr_left fun a _ => hrow a]
  rw [hsum]
  decide

/-- Indexed lookup for the 210 strictly upper-triangular pairs in `Fin 21 × Fin 21`. -/
def iu21 (k : Fin 210) : Fin 21 × Fin 21 :=
  iu21List[k.val]'(by rw [iu21List_length]; exact k.isLt)

/-- Symmetrized quadratic Veronese lift `s(v) ∈ ℂ²¹` with `∑_a |s_a|² = ‖v‖⁴`. -/
noncomputable def sym2Lift (v : EuclideanSpace ℂ (Fin 6)) (a : Fin 21) : ℂ :=
  let p := pair21 a
  if p.1 = p.2 then v p.1 * v p.2 else (Real.sqrt 2 : ℂ) * (v p.1 * v p.2)

lemma sum_sq_norm_sym2Lift (v : EuclideanSpace ℂ (Fin 6)) :
    ∑ a : Fin 21, ‖sym2Lift v a‖ ^ 2 = ‖v‖ ^ 4 := by
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin 6, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hnorm, Fin.sum_univ_six]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sym2Lift, pair21,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, sqrt2_sq]
  ring

/-- Canonical 441-dimensional real Hermitian Veronese lift `z̃(v) ∈ ℝ⁴⁴¹` matching
`isolated_wall.rs`: 21 diagonal squares `|s_a|²`, 210 real parts `√2 Re(s_a conj(s_b))`,
and 210 imaginary parts `√2 Im(s_a conj(s_b))`. -/
noncomputable def veroneseLift441 (v : EuclideanSpace ℂ (Fin 6)) (k : Fin 441) : ℝ :=
  if hk1 : k.val < 21 then
    ‖sym2Lift v ⟨k.val, hk1⟩‖ ^ 2
  else if hk2 : k.val < 231 then
    let p := iu21 ⟨k.val - 21, by omega⟩
    Real.sqrt 2 * (sym2Lift v p.1 * star (sym2Lift v p.2)).re
  else
    let p := iu21 ⟨k.val - 231, by omega⟩
    Real.sqrt 2 * (sym2Lift v p.1 * star (sym2Lift v p.2)).im

/-- **Global Pure-State Wall Bridge (from PSD Veronese SOS identity)**:
For any positive-semidefinite matrix `Q : Matrix (Fin 441) (Fin 441) ℝ` realizing the exact
bidegree-`(4,4)` SOS identity
`z̃(v)ᵀ Q z̃(v) = 3 * (C_{T₀}(v) - C_* ‖v‖⁴) * ‖v‖⁴`,
every unit state `v ∈ EuclideanSpace ℂ (Fin 6)` satisfies
`C_{T₀}(v) ≥ (24 - √6) / 120` and `f_{T₀}(v) ≤ (88 + 3 √6) / 100`. -/
theorem global_wall_lower_bound_of_veronese_sos
    (Q : Matrix (Fin 441) (Fin 441) ℝ) (hQ : Q.PosSemidef)
    (hsos : ∀ v : EuclideanSpace ℂ (Fin 6),
      veroneseLift441 v ⬝ᵥ (Q *ᵥ veroneseLift441 v) =
        3 * (twoCopyAgreement T0 v - ((24 - Real.sqrt 6) / 120) * ‖v‖ ^ 4) * ‖v‖ ^ 4)
    {v : EuclideanSpace ℂ (Fin 6)} (hv : ‖v‖ = 1) :
    (24 - Real.sqrt 6) / 120 ≤ twoCopyAgreement T0 v ∧
      wallFeasibility T0 v ≤ (88 + 3 * Real.sqrt 6) / 100 := by
  have hnonneg : 0 ≤ veroneseLift441 v ⬝ᵥ (Q *ᵥ veroneseLift441 v) := by
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (veroneseLift441 v)
  rw [hsos v, hv, one_pow, mul_one, mul_one] at hnonneg
  have hC : (24 - Real.sqrt 6) / 120 ≤ twoCopyAgreement T0 v := by linarith
  have hW : wallFeasibility T0 v ≤ (88 + 3 * Real.sqrt 6) / 100 := by
    rw [pure_state_wall_score_eq T0 hv]
    linarith
  exact ⟨hC, hW⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3200000 in
/-- Convenience wrapper combining `[C1]`–`[C3]` SDD congruence certification (`m = 370`, `k = 71`,
`370 + 71 = 441`) directly with `global_wall_lower_bound_of_veronese_sos`. -/
theorem global_wall_lower_bound_of_congruence_sos
    (Q : Matrix (Fin 441) (Fin 441) ℝ) (hQ : Q.IsHermitian)
    (W : Matrix (Fin 441) (Fin 370) ℝ)
    (K : Matrix (Fin 441) (Fin 71) ℝ)
    (hC1 : Q * K = 0)
    (hC2_diag : ∀ i : Fin 370, 0 < (Wᵀ * Q * W) i i)
    (hC2_sdd : ∀ i : Fin 370,
      ∑ j ∈ Finset.univ.erase i, |(Wᵀ * Q * W) i j| < (Wᵀ * Q * W) i i)
    (hC3 : (@concatCols 370 71 W K).det ≠ 0)
    (hsos : ∀ v : EuclideanSpace ℂ (Fin 6),
      veroneseLift441 v ⬝ᵥ (Q *ᵥ veroneseLift441 v) =
        3 * (twoCopyAgreement T0 v - ((24 - Real.sqrt 6) / 120) * ‖v‖ ^ 4) * ‖v‖ ^ 4)
    {v : EuclideanSpace ℂ (Fin 6)} (hv : ‖v‖ = 1) :
    (24 - Real.sqrt 6) / 120 ≤ twoCopyAgreement T0 v ∧
      wallFeasibility T0 v ≤ (88 + 3 * Real.sqrt 6) / 100 :=
  global_wall_lower_bound_of_veronese_sos Q
    (@posSemidef_of_kernel_and_sdd_congruence 370 71 Q hQ W K hC1 hC2_diag hC2_sdd hC3) hsos hv

end GlobalBridge

-- ============================================================================
-- Axiom Census for Every Public Theorem in `MUBFullBridge.IsolatedWallGlobal`
-- ============================================================================

#print axioms omegaC_re
#print axioms omegaC_im
#print axioms omegaC_mul_star
#print axioms star_omegaC
#print axioms omegaC_cubed
#print axioms omegaC_pow_eq
#print axioms one_add_omegaC_add_sq
#print axioms t0Vec_orthonormal
#print axioms t0Vec_span_top
#print axioms T0_apply
#print axioms t0_is_mub
#print axioms sum_prob_eq_norm_sq
#print axioms pure_state_agreement_identity
#print axioms pure_state_wall_score_eq
#print axioms wallFromAgreement_eval
#print axioms agreementFromWall_eval
#print axioms matchFloor_eval
#print axioms wallScore_eval
#print axioms gapConst_eval
#print axioms pure_state_rat_feasibility_bridge
#print axioms N0Val_pos
#print axioms N1Val_pos
#print axioms N2Val_pos
#print axioms na_add_nb_add_nc
#print axioms ncVal_pos
#print axioms na_mul_nb
#print axioms na_add_nb_pos
#print axioms na_mul_nb_pos
#print axioms naVal_pos
#print axioms nbVal_pos
#print axioms sqrt_na_nb_eq
#print axioms sqrt_na_nc_eq
#print axioms sqrt_nb_nc_eq
#print axioms sqrt_N0_N1_eq
#print axioms v0_norm_one
#print axioms t0_attainment_overlaps
#print axioms t0_attainment_agreement
#print axioms t0_attainment_wall
#print axioms rho_posSemidef
#print axioms rho_isHermitian
#print axioms rho_trace_one
#print axioms rho_sq_trace_half
#print axioms rho_t0_overlap_one_sixth
#print axioms rho_agreement_one_sixth
#print axioms one_sixth_lt_match_floor
#print axioms wall_score_lt_one
#print axioms posDef_of_sdd
#print axioms posSemidef_of_sdd
#print axioms posSemidef_of_kernel_and_sdd_congruence
#print axioms posSemidef_of_kernel_and_sdd_congruence_zmod
#print axioms iu21List_length
#print axioms sum_sq_norm_sym2Lift
#print axioms global_wall_lower_bound_of_veronese_sos
#print axioms global_wall_lower_bound_of_congruence_sos

end MUBFullBridge.IsolatedWallGlobal
