import Gln.ForMathlib.Entropy.Bounds
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.FourLines
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP ParabolicBundle FiltrationCone
open Fintype (card)
open LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

section Pairs

variable {κ : Type} {q : ℕ}

theorem line_comp_cubeMod [Fintype κ] (v) : line v ∘ cubeMod (κ := κ ⊕ κ) q =
    cubeMod q ∘ line v := by
  ext Z k
  fin_cases v <;> simp [line, coordMod]

theorem isBalanced_line : IsBalanced (line 3 : (κ ⊕ κ → ZMod q) →+ _) :=
  isBalanced_fst.comp (.of_bijective (bijective_lines (v := 0) (by decide)))

theorem entropy_line_le [Fintype κ] [DecidableEq κ] [NeZero q] {D : SampleSpace → κ ⊕ κ → ZMod q}
    (hD : Uniform D) (v) :
    entropy (line v ∘ leastResidue ∘ D) ≤ card κ * (Real.log q + 5) := by
  have one_le : (1 : ℝ) ≤ q := mod_cast NeZero.pos q
  have abs_le (x : κ ⊕ κ → ZMod q) (k) : |((line v (leastResidue x) k : ℤ) : ℝ)| ≤ 2 * q := by
    have le (l) : |leastResidue x l| ≤ q := mod_cast abs_leastResidue_le x l
    exact_mod_cast by fin_cases v <;> simp [line] <;> grind [le (.inl k), le (.inr k)]
  refine (hD.entropy_le_of_expect_sq_le (κ := line v ∘ leastResidue) (s := 2 * q)
    (by linarith) fun k =>
    Finset.expect_le Finset.univ_nonempty fun x _ => by grw [← sq_abs, comp_apply, abs_le]).trans ?_
  grw [Real.log_mul two_ne_zero (by positivity), Real.log_le_sub_one_of_pos two_pos]
  exact le_of_eq (by ring)

end Pairs

variable {L Δ κ : Type} [Field L] [NumberField L] {X : FiltrationCone L} [Fintype Δ] [Nonempty Δ]
  [Fintype κ] [DecidableEq κ] {S : HeightBoundParameters L} {δ : ℝ}

theorem _root_.ModP.CenteredFamily.LeAlong.norm_sq_le [AddCommGroup Δ] {x : CenteredFamily X Δ}
    {θ : ℝ≥0} (h : LeAlong id x (θ • 1) δ) : ‖x‖ ^ 2 ≤ 2 * θ * ⟪x, 1⟫ + δ ^ 2 := by
  have sees : ‖x‖ ^ 2 ≤ θ * ⟪x, 1⟫ + δ * ‖x‖ := by
    simpa [EuclideanCone.inner_smul_right, inner_self] using h.inner_le_add x
  linarith [sq_nonneg (‖x‖ - δ)]

namespace Probe

variable (P : Probe S) {Z : Δ → κ ⊕ κ → ℤ} (y : CenteredFamily X Δ)

omit [Fintype κ] [DecidableEq κ] in
theorem inner_fibre_markedPointFamily_one {D : SampleSpace → Δ} (hD : Uniform D) :
    ⟪P.fibre (markedPointFamily Z y), 1⟫ = ∑ v, entropy (line v ∘ Z ∘ D) + 2 * ⟪y, 1⟫ := by
  simp only [inner_fibre_one S.I_notMem P.r_pos.ne', inner_coneAdd_one,
    EuclideanCone.inner_smul_left, inner_infoComp_one _ hD,
    comp_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, sum_share_eq_two]

variable {q : ℕ} [NeZero q] {x : CenteredFamily X (κ → ZMod q)}

variable (x) in
abbrev cubeStep :
    CenteredFamily X (κ ⊕ κ → ZMod q) := P.step leastResidue (x.comap _ isBalanced_line)

theorem inner_cubeStep_one_le : ⟪P.cubeStep x, 1⟫ ≤ 20 * card κ + 2 * ⟪x, 1⟫ := by
  have hD := uniform_uniformVariable (κ ⊕ κ → ZMod q)
  have mass_le :=
    congr(⟪$(P.fibre_markedPointFamily (x.comap _ isBalanced_line) leastResidue_injective), 1⟫).ge
  grw [P.inner_fibre_markedPointFamily_one _ hD, entropy_line_le hD, inner_comap_one] at mass_le
  simp [inner_coneAdd_one, EuclideanCone.inner_smul_left, inner_one_one] at mass_le
  linarith

theorem heightLE_step (hZ : Injective Z) {E} (hE : Uniform E) {D : ℝ} (height : HeightLE (y E) D) :
    HeightLE (P.step Z y E) (2 * D + P.r * ((Real.log 2 / 2 + 1 / S.Q) *
      ∑ v, dist (markedPointFamily Z y v) ((2⁻¹ : ℝ≥0) • 1) ^ 2 +
        Real.log S.Q * ‖P.step Z y‖ ^ 2)) := by
  obtain ⟨o, reads⟩ := hE.exists_isOppositeInfo X
  have splits (x : CenteredFamily X Δ) (θ) := (reads.splits (x.dependsOnVar hE)).smul_pair θ
  set a := markedPointFamily Z y
  let z (v) := a v E ∔ (2⁻¹ : ℝ≥0) • o
  have fibre_eq := calc harderNarasimhanFibre (fourMarkedPoints L) (P.r • z ·) (S.I : L)
    _ = P.r • (P.fibre a E ∔ (2 : ℝ≥0) • o) := by
      rw [harderNarasimhanFibre_coneAdd_oppositeInfo S.I_notMem P.r_pos.ne'
        hE reads, ← fibre]
      norm_num
    _ = P.r • (P.step Z y E ∔ (2 : ℝ≥0) • info X E ∔ (2 : ℝ≥0) • o) := by
      rw [P.fibre_markedPointFamily y hZ]
      simp [hE]
    _ = P.r • P.step Z y E := by
      rw [(splits _ 2).coneAdd_coneAdd_eq_self (reads.isOpposite.smul 2)]
  have height_z (v) : HeightLE (P.r • z v) (P.r * (share v * D)) := by
    have height_a : HeightLE (a v E) (share v * D) := by
      simpa [a, hE, infoComp_apply] using (heightLE_info_zero _).coneAdd (height.smul (share v))
    simpa [z] using (height_a.coneAdd (reads.heightLE.smul 2⁻¹)).smul P.r
  have half := reads.isOpposite.smul 2⁻¹
  have norm_eq (v) := calc ‖z v‖
    _ = dist (z v) ((2⁻¹ : ℝ≥0) • info X E ∔ (2⁻¹ : ℝ≥0) • o) := by
      rw [half, EuclideanCone.norm_def]
    _ = dist (a v E) ((2⁻¹ : ℝ≥0) • info X E) :=
      (splits ..).symm.dist_coneAdd half.symm half.splits_left.symm
    _ = dist (a v) ((2⁻¹ : ℝ≥0) • 1) := by simp [← CenteredFamily.dist_apply _ _ E, hE]
  have law : HeightLE (P.r • P.step Z y E) (∑ v, P.r * (share v * D) + ((Real.log 2 / 2 + 1 / S.Q) *
      ∑ v, ‖P.r • z v‖ ^ 2 + Real.log S.Q * ‖P.r • P.step Z y E‖ ^ 2)) :=
    fibre_eq ▸ height_harderNarasimhanFibre_fourMarkedPoints_le S.I_sq height_z
      (by rify; linarith [S.le_Q])
  have heights : ∑ v, P.r * (share v * D) = P.r * (2 * D) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_share_eq_two]
  have norms : ∑ v, ‖P.r • z v‖ ^ 2 =
      P.r ^ 2 * ∑ v, dist (a v) ((2⁻¹ : ℝ≥0) • 1) ^ 2 := by
    simp only [EuclideanCone.norm_smul, norm_eq, mul_pow, Finset.mul_sum]
  have norm_step : ‖P.r • P.step Z y E‖ = P.r * ‖P.step Z y‖ := by
    simp only [EuclideanCone.norm_smul, CenteredFamily.norm_apply]
  rw [← inv_smul_smul₀ P.r_pos.ne' (P.step Z y E)]
  refine (law.smul P.r⁻¹).mono (by simp) (le_of_eq ?_)
  rw [heights, norms, norm_step, NNReal.coe_inv]
  field [P.r_pos.ne']

theorem heightLE_cubeStep {D : ℝ} (below : LeAlong id x 1 (2 * (2 * √(card κ))))
    (light : ⟪x, 1⟫ ≤ 2 * (card κ * S.n))
    (height : ∀ ⦃E⦄, Uniform E → HeightLE (x E) D) ⦃E⦄ (hE : Uniform E) : HeightLE (P.cubeStep x E)
      (2 * D + card κ *
        (P.r * ((Real.log 2 + 2 / S.Q) * Real.log q + 3860 * S.n * Real.log S.Q))) := by
  let y := x.comap _ (isBalanced_line (κ := κ))
  obtain ⟨ν, ν_nonneg, ν_sq⟩ : ∃ ν : ℝ, 0 ≤ ν ∧ ν ^ 2 = 20 * (card κ * S.n) :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have card_nonneg : (0 : ℝ) ≤ card κ := by positivity
  have card_le : (card κ : ℝ) ≤ card κ * S.n :=
    le_mul_of_one_le_right card_nonneg (mod_cast S.n_pos)
  have short : ‖x‖ ≤ ν := by
    rw [← one_smul ℝ≥0 1] at below
    refine le_of_sq_le_sq (below.norm_sq_le.trans ?_) ν_nonneg
    push_cast
    linarith [Real.sq_sqrt card_nonneg]
  have carry : 2 * √(card (κ ⊕ κ)) ≤ ν :=
    le_of_sq_le_sq (by simpa [mul_pow, add_nonneg] using by linarith) ν_nonneg
  let p (v) := infoComp X (line v ∘ leastResidue : (κ ⊕ κ → ZMod q) → _)
  have adds := (hasSmallCarry_leastResidue_id (q := q)).mono carry
  have le_one (v) : LeAlong id (p v) 1 (2 * ν) :=
    (adds.comp (line v)).leAlong_infoComp_of_factorsThrough (injective_id.factorsThrough _)
  have node (v) : dist (markedPointFamily leastResidue y v) ((2⁻¹ : ℝ≥0) • 1) ^ 2 ≤
      card κ * Real.log q / 2 + 6 * ν ^ 2 := by
    have indicator : ‖p v‖ ^ 2 = ⟪p v, 1⟫ := by rw [inner_comm, inner_one_infoComp]
    have sees : ⟪p v, y⟫ ≤ ⟪x, 1⟫ + 2 * ν * ‖x‖ := by
      simpa [y, inner_comm (p v), inner_comap_one] using (le_one v).inner_le_add y
    have cross_le : 2 * ⟪p v, y⟫ - ⟪x, 1⟫ ≤ 5 * ν ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left short ν_nonneg]
    have share_le : (share v : ℝ) ≤ 1 := share_le_one v
    have x_nonneg := EuclideanCone.norm_nonneg x
    calc _ = card κ * Real.log q / 2 + share v * (2 * ⟪p v, y⟫ - ⟪x, 1⟫ + share v * ‖x‖ ^ 2) := by
          rw [dist_sq_eq, norm_coneAdd_sq, indicator, ← inner_self (_ • 1)]
          simp [y, EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_left,
            EuclideanCone.norm_smul, inner_coneAdd_one, inner_comap_one, inner_one_one]
          ring
      _ ≤ card κ * Real.log q / 2 + share v * (5 * ν ^ 2 + 1 * ν ^ 2) := by gcongr
      _ ≤ card κ * Real.log q / 2 + 1 * (5 * ν ^ 2 + 1 * ν ^ 2) := by gcongr
      _ = _ := by ring
  set z := P.cubeStep x
  have fibre_one : P.fibre (fun _ => (1 : CenteredFamily X (κ ⊕ κ → ZMod q))) =
      (2 : ℝ≥0) • 1 ∔ (2 : ℝ≥0) • 1 := by
    rw [fibre, fibre_balanced P.r_pos.ne' (i := 0) (u := (3⁻¹ : ℝ≥0) • 1) rfl
      (by simp) fun _ _ => rfl]
    norm_num [smul_coneAdd, smul_smul, smul_coneAdd_smul, -one_smul]
  have near_zero : LeAlong id y 0 (2 * ν) :=
    (CenteredFamily.LeAlong.zero_left (y := 0)).of_dist.mono
      (by simpa [y, dist_comm _ (x.comap ..), ← EuclideanCone.norm_def])
  have le_two : LeAlong id z ((2 : ℝ≥0) • 1) (8 * ν + 2 * (2 * ν)) := by
    refine .of_add_smul_one (θ := 2) ?_
    rw [← fibre_one, ← P.fibre_markedPointFamily _ leastResidue_injective]
    simpa using! P.fibre_le 0 adds (fun _ => injective_id.factorsThrough _) near_zero
  have step_le : ‖z‖ ^ 2 ≤ 169 * ν ^ 2 := by
    have mass_le : ⟪z, 1⟫ ≤ 20 * card κ + 2 * ⟪x, 1⟫ := P.inner_cubeStep_one_le
    grw [le_two.norm_sq_le, mass_le]
    push_cast
    linarith
  have factor_le : Real.log 2 / 2 + 1 / S.Q ≤ Real.log S.Q := by
    grw [← S.one_le_log_Q, ← S.le_Q, Real.log_two_lt_d9]
    norm_num
  have error_le : (Real.log 2 / 2 + 1 / S.Q) *
      ∑ v, dist (markedPointFamily leastResidue y v) ((2⁻¹ : ℝ≥0) • 1) ^ 2 +
        Real.log S.Q * ‖z‖ ^ 2 ≤
      card κ * ((Real.log 2 + 2 / S.Q) * Real.log q + 3860 * S.n * Real.log S.Q) := calc
    _ ≤ (Real.log 2 / 2 + 1 / S.Q) * (4 * (card κ * Real.log q / 2 + 6 * ν ^ 2)) +
        Real.log S.Q * (169 * ν ^ 2) := by
      grw [node, step_le]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, le_refl]
    _ ≤ _ := by linear_combination 24 * ν ^ 2 * factor_le + 193 * Real.log S.Q * ν_sq.le
  have height_y : HeightLE (y E) D := by simpa [y, hE] using height (hE.comp isBalanced_line)
  exact (P.heightLE_step y leastResidue_injective hE height_y).mono le_rfl
    (by grw [error_le, mul_left_comm])

end Probe

end HeightUpperBound

