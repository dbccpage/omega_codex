import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

open NormedSpace
variable {F : Type} [RCLike F]

section lmC19ops
open scoped Matrix.Norms.Operator

theorem matrix_exp_hasSum_aux (X : Mat F n) :
    HasSum (fun k : ℕ => ((Nat.factorial k : F))⁻¹ • X ^ k) (NormedSpace.exp X) :=
  exp_series_hasSum_exp' (𝕂 := F) X

theorem matrix_exp_entry_hasDerivAt (X : Mat F n) (t : F) (i j : Fin n) :
    HasDerivAt (fun s : F => NormedSpace.exp (s • X) i j) ((NormedSpace.exp (t • X) * X) i j) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := F) X t
  let L : Mat F n →L[F] F := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap F F i j)
  exact L.hasFDerivAt.comp_hasDerivAt t h

end lmC19ops

theorem matrix_exp_continuous : Continuous (fun X : Mat F n => NormedSpace.exp X) := by
  open scoped Matrix.Norms.Operator in
  exact continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := F) x).continuousAt

theorem matrix_exp_hasSum (X : Mat F n) :
    HasSum (fun k : ℕ => ((Nat.factorial k : F))⁻¹ • X ^ k) (NormedSpace.exp X) :=
  matrix_exp_hasSum_aux X

theorem matrix_exp_hasSum_tail (X : Mat F n) (m : ℕ) :
    HasSum (fun k : ℕ => ((Nat.factorial (k + m) : F))⁻¹ • X ^ (k + m))
      (NormedSpace.exp X - ∑ i ∈ Finset.range m, ((Nat.factorial i : F))⁻¹ • X ^ i) :=
  (hasSum_nat_add_iff' m).2 (matrix_exp_hasSum X)

theorem entryNorm_sum_range_le (f : ℕ → Mat F n) (N : ℕ) :
    nm (∑ k ∈ Finset.range N, f k) ≤ ∑ k ∈ Finset.range N, nm (f k) := by
  induction N with
  | zero => simp [nm]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := nm_add (∑ k ∈ Finset.range N, f k) (f N)
    linarith

theorem entryNorm_le_tsum_of_hasSum {f : ℕ → Mat F n} {S : Mat F n} (hf : HasSum f S) {a : ℕ → ℝ}
    (ha : Summable a) (h : ∀ k, nm (f k) ≤ a k) : nm S ≤ ∑' k, a k := by
  have h1 := ((continuous_matrixNorm₃ (S := F) (a := Fin n) (b := Fin n)).tendsto S).comp hf.tendsto_sum_nat
  refine le_of_tendsto' h1 (fun N => ?_)
  calc nm (∑ k ∈ Finset.range N, f k) ≤ ∑ k ∈ Finset.range N, nm (f k) := entryNorm_sum_range_le f N
    _ ≤ ∑ k ∈ Finset.range N, a k := Finset.sum_le_sum (fun k _ => h k)
    _ ≤ ∑' k, a k := ha.sum_le_tsum _ (fun k _ => (matrixNorm_nonneg₅ _).trans (h k))

theorem entryNorm_pow_succ_le (X : Mat F n) (k : ℕ) : nm (X ^ (k + 1)) ≤ nm X ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ X (k + 1), pow_succ (nm X) (k + 1)]
    exact (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right ih (matrixNorm_nonneg₅ _))

theorem inv_factorial_succ_le_half_pow (k : ℕ) : ((Nat.factorial (k + 1) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
  have h2 : (2 : ℕ) ^ k ≤ Nat.factorial (k + 1) := by
    have := @Nat.factorial_mul_pow_le_factorial 1 k
    simpa [Nat.add_comm] using this
  have h' : (2 : ℝ) ^ k ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast h2
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) h'

theorem norm_inv_factorial_eq (k : ℕ) : ‖((Nat.factorial k : F))⁻¹‖ = ((Nat.factorial k : ℝ))⁻¹ := by
  rw [norm_inv, RCLike.norm_natCast]

theorem matrix_exp_term_norm_le (X : Mat F n) (j : ℕ) :
    nm (((Nat.factorial (j + 1) : F))⁻¹ • X ^ (j + 1)) ≤ nm X ^ (j + 1) * (1 / 2 : ℝ) ^ j := by
  have h1 := nm_smul (((Nat.factorial (j + 1) : F))⁻¹) (X ^ (j + 1))
  rw [norm_inv_factorial_eq] at h1
  have h3 := entryNorm_pow_succ_le X j
  have h4 := inv_factorial_succ_le_half_pow j
  have h5 : 0 ≤ nm (X ^ (j + 1)) := matrixNorm_nonneg₅ _
  calc _ ≤ ((Nat.factorial (j + 1) : ℝ))⁻¹ * nm (X ^ (j + 1)) := h1
    _ ≤ (1 / 2 : ℝ) ^ j * nm X ^ (j + 1) := mul_le_mul h4 h3 h5 (by positivity)
    _ = _ := mul_comm _ _

theorem entryNorm_exp_sub_one_le {X : Mat F n} (h : nm X ≤ 1) : nm (NormedSpace.exp X - 1) ≤ 2 * nm X := by
  have hx := matrixNorm_nonneg₅ X
  have hs := matrix_exp_hasSum_tail X 1
  have e : (∑ i ∈ Finset.range 1, ((Nat.factorial i : F))⁻¹ • X ^ i) = 1 := by simp
  rw [e] at hs
  refine (entryNorm_le_tsum_of_hasSum hs (summable_geometric_two.mul_left (nm X)) (fun k => ?_)).trans ?_
  · refine (matrix_exp_term_norm_le X k).trans ?_
    have hk : nm X ^ k ≤ 1 := pow_le_one₀ hx h
    have hb : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    rw [pow_succ (nm X) k]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hk) hx) hb]
  · rw [tsum_mul_left, tsum_geometric_two]
    linarith

theorem entryNorm_exp_sub_linear_le {X : Mat F n} (h : nm X ≤ 1) :
    nm (NormedSpace.exp X - 1 - X) ≤ nm X ^ 2 := by
  have hx := matrixNorm_nonneg₅ X
  have hs := matrix_exp_hasSum_tail X 2
  have e : (∑ i ∈ Finset.range 2, ((Nat.factorial i : F))⁻¹ • X ^ i) = 1 + X := by
    simp [Finset.sum_range_succ]
  rw [e, ← sub_sub] at hs
  refine (entryNorm_le_tsum_of_hasSum hs (summable_geometric_two.mul_left (nm X ^ 2 * (1 / 2)))
    (fun k => ?_)).trans ?_
  · refine (matrix_exp_term_norm_le X (k + 1)).trans ?_
    have hk : nm X ^ k ≤ 1 := pow_le_one₀ hx h
    have hb : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have hx2 : 0 ≤ nm X ^ 2 := by positivity
    rw [show k + 1 + 1 = k + 2 from rfl, pow_add (nm X) k 2, pow_succ (1 / 2 : ℝ) k]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hk) hx2) hb]
  · rw [tsum_mul_left, tsum_geometric_two]
    linarith

theorem entryNorm_exp_sub_quadratic_le {X : Mat F n} (h : nm X ≤ 1) :
    nm (NormedSpace.exp X - 1 - X - (1 / 2 : F) • (X * X)) ≤ nm X ^ 3 := by
  have hx := matrixNorm_nonneg₅ X
  have hs := matrix_exp_hasSum_tail X 3
  have e : (∑ i ∈ Finset.range 3, ((Nat.factorial i : F))⁻¹ • X ^ i) =
      1 + X + (1 / 2 : F) • (X * X) := by
    simp [Finset.sum_range_succ, pow_two, one_div]
  rw [e] at hs
  have e2 : NormedSpace.exp X - (1 + X + (1 / 2 : F) • (X * X)) =
      NormedSpace.exp X - 1 - X - (1 / 2 : F) • (X * X) := by abel
  rw [e2] at hs
  refine (entryNorm_le_tsum_of_hasSum hs (summable_geometric_two.mul_left (nm X ^ 3 * (1 / 2) ^ 2))
    (fun k => ?_)).trans ?_
  · refine (matrix_exp_term_norm_le X (k + 2)).trans ?_
    have hk : nm X ^ k ≤ 1 := pow_le_one₀ hx h
    have hb : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have hx3 : 0 ≤ nm X ^ 3 := by positivity
    rw [show k + 2 + 1 = k + 3 from rfl, pow_add (nm X) k 3, pow_add (1 / 2 : ℝ) k 2]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hk) hx3) hb]
  · rw [tsum_mul_left, tsum_geometric_two]
    have hx3 : 0 ≤ nm X ^ 3 := by positivity
    nlinarith

theorem matrix_norm_pow_sub_pow_le {X Y : Mat F n} {r : ℝ} (h : nm X ≤ r) (h' : nm Y ≤ r) (j : ℕ) :
    nm (X ^ (j + 1) - Y ^ (j + 1)) ≤ ((j : ℝ) + 1) * r ^ j * nm (X - Y) := by
  have hr : 0 ≤ r := (matrixNorm_nonneg₅ X).trans h
  have hd := matrixNorm_nonneg₅ (X - Y)
  induction j with
  | zero => simp
  | succ j ih =>
    have e : X ^ (j + 1 + 1) - Y ^ (j + 1 + 1) =
        X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y := by
      rw [pow_succ X (j + 1), pow_succ Y (j + 1), mul_sub, sub_mul]
      abel
    rw [e]
    have h1 := nm_add (X ^ (j + 1) * (X - Y)) ((X ^ (j + 1) - Y ^ (j + 1)) * Y)
    have h2 := matrixNorm_mul_le₄ (X ^ (j + 1)) (X - Y)
    have h3 := matrixNorm_mul_le₄ (X ^ (j + 1) - Y ^ (j + 1)) Y
    have h4 : nm (X ^ (j + 1)) ≤ r ^ (j + 1) :=
      (entryNorm_pow_succ_le X j).trans (pow_le_pow_left₀ (matrixNorm_nonneg₅ X) h _)
    have h7 : nm (X ^ (j + 1)) * nm (X - Y) ≤ r ^ (j + 1) * nm (X - Y) :=
      mul_le_mul_of_nonneg_right h4 hd
    have h8 : nm (X ^ (j + 1) - Y ^ (j + 1)) * nm Y ≤ (((j : ℝ) + 1) * r ^ j * nm (X - Y)) * r :=
      mul_le_mul ih h' (matrixNorm_nonneg₅ Y) (by positivity)
    have e2 : (((j + 1 : ℕ) : ℝ) + 1) * r ^ (j + 1) * nm (X - Y) =
        r ^ (j + 1) * nm (X - Y) + (((j : ℝ) + 1) * r ^ j * nm (X - Y)) * r := by
      push_cast; ring
    rw [e2]
    linarith

theorem entryNorm_exp_sub_exp_sub_le {X Y : Mat F n} {r : ℝ} (h : nm X ≤ r) (h' : nm Y ≤ r) (hr : r ≤ 1) :
    nm (NormedSpace.exp X - NormedSpace.exp Y - (X - Y)) ≤ 2 * r * nm (X - Y) := by
  have hr0 : 0 ≤ r := (matrixNorm_nonneg₅ X).trans h
  have hd := matrixNorm_nonneg₅ (X - Y)
  have e1 : ∀ Z : Mat F n, (∑ i ∈ Finset.range 2, ((Nat.factorial i : F))⁻¹ • Z ^ i) = 1 + Z := by
    intro Z; simp [Finset.sum_range_succ]
  have hs := (matrix_exp_hasSum_tail X 2).sub (matrix_exp_hasSum_tail Y 2)
  rw [e1, e1] at hs
  have e2 : NormedSpace.exp X - (1 + X) - (NormedSpace.exp Y - (1 + Y)) =
      NormedSpace.exp X - NormedSpace.exp Y - (X - Y) := by abel
  rw [e2] at hs
  refine (entryNorm_le_tsum_of_hasSum hs (summable_geometric_two.mul_left (r * nm (X - Y)))
    (fun k => ?_)).trans ?_
  · rw [← smul_sub]
    have h1 := nm_smul (((Nat.factorial (k + 2) : F))⁻¹) (X ^ (k + 2) - Y ^ (k + 2))
    rw [norm_inv_factorial_eq] at h1
    have h3 := matrix_norm_pow_sub_pow_le h h' (k + 1)
    have h4 := inv_factorial_succ_le_half_pow k
    have hA : 0 < ((Nat.factorial (k + 1) : ℝ)) := by positivity
    have hf : ((Nat.factorial (k + 2) : ℕ) : ℝ) = ((k : ℝ) + 2) * (Nat.factorial (k + 1) : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ]
      push_cast; ring
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hrk : r ^ (k + 1) ≤ r := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hr0 (pow_le_one₀ hr0 hr)
    calc nm (((Nat.factorial (k + 2) : F))⁻¹ • (X ^ (k + 2) - Y ^ (k + 2)))
        ≤ ((Nat.factorial (k + 2) : ℝ))⁻¹ * nm (X ^ (k + 2) - Y ^ (k + 2)) := h1
      _ ≤ ((Nat.factorial (k + 2) : ℝ))⁻¹ * ((((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1) * nm (X - Y)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = r ^ (k + 1) * nm (X - Y) * ((Nat.factorial (k + 1) : ℝ))⁻¹ := by
          rw [hf]; push_cast; field_simp; ring
      _ ≤ r * nm (X - Y) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrk hd) h4 (by positivity) (by positivity)
  · rw [tsum_mul_left, tsum_geometric_two]
    linarith

theorem complexify_exp (X : Mat ℝ n) : cx (NormedSpace.exp X) = NormedSpace.exp (cx X) := by
  let φ : Mat ℝ n →+* Mat ℂ n := (Complex.ofRealHom).mapMatrix
  have hc : Continuous φ := continuous_id.matrix_map Complex.continuous_ofReal
  have h1 := (matrix_exp_hasSum (F := ℝ) X).map φ.toAddMonoidHom hc
  have h2 := matrix_exp_hasSum (F := ℂ) (cx X)
  show φ (NormedSpace.exp X) = _
  refine h1.unique ?_
  convert h2 using 1
  funext k
  show φ (((Nat.factorial k : ℝ))⁻¹ • X ^ k) = ((Nat.factorial k : ℂ))⁻¹ • (cx X) ^ k
  rw [show cx X = φ X from rfl, ← map_pow]
  ext i j
  simp [φ]

theorem hasDerivAt_exp_entry (X : Mat F n) (t : F) (i j) :
    HasDerivAt (fun s : F => NormedSpace.exp (s • X) i j) ((NormedSpace.exp (t • X) * X) i j) t :=
  matrix_exp_entry_hasDerivAt X t i j

theorem entryNorm_neg (A : Mat F n) : nm (-A) = nm A := by simp [nm]

theorem exists_log {T : Mat F n} (h : nm (T - 1) ≤ 1 / 8) :
    ∃ Y, NormedSpace.exp Y = T ∧ nm Y ≤ 2 * nm (T - 1) := by
  set δ := nm (T - 1) with hδ
  have hδ0 : 0 ≤ δ := matrixNorm_nonneg₅ _
  let Φ : Mat F n → Mat F n := fun Y => Y - (NormedSpace.exp Y - T)
  let Y : ℕ → Mat F n := fun k => Φ^[k] 0
  have hY0 : Y 0 = 0 := rfl
  have hYs : ∀ k, Y (k + 1) = Φ (Y k) := fun k => Function.iterate_succ_apply' Φ k 0
  have hnm0 : nm (0 : Mat F n) = 0 := by simp [nm]
  have hball : ∀ k, nm (Y k) ≤ 2 * δ := by
    intro k
    induction k with
    | zero => rw [hY0, hnm0]; linarith
    | succ k ih =>
      rw [hYs]
      have e : Φ (Y k) = (T - 1) - (NormedSpace.exp (Y k) - 1 - Y k) := by
        simp only [Φ]; abel
      rw [e]
      have h1 := matrixNorm_sub_le (T - 1) (NormedSpace.exp (Y k) - 1 - Y k)
      have h2 := entryNorm_exp_sub_linear_le (X := Y k) (by linarith)
      have h3 : nm (Y k) ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (matrixNorm_nonneg₅ _) ih 2
      nlinarith [mul_le_mul_of_nonneg_left h hδ0]
  have hdiff : ∀ k, nm (Y (k + 1) - Y k) ≤ δ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      have e : Y (0 + 1) - Y 0 = T - 1 := by
        rw [hYs, hY0]; simp only [Φ]; rw [NormedSpace.exp_zero]; abel
      rw [e, pow_zero, mul_one]
    | succ k ih =>
      have e : Y (k + 1 + 1) - Y (k + 1) =
          -(NormedSpace.exp (Y (k + 1)) - NormedSpace.exp (Y k) - (Y (k + 1) - Y k)) := by
        rw [hYs (k + 1), hYs k]; simp only [Φ]; abel
      rw [e, entryNorm_neg]
      have h1 := entryNorm_exp_sub_exp_sub_le (hball (k + 1)) (hball k) (by linarith : 2 * δ ≤ 1)
      have hq : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 2 * (2 * δ)),
        mul_le_mul_of_nonneg_right h (mul_nonneg hδ0 hq)]
  have hent : ∀ i j, CauchySeq (fun k => Y k i j) := by
    intro i j
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) δ (by norm_num) (fun k => ?_)
    rw [dist_comm, dist_eq_norm]
    show ‖(Y (k + 1) - Y k) i j‖ ≤ δ * (1 / 2) ^ k
    exact (norm_entry_le_matrixNorm₂ _ i j).trans (hdiff k)
  choose ℓ hℓ using fun i j => cauchySeq_tendsto_of_complete (hent i j)
  let L : Mat F n := Matrix.of fun i j => ℓ i j
  have hL : Filter.Tendsto Y Filter.atTop (nhds L) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hℓ i j
  refine ⟨L, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun k => Y (k + 1)) Filter.atTop (nhds L) :=
      hL.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun k => Y (k + 1)) Filter.atTop
        (nhds (L - (NormedSpace.exp L - T))) := by
      simp only [hYs]
      exact hL.sub ((((matrix_exp_continuous (F := F) (n := n)).tendsto L).comp hL).sub tendsto_const_nhds)
    have h3 := tendsto_nhds_unique h1 h2
    exact sub_eq_zero.1 (sub_eq_self.1 h3.symm)
  · exact le_of_tendsto' (((continuous_matrixNorm₃ (S := F) (a := Fin n) (b := Fin n)).tendsto L).comp hL) hball

end MumfordTateTateForms
