import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.Representatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.BlockInverse
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.HeckeSeriesInvariance

theorem uni_det {R : Type} [CommRing R] {n : ℕ} {y : GL (Fin n) R} (h : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j (hij : j < i) => by rw [h i j (le_of_lt hij), if_neg (ne_of_gt hij)])]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]

theorem tri_apply {R : Type} [CommRing R] {n : ℕ} (y : GL (Fin n) R) (t : Fin n → Rˣ) (a b : Fin n) :
    (y * dg t).val a b = y.val a b * t b := by
  show (y.val * (diagonal _ : Matrix (Fin n) (Fin n) R)) a b = _
  rw [Matrix.mul_diagonal]

theorem prod_zpow_eq_zpow_sum₁₉ {ι : Type} (a : ℝ) (ha : a ≠ 0) (s : Finset ι) (l : ι → ℤ) : ∏ i ∈ s, a ^ l i = a ^ (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem tri_det {n : ℕ} (π : Fˣ) {y : GL (Fin n) F} (h : Uni y) (l : Fin n → ℤ) :
    ‖(y * dg fun i => π ^ l i).val.det‖ = ‖π.val‖ ^ (∑ i, l i) := by
  have : (y * dg fun i => π ^ l i).val = y.val * diagonal fun i => ((π ^ l i : Fˣ) : F) := rfl
  rw [this, Matrix.det_mul, uni_det h, one_mul, Matrix.det_diagonal, norm_prod, ← prod_zpow_eq_zpow_sum₁₉ _ (norm_ne_zero_iff.2 π.ne_zero)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]

theorem norm_eq_one_of_norm_sub_one_lt₉ {z : F} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  have e : z = (z - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne), norm_one, max_eq_right h.le]

theorem z_nonneg {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {z : ℤ} (h : ρ ^ z ≤ 1) : 0 ≤ z := by
  rw [← zpow_zero ρ] at h
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h

theorem z_inj {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {z w : ℤ} (h : ρ ^ z = ρ ^ w) : z = w :=
  le_antisymm ((zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h.ge) ((zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h.le)

theorem nz (π : Fˣ) (z : ℤ) : ‖((π ^ z : Fˣ) : F)‖ = ‖π.val‖ ^ z := by rw [Units.val_zpow_eq_zpow_val, norm_zpow]

theorem tri_facts {n : ℕ} (π : Fˣ) (hπ : ‖π.val‖ < 1) {δ : ℝ} (hδ : δ < 1) (j : ℕ) {y : GL (Fin (n + 1)) F} (hy : Uni y)
    (l : Fin (n + 1) → ℤ) (hB : Omg δ (‖π.val‖ ^ j) (y * dg fun i => π ^ l i)) :
    (∀ i, 0 ≤ l i) ∧ ∑ i, l i = j ∧ l (Fin.last n) = 0 := by
  have h0 : 0 < ‖π.val‖ := norm_pos_iff.2 π.ne_zero
  have dd : ∀ i, ‖(y * dg fun i => π ^ l i).val i i‖ = ‖π.val‖ ^ l i := fun i => by
    rw [tri_apply, hy i i le_rfl, if_pos rfl, one_mul, nz]
  refine ⟨fun i => z_nonneg h0 hπ (by rw [← dd]; exact hB.1 i i), ?_, ?_⟩
  · have := hB.2.2
    rw [tri_det π hy, ← zpow_natCast] at this
    exact z_inj h0 hπ this
  · have := hB.2.1 (Fin.last n)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have := norm_eq_one_of_norm_sub_one_lt₉ (this.trans_lt hδ)
    rw [dd, ← zpow_zero ‖π.val‖] at this
    exact z_inj h0 hπ this

theorem unipotent_mul_diagonal_last_row_apply {n : ℕ} (π : Fˣ) {y : GL (Fin (n + 1)) F} (hy : Uni y) (l : Fin (n + 1) → ℤ) (b : Fin (n + 1)) :
    (y * dg fun i => π ^ l i).val (Fin.last n) b = if b = Fin.last n then ((π ^ l (Fin.last n) : Fˣ) : F) else 0 := by
  rw [tri_apply, hy _ b (Fin.le_last b)]
  by_cases e : b = Fin.last n
  · subst e; simp
  · rw [if_neg (Ne.symm e), if_neg e, zero_mul]

theorem p2 {n : ℕ} (π : Fˣ) (hπ : ‖π.val‖ < 1) {δ c : ℝ} (hδ : δ < 1) {x y κ : GL (Fin (n + 1)) F} (l : Fin (n + 1) → ℤ)
    (hy : Uni y) (hκ : IntegralMatrixGroup κ) (hx : Omg δ c x) (e : x = y * (dg fun i => π ^ l i) * κ) :
    Omg δ c (y * dg fun i => π ^ l i) ∧ CongruenceMatrixGroup δ ((y * dg fun i => π ^ l i)⁻¹ * x) := by
  have h0 : 0 < ‖π.val‖ := norm_pos_iff.2 π.ne_zero
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (hx.2.1 0)
  have iB : HasIntegralEntries₆ (y * dg fun i => π ^ l i).val := by
    have : y * (dg fun i => π ^ l i) = x * κ⁻¹ := by rw [e]; group
    rw [this]; exact hx.1.mul hκ.2
  have row : ∀ b, x.val (Fin.last n) b = ((π ^ l (Fin.last n) : Fˣ) : F) * κ.val (Fin.last n) b := fun b => by
    rw [e, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · rw [unipotent_mul_diagonal_last_row_apply π hy, if_pos rfl]
    · intro c _ hc; rw [unipotent_mul_diagonal_last_row_apply π hy, if_neg hc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have x1 : ‖x.val (Fin.last n) (Fin.last n)‖ = 1 := by
    have := hx.2.1 (Fin.last n)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    exact norm_eq_one_of_norm_sub_one_lt₉ (this.trans_lt hδ)
  have p1 : ‖((π ^ l (Fin.last n) : Fˣ) : F)‖ ≤ 1 := by
    have := iB (Fin.last n) (Fin.last n)
    rwa [unipotent_mul_diagonal_last_row_apply π hy, if_pos rfl] at this
  have p1' : ‖((π ^ l (Fin.last n) : Fˣ) : F)‖ = 1 := by
    refine le_antisymm p1 ?_
    rw [row, norm_mul] at x1
    calc (1 : ℝ) = _ := x1.symm
      _ ≤ ‖((π ^ l (Fin.last n) : Fˣ) : F)‖ * 1 := mul_le_mul_of_nonneg_left (hκ.1 _ _) (norm_nonneg _)
      _ = _ := mul_one _
  have l0 : l (Fin.last n) = 0 := by
    rw [nz, ← zpow_zero ‖π.val‖] at p1'
    exact z_inj h0 hπ p1'
  have ek : (y * dg fun i => π ^ l i)⁻¹ * x = κ := by rw [e]; group
  refine ⟨⟨iB, fun b => ?_, ?_⟩, ?_⟩
  · rw [Matrix.sub_apply, unipotent_mul_diagonal_last_row_apply π hy, l0, Matrix.one_apply]
    by_cases eb : b = Fin.last n
    · rw [if_pos eb, if_pos eb.symm]; simpa using d0
    · rw [if_neg eb, if_neg (Ne.symm eb)]; simpa using d0
  · have := hx.2.2
    rw [e, Units.val_mul, Matrix.det_mul, norm_mul, hκ.det, mul_one] at this
    exact this
  · rw [ek]
    refine ⟨hκ, fun b => ?_⟩
    have := hx.2.1 b
    rw [Matrix.sub_apply, row, l0] at this
    rw [Matrix.sub_apply]
    simpa using this

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
