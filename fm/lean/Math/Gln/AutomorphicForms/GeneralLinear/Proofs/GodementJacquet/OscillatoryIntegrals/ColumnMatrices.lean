import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n l : ℕ}

def ext (ξ : Fin l → ℝ) (b : Fin n) : ℝ := if h : b.val < l then ξ ⟨b, h⟩ else 0
def singleRowMatrix₃ (l : ℕ) (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := of fun a b => if a.val + 1 = l then w b else 0
def rowReplacedIdentity₂ (l : ℕ) (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := of fun a b => if a.val + 1 = l then w b else if a = b then 1 else 0
def inverseRowEntry (p0 : Fin l) (ξ : Fin l → ℝ) (b : Fin n) : ℝ := if b.val + 1 = l then (ξ p0)⁻¹ else -ext ξ b * (ξ p0)⁻¹
def e0 (l : ℕ) : Fin l → ℝ := fun a => if a.val + 1 = l then 1 else 0

section
variable (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l)
include hL

theorem sum_mul_ite_succ_eq (f : Fin n → ℝ) (t : ℝ) : ∑ c : Fin n, f c * (if c.val + 1 = l then t else 0) = f L * t := by
  rw [Finset.sum_eq_single L]
  · rw [if_pos hL]
  · intro c _ hc
    have : ¬ c.val + 1 = l := fun h => hc (Fin.ext (by omega))
    rw [if_neg this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ L) h

theorem rowReplacedIdentity_mul_apply (u : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (rowReplacedIdentity₂ l u * N) a b = if a.val + 1 = l then ∑ c, u c * N c b else N a b := by
  rw [Matrix.mul_apply]
  by_cases ha : a.val + 1 = l
  · simp [rowReplacedIdentity₂, ha]
  · simp [rowReplacedIdentity₂, ha]

theorem rowReplacedIdentity_mul_singleRowMatrix (u v : Fin n → ℝ) : rowReplacedIdentity₂ l u * singleRowMatrix₃ l v = u L • singleRowMatrix₃ l v := by
  ext a b
  rw [rowReplacedIdentity_mul_apply L hL]
  by_cases ha : a.val + 1 = l
  · simp only [ha, if_true, singleRowMatrix₃, of_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mul_ite_succ_eq L hL u (v b)
  · simp [singleRowMatrix₃, ha]

theorem rowReplacedIdentity_mul_rowReplacedIdentity_apply (u v : Fin n → ℝ) (a b : Fin n) : (rowReplacedIdentity₂ l u * rowReplacedIdentity₂ l v) a b =
    if a.val + 1 = l then u L * v b + (if b.val + 1 = l then 0 else u b) else if a = b then 1 else 0 := by
  rw [rowReplacedIdentity_mul_apply L hL]
  by_cases ha : a.val + 1 = l
  · simp only [ha, if_true]
    have : ∀ c, u c * rowReplacedIdentity₂ l v c b = u c * (if c.val + 1 = l then v b else 0) +
        (if c = b then (if b.val + 1 = l then 0 else u b) else 0) := by
      intro c
      by_cases hc : c.val + 1 = l <;> by_cases hcb : c = b
      · subst hcb; simp [rowReplacedIdentity₂, hc]
      · simp [rowReplacedIdentity₂, hc, hcb]
      · subst hcb; simp [rowReplacedIdentity₂, hc]
      · simp [rowReplacedIdentity₂, hc, hcb]
    simp only [this, Finset.sum_add_distrib, sum_mul_ite_succ_eq L hL u (v b)]
    simp
  · simp [rowReplacedIdentity₂, ha]

theorem mul_row_mul_apply (P Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (c d : Fin n) :
    (P * singleRowMatrix₃ l v * Q) c d = ∑ e, P c L * Q e d * v e := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply]
  simp only [singleRowMatrix₃, of_apply]
  rw [sum_mul_ite_succ_eq L hL (fun a => P c a) (v e)]; ring

include hp
theorem ext_L (ξ : Fin l → ℝ) : ext ξ L = ξ p0 := by
  have h : L.val < l := by omega
  have : (⟨L.val, h⟩ : Fin l) = p0 := Fin.ext (by show L.val = p0.val; omega)
  rw [ext, dif_pos h, this]

theorem inv1 (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : rowReplacedIdentity₂ l (ext ξ : Fin n → ℝ) * rowReplacedIdentity₂ l (inverseRowEntry p0 ξ) = 1 := by
  ext a b
  rw [rowReplacedIdentity_mul_rowReplacedIdentity_apply L hL, ext_L L hL p0 hp, one_apply]
  by_cases ha : a.val + 1 = l <;> by_cases hb : b.val + 1 = l
  · have : a = b := Fin.ext (by omega)
    simp [ha, hb, inverseRowEntry, this, h0]
  · have : a ≠ b := fun e => hb (e ▸ ha)
    simp only [ha, hb, inverseRowEntry, this, if_true, if_false]
    field_simp; ring
  · simp [ha]
  · simp [ha]

def gu (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : GL (Fin n) ℝ :=
  ⟨rowReplacedIdentity₂ l (ext ξ), rowReplacedIdentity₂ l (inverseRowEntry p0 ξ), inv1 L hL p0 hp ξ h0, _root_.mul_eq_one_comm.1 (inv1 L hL p0 hp ξ h0)⟩

theorem gam_eq (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : gam n l ξ = gu L hL p0 hp ξ h0 := by
  have hu : IsUnit (rwM n l ξ) := (gu L hL p0 hp ξ h0).isUnit
  rw [gam, dif_pos hu]
  exact Units.ext (IsUnit.unit_spec hu)

theorem gam_val (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : (gam n l ξ).val = rowReplacedIdentity₂ l (ext ξ) := by
  rw [gam_eq L hL p0 hp ξ h0]; rfl
theorem gam_inv (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : ((gam n l ξ)⁻¹).val = rowReplacedIdentity₂ l (inverseRowEntry p0 ξ) := by
  rw [gam_eq L hL p0 hp ξ h0]; rfl

omit hL
theorem box (ξ : Fin l → ℝ) (h : ‖ξ - e0 l‖ ≤ 1 / 2) : 1 / 2 ≤ ξ p0 ∧ ∀ b, |ξ b| ≤ 3 / 2 := by
  have h1 : ∀ b, |ξ b - e0 l b| ≤ 1 / 2 := fun b => (norm_le_pi_norm (ξ - e0 l) b).trans h
  refine ⟨?_, fun b => ?_⟩
  · have := h1 p0
    rw [e0, if_pos hp, abs_le] at this
    linarith [this.1]
  · have := h1 b
    rw [abs_le] at this ⊢
    by_cases hb : b.val + 1 = l
    · rw [e0, if_pos hb] at this; constructor <;> linarith [this.1, this.2]
    · rw [e0, if_neg hb] at this; constructor <;> linarith [this.1, this.2]

theorem ext_le (ξ : Fin l → ℝ) (h : ‖ξ - e0 l‖ ≤ 1 / 2) (b : Fin n) : |ext ξ b| ≤ 3 / 2 := by
  unfold ext
  split_ifs
  · exact (box p0 hp ξ h).2 _
  · simp; norm_num

theorem abs_inverseRowEntry_le_three (ξ : Fin l → ℝ) (h : ‖ξ - e0 l‖ ≤ 1 / 2) (b : Fin n) : |inverseRowEntry p0 ξ b| ≤ 3 := by
  have h1 := (box p0 hp ξ h).1
  have h2 : |(ξ p0)⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc (ξ p0)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  unfold inverseRowEntry
  split_ifs
  · linarith
  · rw [abs_mul, abs_neg]
    calc |ext ξ b| * |(ξ p0)⁻¹| ≤ 3 / 2 * 2 := mul_le_mul (ext_le p0 hp ξ h b) h2 (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num
end

theorem norm_rowReplacedIdentity_apply_le (w : Fin n → ℝ) (h : ∀ b, |w b| ≤ 3) (a b : Fin n) : ‖rowReplacedIdentity₂ l w a b‖ ≤ 3 := by
  simp only [rowReplacedIdentity₂, of_apply, Real.norm_eq_abs]
  split_ifs
  · exact h b
  · simp
  · simp

theorem norm_mul_apply_le_of_norm_apply_le (P Q : Matrix (Fin n) (Fin n) ℝ) (p q : ℝ) (hq : 0 ≤ p) (hP : ∀ a b, ‖P a b‖ ≤ p) (hQ : ∀ a b, ‖Q a b‖ ≤ q) (a b : Fin n) :
    ‖(P * Q) a b‖ ≤ n * (p * q) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖P a c * Q c b‖ ≤ ∑ _c : Fin n, p * q := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]; exact mul_le_mul (hP a c) (hQ c b) (norm_nonneg _) hq
    _ = n * (p * q) := by simp

theorem col_le (x : Fin l → ℝ) (a b : Fin n) : ‖(col l x : GL (Fin n) ℝ).val a b‖ ≤ 1 + ‖x‖ := by
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · split_ifs
    · exact norm_le_pi_norm x _
    · simp

theorem col_le' (x : Fin l → ℝ) (a b : Fin n) : ‖((col l x : GL (Fin n) ℝ)⁻¹).val a b‖ ≤ 1 + ‖x‖ := by
  rw [GeneralLinearForms.Proofs₂.MatrixMapContinuity.col_inv]
  have := col_le (n := n) (-x) a b
  rwa [norm_neg] at this

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
