import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.ResidueKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {K : Type} [NormedField K] {n : ℕ}

def IsIntegralUnimodular (g : Matrix (Fin n) (Fin n) K) : Prop := (∀ a b, ‖g a b‖ ≤ 1) ∧ ‖g.det‖ = 1
def T (Ξ : K →* ℂ) (x : Mx n K) : ℂ := if IsIntegralUnimodular (of x) then (Ξ (of x).det)⁻¹ else 0
def pr (x y : Mx n K) : K := ∑ a, ∑ b, x a b * y a b

theorem InM_add_and_norm_det_sub_le (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {x m : Matrix (Fin n) (Fin n) K} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hx : IsIntegralUnimodular x) (hm : ∀ a b, ‖m a b‖ ≤ r) :
    IsIntegralUnimodular (x + m) ∧ ‖(x + m).det - x.det‖ ≤ r := by
  have hi : ∀ a b, ‖(x + m) a b‖ ≤ 1 := fun a b => (hU _ _).trans (max_le (hx.1 a b) ((hm a b).trans hr.le))
  have hd := det_congr hU (x + m) x hi hx.1 r hr0 (fun a b => by simpa using hm a b)
  refine ⟨⟨hi, le_antisymm (det_int hU _ hi) ?_⟩, hd⟩
  by_contra hlt
  push Not at hlt
  have h1 : ‖x.det‖ ≤ max ‖x.det - (x + m).det‖ ‖(x + m).det‖ := by
    have := hU (x.det - (x + m).det) ((x + m).det)
    rwa [sub_add_cancel] at this
  rw [hx.2, norm_sub_rev] at h1
  exact absurd h1 (not_le.2 (max_lt (hd.trans_lt hr) hlt))

theorem det_ne_zero_of_InM {x : Matrix (Fin n) (Fin n) K} (hx : IsIntegralUnimodular x) : x.det ≠ 0 := by
  intro h; have := hx.2; rw [h, norm_zero] at this; exact zero_ne_one this

theorem T_add (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : ∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ r → Ξ a = 1)
    (x m : Mx n K) (hm : ∀ a b, ‖m a b‖ ≤ r) : T Ξ (x + m) = T Ξ x := by
  by_cases hx : IsIntegralUnimodular (of x)
  · obtain ⟨h1, h2⟩ := InM_add_and_norm_det_sub_le hU hr0 hr hx (m := of m) hm
    have hne := det_ne_zero_of_InM hx
    unfold T
    rw [if_pos hx, if_pos (show IsIntegralUnimodular (of (x + m)) from h1)]
    congr 1
    have e1 : (of x + of m).det = (of x).det * ((of x + of m).det / (of x).det) := by field_simp
    change Ξ (of x + of m).det = _
    rw [e1, map_mul, hA ((of x + of m).det / (of x).det) ?_ ?_, mul_one]
    · rw [norm_div, h1.2, hx.2, div_one]
    · have : (of x + of m).det / (of x).det - 1 = ((of x + of m).det - (of x).det) / (of x).det := by field_simp
      rw [this, norm_div, hx.2, div_one]; exact h2
  · unfold T
    rw [if_neg hx, if_neg]
    intro h
    apply hx
    have := (InM_add_and_norm_det_sub_le hU hr0 hr h (m := -of m) (fun a b => by simpa using hm a b)).1
    have e : of (x + m) + -of m = of x := by ext a b; simp
    rwa [e] at this

theorem InM_mul_of_InM (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {g x : Matrix (Fin n) (Fin n) K} (hg : IsIntegralUnimodular g) (hx : IsIntegralUnimodular x) : IsIntegralUnimodular (g * x) :=
  ⟨fun a b => by
    rw [Matrix.mul_apply]
    exact norm_sum_le_of_norm_add_le_max hU _ _ zero_le_one fun c _ => by rw [norm_mul]; exact mul_le_one₀ (hg.1 a c) (norm_nonneg _) (hx.1 c b),
   by rw [det_mul, norm_mul, hg.2, hx.2, mul_one]⟩

theorem InM_inv_of_InM (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {g : Matrix (Fin n) (Fin n) K} (hg : IsIntegralUnimodular g) : IsIntegralUnimodular g⁻¹ :=
  ⟨fun a b => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hg.2, inv_one, one_mul]
    exact adj_int hU g hg.1 a b,
   by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hg.2, inv_one]⟩

theorem inM_transpose {g : Matrix (Fin n) (Fin n) K} (hg : IsIntegralUnimodular g) : IsIntegralUnimodular gᵀ := ⟨fun a b => hg.1 b a, by rw [det_transpose]; exact hg.2⟩

theorem T_left (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) {g : Matrix (Fin n) (Fin n) K} (hg : IsIntegralUnimodular g) (x : Mx n K) :
    T Ξ (of.symm (g * of x)) = (Ξ g.det)⁻¹ * T Ξ x := by
  by_cases hx : IsIntegralUnimodular (of x)
  · unfold T
    rw [if_pos hx, if_pos (show IsIntegralUnimodular (of (of.symm (g * of x))) from InM_mul_of_InM hU hg hx)]
    change (Ξ (g * of x).det)⁻¹ = _
    rw [det_mul, map_mul, mul_inv]
  · unfold T
    rw [if_neg hx, if_neg, mul_zero]
    intro h
    apply hx
    change IsIntegralUnimodular (g * of x) at h
    have := InM_mul_of_InM hU (InM_inv_of_InM hU hg) h
    rwa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_InM hg))] at this

theorem matrixPairing_add_left (x m y : Mx n K) : pr (x + m) y = pr x y + pr m y := by
  simp [pr, add_mul, Finset.sum_add_distrib]

theorem matrixPairing_transpose_mul (g : Matrix (Fin n) (Fin n) K) (x y : Mx n K) : pr (of.symm (gᵀ * of x)) y = pr x (of.symm (g * of y)) := by
  simp only [pr, of_symm_apply, Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm))).trans ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

variable [MeasurableSpace K] (μ : Measure K)

def F (Ξ : K →* ℂ) (ψ : K → ℂ) (y : Mx n K) : ℂ := ∫ x, T Ξ x * conj (ψ (pr x y)) ∂muM μ n n

theorem F_add (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : ∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ r → Ξ a = 1)
    (ψ : K → ℂ) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (hIT : ∀ (m : Mx n K) (H : Mx n K → ℂ), ∫ x, H (x + m) ∂muM μ n n = ∫ x, H x ∂muM μ n n)
    (m y : Mx n K) (hm : ∀ a b, ‖m a b‖ ≤ r) : F μ Ξ ψ y = conj (ψ (pr m y)) * F μ Ξ ψ y := by
  unfold F
  rw [← integral_const_mul, ← hIT m]
  congr 1
  funext x
  rw [T_add hU Ξ hr0 hr hA x m hm, matrixPairing_add_left, hadd, map_mul]
  ring

theorem F_left (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) (ψ : K → ℂ)
    (hIL : ∀ g : Matrix (Fin n) (Fin n) K, ‖g.det‖ = 1 → ∀ H : Mx n K → ℂ, ∫ x, H (of.symm (g * of x)) ∂muM μ n n = ∫ x, H x ∂muM μ n n)
    {g : Matrix (Fin n) (Fin n) K} (hg : IsIntegralUnimodular g) (y y' : Mx n K) (hpt : ∀ x : Mx n K, IsIntegralUnimodular (of x) → ψ (pr (of.symm (g * of x)) y) = ψ (pr x y')) :
    F μ Ξ ψ y = (Ξ g.det)⁻¹ * F μ Ξ ψ y' := by
  unfold F
  rw [← integral_const_mul, ← hIL g hg.2]
  congr 1
  funext x
  rw [T_left hU Ξ hg]
  by_cases hx : IsIntegralUnimodular (of x)
  · rw [hpt x hx]; ring
  · simp [T, hx]

end GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
