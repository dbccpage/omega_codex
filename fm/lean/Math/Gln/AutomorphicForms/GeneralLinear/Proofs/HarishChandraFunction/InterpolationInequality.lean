import Gln.AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.MinorBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Iwasawa.ModulusExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.PermutationMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.ModulusReversal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet.BruhatCellMinorBound

variable {K : Type} [NormedField K] {n : ℕ}

def E (t : Fin n → Kˣ) : ℝ := ∏ i, ∏ j, min 1 (‖(t i).val‖ / ‖(t j).val‖)

theorem mpos (t : Fin n → Kˣ) (i j : Fin n) : 0 < min 1 (‖(t i).val‖ / ‖(t j).val‖) := lt_min one_pos (div_pos (npos t i) (npos t j))
theorem E_pos (t : Fin n → Kˣ) : 0 < E t := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => mpos t i j
theorem E_le1 (t : Fin n → Kˣ) : E t ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (Finset.prod_pos fun j _ => mpos t i j).le) fun i _ =>
    Finset.prod_le_one₀ (fun j _ => (mpos t i j).le) fun _ _ => min_le_left _ _
theorem prod_le_term {ι : Type} [Fintype ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (i : ι) : ∏ j, f j ≤ f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (h0 i) (Finset.prod_le_one₀ (fun j _ => h0 j) fun j _ => h1 j)
theorem E_le (t : Fin n → Kˣ) (i j : Fin n) : E t ≤ ‖(t i).val‖ / ‖(t j).val‖ :=
  ((prod_le_term _ (fun i => (Finset.prod_pos fun j _ => mpos t i j).le) (fun i =>
    Finset.prod_le_one₀ (fun j _ => (mpos t i j).le) fun _ _ => min_le_left _ _) i).trans
    (prod_le_term _ (fun j => (mpos t i j).le) (fun _ => min_le_left _ _) j)).trans (min_le_right _ _)
theorem E_perm (t : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) : E (t ∘ σ) = E t := by
  unfold E
  rw [← Equiv.prod_comp σ fun i => ∏ j, min 1 (‖(t i).val‖ / ‖(t j).val‖)]
  exact Finset.prod_congr rfl fun i _ => Equiv.prod_comp σ fun j => min 1 (‖(t (σ i)).val‖ / ‖(t j).val‖)

theorem modulusHalf_sq_eq_prod_norm_div (t : Fin n → Kˣ) : dh t ^ 2 = ∏ i, ∏ j, if i < j then ‖(t i).val‖ / ‖(t j).val‖ else 1 := by
  have e1 : ∏ i : Fin n, ∏ j : Fin n, (if i < j then ‖(t i).val‖ else 1) = ∏ a : Fin n, ‖(t a).val‖ ^ (n - 1 - a.val) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Fin.card_Ioi]
    congr 2; ext; simp
  have e2 : ∏ i : Fin n, ∏ j : Fin n, (if i < j then ‖(t j).val‖ else 1) = ∏ a : Fin n, ‖(t a).val‖ ^ a.val := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Fin.card_Iio]
    congr 2; ext; simp
  have e3 : ∀ i j : Fin n, (if i < j then ‖(t i).val‖ / ‖(t j).val‖ else 1) =
      (if i < j then ‖(t i).val‖ else 1) / (if i < j then ‖(t j).val‖ else 1) := fun i j => by split_ifs <;> simp
  simp only [e3, Finset.prod_div_distrib]
  rw [e1, e2, r2, ← r1]
  have : 0 < ∏ a : Fin n, ‖(t a).val‖ ^ a.val := Finset.prod_pos fun a _ => pow_pos (npos t a) _
  field_simp

theorem sqrt_le_modulusHalf_comp_perm (t : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) : √(E t) ≤ dh (t ∘ σ) := by
  rw [← E_perm t σ, Real.sqrt_le_left (ModulusCharacterTriangular.torusModulus_pos _).le, modulusHalf_sq_eq_prod_norm_div]
  refine Finset.prod_le_prod₀ (fun i _ => (Finset.prod_pos fun j _ => mpos _ i j).le) fun i _ =>
    Finset.prod_le_prod₀ (fun j _ => (mpos _ i j).le) fun j _ => ?_
  split_ifs
  exacts [min_le_right _ _, min_le_left _ _]

theorem E_sort (t : Fin n → Kˣ) : ∃ σ : Equiv.Perm (Fin n), dh (t ∘ σ) = √(E t) := by
  refine ⟨Tuple.sort fun i => ‖(t i).val‖, ?_⟩
  have hm := Tuple.monotone_sort fun i => ‖(t i).val‖
  rw [← E_perm t (Tuple.sort fun i => ‖(t i).val‖), eq_comm, Real.sqrt_eq_iff_eq_sq (E_pos _).le (ModulusCharacterTriangular.torusModulus_pos _).le, modulusHalf_sq_eq_prod_norm_div]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h
  · exact min_eq_right ((div_le_one (npos _ j)).2 (hm h.le))
  · exact min_eq_left ((one_le_div (npos _ j)).2 (hm (not_lt.1 h)))

theorem rpow_le_rpow_of_max_inv_le {x X r s : ℝ} (hx : 0 < x) (h : max x x⁻¹ ≤ X) (hr : |r| ≤ s) : x ^ r ≤ X ^ s := by
  have h1 : 1 ≤ X := by
    rcases le_total 1 x with a | a
    · exact a.trans ((le_max_left _ _).trans h)
    · exact ((one_le_inv₀ hx).2 a).trans ((le_max_right _ _).trans h)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hr)
  rcases le_total 0 r with a | a
  · rw [abs_of_nonneg a]; exact Real.rpow_le_rpow hx.le ((le_max_left _ _).trans h) a
  · rw [abs_of_nonpos a, ← neg_neg r, Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, neg_neg]
    exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans h) (by linarith)

theorem dh_le_pow_of_max_le (t : Fin n → Kˣ) (X : ℝ) (h : ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ X) : dh t ≤ X ^ (n * n) := by
  calc dh t ≤ ∏ _i : Fin n, X ^ (n : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (npos t i) _).le) fun i _ => rpow_le_rpow_of_max_inv_le (npos t i) (h i) ?_
        have h1 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.2
        have h2 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_natCast, pow_mul]

theorem dh_const_eq_one (c : Kˣ) : dh (fun _ : Fin n => c) = 1 := by
  have h := modulusHalf_sq_eq_prod_norm_div (fun _ : Fin n => c)
  have h0 : ‖c.val‖ ≠ 0 := norm_ne_zero_iff.2 c.ne_zero
  simp only [div_self h0, ite_self, Finset.prod_const_one] at h
  exact (pow_eq_one_iff_of_nonneg (ModulusCharacterTriangular.torusModulus_pos _).le two_ne_zero).1 h

theorem mul_diagonal_const_comm (c : Kˣ) (g : GL (Fin n) K) : g * dg (fun _ => c) = dg (fun _ => c) * g := by
  apply Units.ext
  ext a b
  simp [dg, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem mix {D b C u X l θ d : ℝ} {N : ℕ} (hD : 0 < D) (hb : 0 < b) (hC : 0 < C) (hu : 0 < u) (hX : 0 < X) (hd : 0 ≤ d) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (h1 : D * b ≤ C * u) (h2 : D ≤ (X / u ^ 2) ^ N) (hl : l - 2 * N * (1 - l) = θ) :
    D ^ d ≤ (C ^ (l * d) * X ^ (N * (1 - l) * d)) * u ^ (d * θ) * b ^ (-(l * d)) := by
  have a1 := Real.log_le_log (by positivity) h1
  have a2 := Real.log_le_log hD h2
  rw [Real.log_mul hD.ne' hb.ne', Real.log_mul hC.ne' hu.ne'] at a1
  rw [Real.log_pow, Real.log_div hX.ne' (by positivity), Real.log_pow] at a2
  simp only [Real.rpow_def_of_pos, hD, hb, hC, hu, hX, ← Real.exp_add, Real.exp_le_exp]
  have b1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg l0 hd)
  have b2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sub_nonneg.2 l1) hd)
  rw [← hl]
  push_cast at b2
  linarith

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
