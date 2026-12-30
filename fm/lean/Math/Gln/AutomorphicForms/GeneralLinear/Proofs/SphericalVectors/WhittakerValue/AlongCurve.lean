import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue

open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolynomialsAlongCurves
open GeneralLinearForms.SphericalVectors GeneralLinearForms.GammaMultiplicativity

variable {n : ℕ}

def PP (u : Fin n → Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, ∏ j : Fin n with i < j, (1 - C (u i j) * X ^ (j.val - i.val))

theorem eval_PP_eq_prod_one_sub_mul_pow (u : Fin n → Fin n → ℂ) (T : ℂ) :
    (PP u).eval T = ∏ i : Fin n, ∏ j : Fin n with i < j, (1 - u i j * T ^ (j.val - i.val)) := by
  simp [PP, eval_prod]

theorem eval_zero_PP_eq_one (u : Fin n → Fin n → ℂ) : (PP u).eval 0 = 1 := by
  rw [eval_PP_eq_prod_one_sub_mul_pow]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  have hij : i.val < j.val := (Finset.mem_filter.1 hj).2
  rw [zero_pow (by omega)]; simp

theorem one_lt_norm_of_mem_roots_PP (u : Fin n → Fin n → ℂ) (Q : ℝ) (hQ : 1 < Q) (hu : ∀ i j, ‖u i j‖ = Q⁻¹) :
    ∀ z ∈ (PP u).roots, 1 < ‖z‖ := by
  intro z hz
  have h0 : (PP u).eval z = 0 := (mem_roots'.1 hz).2
  rw [eval_PP_eq_prod_one_sub_mul_pow] at h0
  obtain ⟨i, -, h1⟩ := Finset.prod_eq_zero_iff.1 h0
  obtain ⟨j, -, h2⟩ := Finset.prod_eq_zero_iff.1 h1
  by_contra hc
  have hc' : ‖z‖ ≤ 1 := not_lt.1 hc
  have h3 : u i j * z ^ (j.val - i.val) = 1 := (sub_eq_zero.1 h2).symm
  have h4 : ‖u i j * z ^ (j.val - i.val)‖ = 1 := by rw [h3]; simp
  rw [norm_mul, norm_pow, hu] at h4
  have h5 : ‖z‖ ^ (j.val - i.val) ≤ 1 := pow_le_one₀ (norm_nonneg _) hc'
  have h6 : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ
  have h7 : 0 < Q⁻¹ := by positivity
  nlinarith

theorem Pp_along_curve_eq_eval_PP (Q : ℂ) (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (T : ℂ) (hT : T ≠ 0) :
    PositiveRootProduct Q (fun i => x i * T ^ (-(i.val : ℤ))) = (PP fun i j => x i / (Q * x j)).eval T := by
  rw [eval_PP_eq_prod_one_sub_mul_pow, PositiveRootProduct]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  have hij : i.val < j.val := (Finset.mem_filter.1 hj).2
  have e : T ^ (j.val - i.val) = T ^ (-(i.val : ℤ)) / T ^ (-(j.val : ℤ)) := by
    rw [← zpow_sub₀ hT, ← zpow_natCast]; congr 1; omega
  rw [e]
  congr 1
  rw [div_mul_div_comm, mul_assoc]

theorem Pm_along_curve_eq_eval_PP_inv (Q : ℂ) (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (T : ℂ) (hT : T ≠ 0) :
    NegativeRootProduct Q (fun i => x i * T ^ (-(i.val : ℤ))) = (PP fun i j => x j / (Q * x i)).eval T⁻¹ := by
  rw [eval_PP_eq_prod_one_sub_mul_pow, NegativeRootProduct]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  have hij : i.val < j.val := (Finset.mem_filter.1 hj).2
  have e : T⁻¹ ^ (j.val - i.val) = T ^ (-(j.val : ℤ)) / T ^ (-(i.val : ℤ)) := by
    rw [← zpow_sub₀ hT, ← zpow_natCast, inv_zpow, ← zpow_neg]; congr 1; omega
  rw [e]
  congr 1
  rw [div_mul_div_comm, mul_assoc]

theorem main : St_curve → St_rev → LiouvilleTypeTheorem → CasselmanShalikaUnitTorus := by
  intro hcv hrv hli n Q Ω K₀ hQ hC hFE x hx
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by have := hx i; rw [h] at this; simp at this
  obtain ⟨hsc, hR⟩ := hcv n Ω K₀ hC
  obtain ⟨R, hR0, hRT⟩ := hR x hx0
  obtain ⟨R', hR0', hRT'⟩ := hR (x ∘ Fin.rev) (fun i => hx0 _)
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hn : ∀ i j, ‖x i / ((Q : ℂ) * x j)‖ = Q⁻¹ := by
    intro i j
    rw [norm_div, norm_mul, hx, hx, Complex.norm_real, Real.norm_of_nonneg hQ0.le]; simp
  have key := hli R R' (PP fun i j => x i / ((Q : ℂ) * x j)) (PP fun i j => x j / ((Q : ℂ) * x i)) K₀
    hR0 hR0' (eval_zero_PP_eq_one _) (eval_zero_PP_eq_one _) (one_lt_norm_of_mem_roots_PP _ Q hQ fun i j => hn i j)
    (one_lt_norm_of_mem_roots_PP _ Q hQ fun i j => hn j i) ?_
  · have h1 := hRT 1 one_ne_zero
    have h2 := Pp_along_curve_eq_eval_PP (Q : ℂ) x hx0 1 one_ne_zero
    simp only [one_zpow, mul_one] at h1 h2
    rw [h1, h2, key]; simp
  · intro T hT
    have hβ : (fun i => x i * T ^ (-(i.val : ℤ))) ∈ Tor n := fun i => mul_ne_zero (hx0 i) (zpow_ne_zero _ hT)
    have h := hrv n Q Ω hFE _ hβ
    rw [Pp_along_curve_eq_eval_PP _ x hx0 T hT, Pm_along_curve_eq_eval_PP_inv _ x hx0 T hT, hRT T hT] at h
    rw [h, ← hRT' T⁻¹ (inv_ne_zero hT)]
    congr 1
    have hβ' : (fun i => (x ∘ Fin.rev) i * T⁻¹ ^ (-(i.val : ℤ))) ∈ Tor n :=
      fun i => mul_ne_zero (hx0 _) (zpow_ne_zero _ (inv_ne_zero hT))
    rw [← hsc _ hβ' (T ^ (-((n : ℤ) - 1))) (zpow_ne_zero _ hT)]
    congr 1
    funext i
    have hi := i.isLt
    simp only [Function.comp, Fin.val_rev]
    rw [inv_zpow, ← zpow_neg, mul_left_comm, ← zpow_add₀ hT]
    congr 2
    push_cast [Nat.cast_sub (show i.val + 1 ≤ n by omega)]
    ring

end GeneralLinearForms.Proofs₂.PolynomialsAlongCurves
