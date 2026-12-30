import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.BoundedMultiplier
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
namespace Core
variable (C : Core)

lemma Pap_hasSum (κ : ℤ → ℂ) (X : ℤ → ℤ → ℂ) (y : ℤ → ℂ) (k : ℤ)
    (h : ∀ t' ∈ C.II, HasSum (fun m => κ m * X (k + m) t') (y t')) (t : ℤ) :
    HasSum (fun m => κ m * Pap C.II C.P (X (k + m)) t) (Pap C.II C.P y t) := by
  have := hasSum_sum (fun t' ht' => (h t' ht').mul_left (C.P t t'))
  have key : (fun m => κ m * Pap C.II C.P (X (k + m)) t) = (fun b => ∑ i ∈ C.II, C.P t i * (κ b * X (k + b) i)) := by
    funext m
    unfold Pap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [key]; exact this

lemma nv_sub_comm₂ (a b : ℤ → ℂ) : nv C.II (fun t => a t - b t) = nv C.II (fun t => b t - a t) := by
  unfold nv; congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [norm_sub_rev]

section chain2
variable (Z : ℝ) (hZ : 0 ≤ Z) (hxa : ∀ j, nv C.II (C.vl C.xa j) ≤ PolynomialGrowthWeight C.n C.L j * (Z + C.τ))
include hZ hxa

lemma left : ∀ k, nv C.II (fun t => Pap C.II C.P (C.vl C.xa k) t - C.vl C.xa k t) ≤ PolynomialGrowthWeight C.n C.L k * C.S * C.Δ Z := by
  intro k
  refine conv_bd C.II C.n C.L C.κa C.S C.hκa.1 C.hκa.2
    (fun j => fun t => Pap C.II C.P (C.vl C.x3 j) t - C.vl C.x3 j t) _ (C.Δ_nonneg Z hZ hxa) (C.δb Z hZ hxa) k _ ?_
  intro t ht
  have h1 : ∀ t' ∈ C.II, HasSum (fun m => C.κa m * C.vl C.x3 (k + m) t') (C.vl C.xa k t') :=
    fun t' ht' => C.hs_l C.κa C.x3 C.xa k t' (C.h2 t' ht' k)
  have := (C.Pap_hasSum C.κa (C.vl C.x3) (C.vl C.xa k) k h1 t).sub (h1 t ht)
  have key : (fun m => C.κa m * (fun j => fun t => Pap C.II C.P (C.vl C.x3 j) t - C.vl C.x3 j t) (k + m) t) =
      (fun b => C.κa b * Pap C.II C.P (C.vl C.x3 (k + b)) t - C.κa b * C.vl C.x3 (k + b) t) := by
    funext m; ring
  rw [key]; exact this

lemma right_in (j : ℤ) (hj : |(j : ℝ)| ≤ C.R) :
    nv C.II (Pap C.II C.P (C.vl (fun t j => (C.lowKernel t j + C.highKernel t j) * C.x3 t j) j)) ≤ PolynomialGrowthWeight C.n C.L j * C.Γ Z := by
  set v := C.vl C.x3 j
  have hsplit : Pap C.II C.P (C.vl (fun t j => (C.lowKernel t j + C.highKernel t j) * C.x3 t j) j) =
      fun t => Pap C.II C.P (fun s => C.lowKernel s j * v s) t + Pap C.II C.P (fun s => C.highKernel s j * v s) t := by
    funext t; simp only [Pap, v, vl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [hsplit]
  refine (finsetNorm_add_le _ _ _).trans ?_
  have hin := C.hin j hj
  have hv := C.x3b Z hZ hxa j
  have hδ := C.δb Z hZ hxa j
  have hqh : nv C.II (Pap C.II C.P (fun s => C.highKernel s j * v s)) ≤ C.p3 * (C.qh * nv C.II v) :=
    (Pap_le _ _ _).trans (mul_le_mul C.hp3 (finsetNorm_mul_le _ _ _ _ C.hqh fun t ht => (hin.1 t ht).2.1)
      (finsetNorm_nonneg _ _) C.p3_nonneg)
  have hql : nv C.II (Pap C.II C.P (fun s => C.lowKernel s j * v s)) ≤
      C.sb * nv C.II v + C.p3 * (C.qb * nv C.II (fun s => Pap C.II C.P v s - v s)) := by
    rw [Pap_mul_eq_Pap_sand_add]
    refine (finsetNorm_add_le _ _ _).trans (add_le_add ?_ ?_)
    · exact (Pap_le _ _ _).trans (mul_le_mul_of_nonneg_right hin.2 (finsetNorm_nonneg _ _))
    · refine (Pap_le _ _ _).trans (mul_le_mul C.hp3 ?_ (finsetNorm_nonneg _ _) C.p3_nonneg)
      refine (finsetNorm_mul_le _ _ _ _ C.hqb fun t ht => (hin.1 t ht).1).trans ?_
      rw [C.nv_sub_comm₂]
  have hM := C.zero_le_Mx Z hZ hxa
  have hΔ := C.Δ_nonneg Z hZ hxa
  have hp := C.p3_nonneg
  have hW := Wt_pos C.n C.L j
  unfold Γ
  have e1 : C.p3 * (C.qh * nv C.II v) ≤ C.p3 * C.qh * (PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hv (mul_nonneg hp C.hqh)
  have e2 : C.sb * nv C.II v ≤ C.sb * (PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ)) := mul_le_mul_of_nonneg_left hv C.hsb
  have e3 : C.p3 * (C.qb * nv C.II (fun s => Pap C.II C.P v s - v s)) ≤ C.p3 * C.qb * (PolynomialGrowthWeight C.n C.L j * C.Δ Z) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (mul_nonneg hp C.hqb)
  have : C.sb * (PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ)) + C.p3 * C.qb * (PolynomialGrowthWeight C.n C.L j * C.Δ Z) +
      C.p3 * C.qh * (PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ)) =
      PolynomialGrowthWeight C.n C.L j * ((C.sb + C.p3 * C.qh) * (C.Mx Z + C.τ) + C.p3 * C.qb * C.Δ Z) := by ring
  linarith

lemma Γ_nonneg : 0 ≤ C.Γ Z := by
  have hM := C.zero_le_Mx Z hZ hxa; have hΔ := C.Δ_nonneg Z hZ hxa; have hp := C.p3_nonneg
  have := C.hτ0; have := C.hsb; have := C.hqh; have := C.hqb
  unfold Γ; positivity

lemma right_all : ∀ j, nv C.II (Pap C.II C.P (C.vl (fun t j => (C.lowKernel t j + C.highKernel t j) * C.x3 t j) j)) ≤
    PolynomialGrowthWeight C.n C.L j * (C.Γ Z + C.τ) := by
  refine C.tail _ _ (C.Γ_nonneg Z hZ hxa) (fun j hj => C.right_in Z hZ hxa j hj) (fun j => ?_)
  have h1 := C.nv_vl_le_Big (fun t j => (C.lowKernel t j + C.highKernel t j) * C.x3 t j) j fun t ht => (C.norms_le_uniformBound t ht j).2.2.2.2.2.2
  have h2 := (Pap_le C.II C.P _).trans (mul_le_mul C.hp3 h1 (finsetNorm_nonneg _ _) C.p3_nonneg)
  have := C.big_nonneg
  nlinarith

lemma s11 (k : ℤ) (hk : |(k : ℝ)| ≤ C.R) :
    ‖C.ss‖ * nv C.II (Pap C.II C.P (C.vl C.xa k)) ≤ PolynomialGrowthWeight C.n C.L k * C.S * (C.Γ Z + C.τ) + C.p3 * C.e' := by
  have hy : ∀ t' ∈ C.II, HasSum (fun m => C.κa m * C.vl (fun t j => (C.lowKernel t j + C.highKernel t j) * C.x3 t j) (k + m) t')
      (C.vl C.y91 k t') :=
    fun t' ht' => C.hs_l C.κa _ C.y91 k t' (C.h91 t' ht' k hk).1
  have hc := conv_bd C.II C.n C.L C.κa C.S C.hκa.1 C.hκa.2 _ _
    (by have := C.Γ_nonneg Z hZ hxa; have := C.hτ0; positivity) (C.right_all Z hZ hxa) k _
    (fun t _ => C.Pap_hasSum C.κa _ (C.vl C.y91 k) k hy t)
  have hd : nv C.II (Pap C.II C.P (fun t => (C.l t : ℂ) * (C.ss * C.xa t k + C.y91 t k))) ≤ C.p3 * C.e' := by
    refine (Pap_le _ _ _).trans (mul_le_mul C.hp3 ?_ (finsetNorm_nonneg _ _) C.p3_nonneg)
    apply C.nv_le_sqrt_card_mul
    intro t ht
    rw [norm_mul]
    calc ‖(C.l t : ℂ)‖ * ‖C.ss * C.xa t k + C.y91 t k‖ ≤ 1 * C.e :=
          mul_le_mul (C.norm_l t) (C.h91 t ht k hk).2 (norm_nonneg _) zero_le_one
      _ = C.e := one_mul _
  have e : (fun t => C.ss * Pap C.II C.P (C.vl C.xa k) t) =
      fun t => Pap C.II C.P (fun t => (C.l t : ℂ) * (C.ss * C.xa t k + C.y91 t k)) t - Pap C.II C.P (C.vl C.y91 k) t := by
    funext t; simp only [Pap, vl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [← nv_const_mul, e]
  refine (nv_sub_le_add _ _ _).trans ?_
  linarith

end chain2

theorem main : ∃ Z, 0 ≤ Z ∧ 1 ≤ C.S * (Z + C.τ) ∧
    ‖C.ss‖ * Z ≤ C.S * (C.Γ Z + C.τ) + C.p3 * C.e' + ‖C.ss‖ * C.S * C.Δ Z := by
  obtain ⟨Z, hZ, hin, k₀, hk₀, heq⟩ := C.exists_Z
  have hxa := C.nv_vl_xa_le_Wt_mul_add Z hZ hin
  refine ⟨Z, hZ, C.one_le_mul_add_of_norm_bound Z hxa hZ, ?_⟩
  set v := C.vl C.xa k₀
  have hsplit : v = fun t => Pap C.II C.P v t - (Pap C.II C.P v t - v t) := by funext t; ring
  have h1 : nv C.II v ≤ nv C.II (Pap C.II C.P v) + nv C.II (fun t => Pap C.II C.P v t - v t) := by
    conv_lhs => rw [hsplit]
    exact nv_sub_le_add _ _ _
  have h2 := C.s11 Z hZ hxa k₀ hk₀
  have h3 := C.left Z hZ hxa k₀
  have hW := Wt_one C.n C.L k₀
  have hs : 0 ≤ ‖C.ss‖ := norm_nonneg _
  have hpe : 0 ≤ C.p3 * C.e' := mul_nonneg C.p3_nonneg (mul_nonneg (Real.sqrt_nonneg _) C.he)
  have key : PolynomialGrowthWeight C.n C.L k₀ * (‖C.ss‖ * Z) ≤
      PolynomialGrowthWeight C.n C.L k₀ * (C.S * (C.Γ Z + C.τ) + C.p3 * C.e' + ‖C.ss‖ * C.S * C.Δ Z) := by
    have a1 : ‖C.ss‖ * nv C.II v ≤ ‖C.ss‖ * nv C.II (Pap C.II C.P v) +
        ‖C.ss‖ * nv C.II (fun t => Pap C.II C.P v t - v t) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hs
    have a2 : ‖C.ss‖ * nv C.II (fun t => Pap C.II C.P v t - v t) ≤ ‖C.ss‖ * (PolynomialGrowthWeight C.n C.L k₀ * C.S * C.Δ Z) :=
      mul_le_mul_of_nonneg_left h3 hs
    rw [heq] at a1
    have a3 : C.p3 * C.e' ≤ PolynomialGrowthWeight C.n C.L k₀ * (C.p3 * C.e') := le_mul_of_one_le_left hpe hW
    nlinarith
  exact le_of_mul_le_mul_left key (Wt_pos _ _ _)

end Core
end ArtinGaloisProofs.CutoffOperatorEstimate
