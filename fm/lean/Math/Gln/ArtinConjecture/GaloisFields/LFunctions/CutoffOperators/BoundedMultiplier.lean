import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.VectorConvolution
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
namespace Core
variable (C : Core)

def IntegerRangeToRadius : Finset ℤ := Finset.Icc (-(⌊C.R⌋₊ : ℤ)) ⌊C.R⌋₊

lemma mem_Kfin_iff_abs_le (k : ℤ) : k ∈ C.IntegerRangeToRadius ↔ |(k : ℝ)| ≤ C.R := by
  unfold IntegerRangeToRadius
  rw [Finset.mem_Icc, ← abs_le]
  constructor
  · intro h
    have h1 : ((|k| : ℤ) : ℝ) ≤ ((⌊C.R⌋₊ : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h1
    exact h1.trans (Nat.floor_le C.hR)
  · intro h
    have : (k.natAbs : ℝ) ≤ C.R := by rw [Nat.cast_natAbs]; push_cast; exact h
    have h2 : k.natAbs ≤ ⌊C.R⌋₊ := Nat.le_floor this
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2

lemma exists_Z : ∃ Z : ℝ, 0 ≤ Z ∧ (∀ k : ℤ, |(k : ℝ)| ≤ C.R → nv C.II (C.vl C.xa k) ≤ PolynomialGrowthWeight C.n C.L k * Z) ∧
    ∃ k₀ : ℤ, |(k₀ : ℝ)| ≤ C.R ∧ nv C.II (C.vl C.xa k₀) = PolynomialGrowthWeight C.n C.L k₀ * Z := by
  have hne : C.IntegerRangeToRadius.Nonempty := ⟨0, (C.mem_Kfin_iff_abs_le 0).mpr (by simpa using C.hR)⟩
  obtain ⟨k₀, hk₀, hmax⟩ := C.IntegerRangeToRadius.exists_max_image (fun k => nv C.II (C.vl C.xa k) / PolynomialGrowthWeight C.n C.L k) hne
  refine ⟨nv C.II (C.vl C.xa k₀) / PolynomialGrowthWeight C.n C.L k₀, div_nonneg (finsetNorm_nonneg _ _) (Wt_pos _ _ _).le, ?_,
    k₀, (C.mem_Kfin_iff_abs_le k₀).mp hk₀, by field_simp [(Wt_pos C.n C.L k₀).ne']⟩
  intro k hk
  have := hmax k ((C.mem_Kfin_iff_abs_le k).mpr hk)
  rwa [div_le_iff₀ (Wt_pos _ _ _), mul_comm] at this

lemma finsetNorm_bounded_multiplier_le (q F : ℤ → ℤ → ℂ) (j : ℤ) (b : ℝ) (hb : 0 ≤ b) (hq : ∀ t ∈ C.II, ‖q t j‖ ≤ b) :
    nv C.II (C.vl (fun t j => q t j * F t j) j) ≤ b * nv C.II (C.vl F j) := by
  have e : C.vl (fun t j => q t j * F t j) j = fun t => q t j * C.vl F j t := by
    funext t; simp only [vl]; ring
  rw [e]; exact finsetNorm_mul_le C.II _ _ b hb hq

lemma nv_vl_xa_le_Wt_mul_add (Z : ℝ) (hZ : 0 ≤ Z) (hin : ∀ k : ℤ, |(k : ℝ)| ≤ C.R → nv C.II (C.vl C.xa k) ≤ PolynomialGrowthWeight C.n C.L k * Z) :
    ∀ j, nv C.II (C.vl C.xa j) ≤ PolynomialGrowthWeight C.n C.L j * (Z + C.τ) :=
  C.tail _ Z hZ hin fun j => (C.nv_vl_le_Big _ j fun t ht => (C.norms_le_uniformBound t ht j).1).trans C.big_le

lemma nv_singleton_le (v : ℤ → ℂ) : nv {C.t₀} v ≤ nv C.II v := by
  unfold nv
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using C.ht₀) (fun _ _ _ => sq_nonneg _)

lemma one_le_mul_add_of_norm_bound (Z : ℝ) (hxa : ∀ j, nv C.II (C.vl C.xa j) ≤ PolynomialGrowthWeight C.n C.L j * (Z + C.τ)) (hZ : 0 ≤ Z) :
    1 ≤ C.S * (Z + C.τ) := by
  have h := conv_bd {C.t₀} C.n C.L C.κχ C.S C.hκχ.1 C.hκχ.2 (C.vl C.xa) (Z + C.τ) (by linarith [C.hτ0])
    (fun j => (C.nv_singleton_le _).trans (hxa j)) 0 (fun _ => 1) (by
      intro t ht
      rw [Finset.mem_singleton] at ht; subst ht
      have := C.hχ
      simp only [vl, C.hl0, Complex.ofReal_one, one_mul]
      exact this)
  have h1 : nv {C.t₀} (fun _ => (1 : ℂ)) = 1 := by simp [nv]
  rw [h1] at h
  have h0 : PolynomialGrowthWeight C.n C.L 0 = 1 := by simp [PolynomialGrowthWeight]
  rw [h0, one_mul] at h
  exact h

section chain
variable (Z : ℝ) (hZ : 0 ≤ Z) (hxa : ∀ j, nv C.II (C.vl C.xa j) ≤ PolynomialGrowthWeight C.n C.L j * (Z + C.τ))
include hZ hxa

def a3 : ℝ := C.bε * (Z + C.τ)
def Mx : ℝ := C.S * (C.bε * C.S * (C.a3 Z + C.τ) + C.τ) + C.e'

lemma a3_nonneg : 0 ≤ C.a3 Z := mul_nonneg C.hbε (by linarith [C.hτ0])

lemma s3 : ∀ j, nv C.II (C.vl (fun t j => C.Bv t j * C.xa t j) j) ≤ PolynomialGrowthWeight C.n C.L j * (C.a3 Z + C.τ) := by
  refine C.tail _ (C.a3 Z) (C.a3_nonneg Z hZ hxa) (fun j hj => ?_)
    (fun j => (C.nv_vl_le_Big _ j fun t ht => (C.norms_le_uniformBound t ht j).2.2.2.1).trans C.big_le)
  refine (C.finsetNorm_bounded_multiplier_le C.Bv C.xa j C.bε C.hbε fun t ht => ((C.hin j hj).1 t ht).2.2.2.2).trans ?_
  calc C.bε * nv C.II (C.vl C.xa j) ≤ C.bε * (PolynomialGrowthWeight C.n C.L j * (Z + C.τ)) := mul_le_mul_of_nonneg_left (hxa j) C.hbε
    _ = _ := by simp only [a3]; ring

lemma s4 : ∀ j, nv C.II (C.vl C.Iv j) ≤ PolynomialGrowthWeight C.n C.L j * C.S * (C.a3 Z + C.τ) := by
  intro j
  exact conv_bd C.II C.n C.L C.κ' C.S C.hκ'.1 C.hκ'.2 _ _ (by linarith [C.a3_nonneg Z hZ hxa, C.hτ0])
    (C.s3 Z hZ hxa) j _ (fun t ht => C.hs_l C.κ' (fun t j => C.Bv t j * C.xa t j) C.Iv j t (C.hI t ht j))

lemma s5 (A : ℤ → ℤ → ℂ) (hA : ∀ j : ℤ, |(j : ℝ)| ≤ C.R → ∀ t ∈ C.II, ‖A t j‖ ≤ C.bε)
    (hAb : ∀ t ∈ C.II, ∀ j, ‖A t j * C.Iv t j‖ ≤ C.bp) :
    ∀ j, nv C.II (C.vl (fun t j => A t j * C.Iv t j) j) ≤
      PolynomialGrowthWeight C.n C.L j * (C.bε * C.S * (C.a3 Z + C.τ) + C.τ) := by
  refine C.tail _ _ (by have := C.S_nonneg; have := C.a3_nonneg Z hZ hxa; have := C.hτ0; have := C.hbε; positivity)
    (fun j hj => ?_) (fun j => (C.nv_vl_le_Big _ j fun t ht => hAb t ht j).trans C.big_le)
  refine (C.finsetNorm_bounded_multiplier_le A C.Iv j C.bε C.hbε fun t ht => hA j hj t ht).trans ?_
  calc C.bε * nv C.II (C.vl C.Iv j) ≤ C.bε * (PolynomialGrowthWeight C.n C.L j * C.S * (C.a3 Z + C.τ)) :=
        mul_le_mul_of_nonneg_left (C.s4 Z hZ hxa j) C.hbε
    _ = _ := by ring

lemma s7 (A x O : ℤ → ℤ → ℂ) (κ : ℤ → ℂ) (hκ : Summable (fun m => ‖κ m‖ * PolynomialGrowthWeight C.n C.L m) ∧ ∑' m, ‖κ m‖ * PolynomialGrowthWeight C.n C.L m ≤ C.S)
    (hA : ∀ j : ℤ, |(j : ℝ)| ≤ C.R → ∀ t ∈ C.II, ‖A t j‖ ≤ C.bε)
    (hAb : ∀ t ∈ C.II, ∀ j, ‖A t j * C.Iv t j‖ ≤ C.bp) (hxb : ∀ t ∈ C.II, ∀ j, ‖x t j‖ ≤ C.bp)
    (hO : ∀ t ∈ C.II, ∀ k, HasSum (fun m => κ m * (A t (k + m) * C.Iv t (k + m))) (O t k) ∧
      (|(k : ℝ)| ≤ C.R → ‖x t k - O t k‖ ≤ C.e)) :
    ∀ j, nv C.II (C.vl x j) ≤ PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ) := by
  have hS := C.S_nonneg
  have hB : 0 ≤ C.bε * C.S * (C.a3 Z + C.τ) + C.τ := by
    have := C.a3_nonneg Z hZ hxa; have := C.hτ0; have := C.hbε; positivity
  have he' : 0 ≤ C.e' := mul_nonneg (Real.sqrt_nonneg _) C.he
  refine C.tail _ _ (by unfold Mx; positivity) (fun j hj => ?_)
    (fun j => (C.nv_vl_le_Big _ j fun t ht => hxb t ht j).trans C.big_le)
  have hOb := conv_bd C.II C.n C.L κ C.S hκ.1 hκ.2 _ _ hB (C.s5 Z hZ hxa A hA hAb) j _
    (fun t ht => C.hs_l κ (fun t j => A t j * C.Iv t j) O j t (hO t ht j).1)
  have hd : nv C.II (fun t => C.vl x j t - C.vl O j t) ≤ C.e' := by
    apply C.nv_le_sqrt_card_mul
    intro t ht
    simp only [vl, ← mul_sub, norm_mul]
    calc ‖(C.l t : ℂ)‖ * ‖x t j - O t j‖ ≤ 1 * C.e := mul_le_mul (C.norm_l t) ((hO t ht j).2 hj) (norm_nonneg _) zero_le_one
      _ = C.e := one_mul _
  have hsplit : C.vl x j = fun t => C.vl O j t + (C.vl x j t - C.vl O j t) := by funext t; ring
  rw [hsplit]
  refine (finsetNorm_add_le _ _ _).trans ?_
  have hW := Wt_one C.n C.L j
  unfold Mx
  calc nv C.II (C.vl O j) + nv C.II (fun t => C.vl x j t - C.vl O j t)
      ≤ PolynomialGrowthWeight C.n C.L j * C.S * (C.bε * C.S * (C.a3 Z + C.τ) + C.τ) + C.e' := add_le_add hOb hd
    _ ≤ _ := by nlinarith

def Δ : ℝ := C.ρ * (C.S * (C.cE * (C.Mx Z + C.τ))) + C.d + C.τ
def Γ : ℝ := (C.sb + C.p3 * C.qh) * (C.Mx Z + C.τ) + C.p3 * C.qb * C.Δ Z

lemma x3b : ∀ j, nv C.II (C.vl C.x3 j) ≤ PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ) :=
  C.s7 Z hZ hxa C.A3 C.x3 C.O3 C.κ3 C.hκ3 (fun j hj t ht => ((C.hin j hj).1 t ht).2.2.1)
    (fun t ht j => (C.norms_le_uniformBound t ht j).2.2.2.2.1) (fun t ht j => (C.norms_le_uniformBound t ht j).2.1) C.hO3

lemma x4b : ∀ j, nv C.II (C.vl C.x4 j) ≤ PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ) :=
  C.s7 Z hZ hxa C.A4 C.x4 C.O4 C.κ4 C.hκ4 (fun j hj t ht => ((C.hin j hj).1 t ht).2.2.2.1)
    (fun t ht j => (C.norms_le_uniformBound t ht j).2.2.2.2.2.1) (fun t ht j => (C.norms_le_uniformBound t ht j).2.2.1) C.hO4

lemma zero_le_Mx : 0 ≤ C.Mx Z := by
  have hS := C.S_nonneg
  have hB : 0 ≤ C.bε * C.S * (C.a3 Z + C.τ) + C.τ := by
    have := C.a3_nonneg Z hZ hxa; have := C.hτ0; have := C.hbε; positivity
  have he' : 0 ≤ C.e' := mul_nonneg (Real.sqrt_nonneg _) C.he
  unfold Mx; positivity

lemma Δ_nonneg : 0 ≤ C.Δ Z := by
  have := C.zero_le_Mx Z hZ hxa; have := C.S_nonneg; have := C.hτ0; have := C.hρ; have := C.hcE; have := C.hd
  unfold Δ; positivity

lemma δb : ∀ j, nv C.II (fun t => Pap C.II C.P (C.vl C.x3 j) t - C.vl C.x3 j t) ≤ PolynomialGrowthWeight C.n C.L j * C.Δ Z := by
  have hM := C.zero_le_Mx Z hZ hxa
  have hS := C.S_nonneg
  have hA : 0 ≤ C.ρ * (C.S * (C.cE * (C.Mx Z + C.τ))) + C.d := by
    have := C.hτ0; have := C.hρ; have := C.hcE; have := C.hd; positivity
  have h := C.tail (fun j => fun t => Pap C.II C.P (C.vl C.x3 j) t - C.vl C.x3 j t) _ hA (fun k hk => ?_) (fun j => ?_)
  · intro j; have := h j; unfold Δ; linarith
  · refine (C.hδ k hk).trans ?_
    have hsup : (⨆ w, nv C.II (fun t => (C.l t : ℂ) * C.x3' w t k)) ≤ PolynomialGrowthWeight C.n C.L k * C.S * (C.cE * (C.Mx Z + C.τ)) := by
      apply Real.iSup_le _ (by have := Wt_pos C.n C.L k; have := C.hτ0; have := C.hcE; positivity)
      intro w
      refine conv_bd C.II C.n C.L C.κ3 C.S C.hκ3.1 C.hκ3.2 (C.vl (fun t j => C.x4 t j * C.E' w t j)) _
        (by have := C.hτ0; have := C.hcE; positivity) (fun j => ?_) k _
        (fun t ht => C.hs_l C.κ3 (fun t j => C.x4 t j * C.E' w t j) (C.x3' w) k t (C.hx3' w t ht k))
      have e : C.vl (fun t j => C.x4 t j * C.E' w t j) j = fun t => C.E' w t j * C.vl C.x4 j t := by
        funext t; simp only [vl]; ring
      rw [e]
      refine (finsetNorm_mul_le C.II _ _ C.cE C.hcE fun t ht => C.hE' w t j ht).trans ?_
      calc C.cE * nv C.II (C.vl C.x4 j) ≤ C.cE * (PolynomialGrowthWeight C.n C.L j * (C.Mx Z + C.τ)) :=
            mul_le_mul_of_nonneg_left (C.x4b Z hZ hxa j) C.hcE
        _ = _ := by ring
    have hW := Wt_one C.n C.L k
    calc C.ρ * (⨆ w, nv C.II (fun t => (C.l t : ℂ) * C.x3' w t k)) + C.d
        ≤ C.ρ * (PolynomialGrowthWeight C.n C.L k * C.S * (C.cE * (C.Mx Z + C.τ))) + C.d :=
          by linarith [mul_le_mul_of_nonneg_left hsup C.hρ]
      _ ≤ PolynomialGrowthWeight C.n C.L k * (C.ρ * (C.S * (C.cE * (C.Mx Z + C.τ))) + C.d) := by
          have := C.hd; have : 0 ≤ C.ρ * (C.S * (C.cE * (C.Mx Z + C.τ))) := by
            have := C.hτ0; have := C.hρ; have := C.hcE; positivity
          nlinarith
  · refine (nv_sub_le_add _ _ _).trans ?_
    have h1 := C.nv_vl_le_Big C.x3 j fun t ht => (C.norms_le_uniformBound t ht j).2.1
    have h2 := (Pap_le C.II C.P (C.vl C.x3 j)).trans (mul_le_mul C.hp3 h1 (finsetNorm_nonneg _ _) C.p3_nonneg)
    have := C.big_nonneg
    nlinarith

end chain

end Core
end ArtinGaloisProofs.CutoffOperatorEstimate
