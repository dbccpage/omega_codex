import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.WeightedKernelSum
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate

structure Core where
  II : Finset ℤ
  n : ℕ
  L : ℕ
  R : ℝ
  hR : 0 ≤ R
  l : ℤ → ℝ
  hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1
  t₀ : ℤ
  ht₀ : t₀ ∈ II
  hl0 : l t₀ = 1
  P : ℤ → ℤ → ℂ
  p3 : ℝ
  hp3 : Real.sqrt (HS II P) ≤ p3
  S : ℝ
  κa : ℤ → ℂ
  κ3 : ℤ → ℂ
  κ4 : ℤ → ℂ
  κ' : ℤ → ℂ
  κχ : ℤ → ℂ
  hκ : ∀ κ ∈ [κa, κ3, κ4, κ', κχ], Summable (fun m => ‖κ m‖ * PolynomialGrowthWeight n L m) ∧ ∑' m, ‖κ m‖ * PolynomialGrowthWeight n L m ≤ S
  xa : ℤ → ℤ → ℂ
  x3 : ℤ → ℤ → ℂ
  x4 : ℤ → ℤ → ℂ
  lowKernel : ℤ → ℤ → ℂ
  highKernel : ℤ → ℤ → ℂ
  A3 : ℤ → ℤ → ℂ
  A4 : ℤ → ℤ → ℂ
  Bv : ℤ → ℤ → ℂ
  Iv : ℤ → ℤ → ℂ
  O3 : ℤ → ℤ → ℂ
  O4 : ℤ → ℤ → ℂ
  y91 : ℤ → ℤ → ℂ
  ss : ℂ
  e : ℝ
  bp : ℝ
  τ : ℝ
  qb : ℝ
  qh : ℝ
  sb : ℝ
  bε : ℝ
  he : 0 ≤ e
  hτ0 : 0 ≤ τ
  hqb : 0 ≤ qb
  hqh : 0 ≤ qh
  hsb : 0 ≤ sb
  hbε : 0 ≤ bε
  hτ : Real.sqrt II.card * bp * (p3 + 1) ≤ (1 + R / n) ^ L * τ
  norms_le_uniformBound : ∀ t ∈ II, ∀ j, ‖xa t j‖ ≤ bp ∧ ‖x3 t j‖ ≤ bp ∧ ‖x4 t j‖ ≤ bp ∧ ‖Bv t j * xa t j‖ ≤ bp ∧
    ‖A3 t j * Iv t j‖ ≤ bp ∧ ‖A4 t j * Iv t j‖ ≤ bp ∧ ‖(lowKernel t j + highKernel t j) * x3 t j‖ ≤ bp
  hin : ∀ j : ℤ, |(j : ℝ)| ≤ R → (∀ t ∈ II, ‖lowKernel t j‖ ≤ qb ∧ ‖highKernel t j‖ ≤ qh ∧ ‖A3 t j‖ ≤ bε ∧ ‖A4 t j‖ ≤ bε ∧
    ‖Bv t j‖ ≤ bε) ∧ Real.sqrt (HS II (diagonalSandwichProduct II P (fun s => lowKernel s j))) ≤ sb
  h2 : ∀ t ∈ II, ∀ j, HasSum (fun m => κa m * x3 t (j + m)) (xa t j)
  h91 : ∀ t ∈ II, ∀ k : ℤ, |(k : ℝ)| ≤ R →
    HasSum (fun m => κa m * ((lowKernel t (k + m) + highKernel t (k + m)) * x3 t (k + m))) (y91 t k) ∧ ‖ss * xa t k + y91 t k‖ ≤ e
  hI : ∀ t ∈ II, ∀ j, HasSum (fun m => κ' m * (Bv t (j + m) * xa t (j + m))) (Iv t j)
  hO3 : ∀ t ∈ II, ∀ k, HasSum (fun m => κ3 m * (A3 t (k + m) * Iv t (k + m))) (O3 t k) ∧
    (|(k : ℝ)| ≤ R → ‖x3 t k - O3 t k‖ ≤ e)
  hO4 : ∀ t ∈ II, ∀ k, HasSum (fun m => κ4 m * (A4 t (k + m) * Iv t (k + m))) (O4 t k) ∧
    (|(k : ℝ)| ≤ R → ‖x4 t k - O4 t k‖ ≤ e)
  hχ : HasSum (fun m => κχ m * xa t₀ (0 + m)) 1
  Zt : Type
  hZt : Nonempty Zt
  x3' : Zt → ℤ → ℤ → ℂ
  E' : Zt → ℤ → ℤ → ℂ
  cE : ℝ
  ρ : ℝ
  d : ℝ
  hcE : 0 ≤ cE
  hρ : 0 ≤ ρ
  hd : 0 ≤ d
  hE' : ∀ w t j, t ∈ II → ‖E' w t j‖ ≤ cE
  hx3' : ∀ w, ∀ t ∈ II, ∀ k, HasSum (fun m => κ3 m * (x4 t (k + m) * E' w t (k + m))) (x3' w t k)
  hδ : ∀ k : ℤ, |(k : ℝ)| ≤ R →
    nv II (fun t => Pap II P (fun t => (l t : ℂ) * x3 t k) t - (l t : ℂ) * x3 t k) ≤
      ρ * (⨆ w, nv II (fun t => (l t : ℂ) * x3' w t k)) + d

namespace Core
variable (C : Core)

def vl (F : ℤ → ℤ → ℂ) (j : ℤ) : ℤ → ℂ := fun t => (C.l t : ℂ) * F t j
def Big : ℝ := Real.sqrt C.II.card * C.bp
def e' : ℝ := Real.sqrt C.II.card * C.e

lemma norm_l (t : ℤ) : ‖(C.l t : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (C.hl t).1]; exact (C.hl t).2

lemma nv_le_sqrt_card_mul (v : ℤ → ℂ) (b : ℝ) (hv : ∀ t ∈ C.II, ‖v t‖ ≤ b) : nv C.II v ≤ Real.sqrt C.II.card * b := by
  have hb : 0 ≤ b := by
    rcases C.II.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · exact absurd C.ht₀ (by simp [h])
    · exact (norm_nonneg _).trans (hv t ht)
  unfold nv
  rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc ∑ t ∈ C.II, ‖v t‖ ^ 2 ≤ ∑ t ∈ C.II, b ^ 2 :=
        Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hv t ht) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma nv_vl_le_Big (F : ℤ → ℤ → ℂ) (j : ℤ) (hF : ∀ t ∈ C.II, ‖F t j‖ ≤ C.bp) : nv C.II (C.vl F j) ≤ C.Big := by
  apply C.nv_le_sqrt_card_mul
  intro t ht
  rw [vl, norm_mul]
  calc ‖(C.l t : ℂ)‖ * ‖F t j‖ ≤ 1 * C.bp := mul_le_mul (C.norm_l t) (hF t ht) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma p3_nonneg : 0 ≤ C.p3 := (Real.sqrt_nonneg _).trans C.hp3

lemma big_nonneg : 0 ≤ C.Big := (finsetNorm_nonneg _ _).trans (C.nv_vl_le_Big C.xa 0 fun t ht => (C.norms_le_uniformBound t ht 0).1)

lemma tail (v : ℤ → ℤ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hin : ∀ j : ℤ, |(j : ℝ)| ≤ C.R → nv C.II (v j) ≤ PolynomialGrowthWeight C.n C.L j * A)
    (hout : ∀ j, nv C.II (v j) ≤ C.Big * (C.p3 + 1)) : ∀ j, nv C.II (v j) ≤ PolynomialGrowthWeight C.n C.L j * (A + C.τ) := by
  intro j
  by_cases h : |(j : ℝ)| ≤ C.R
  · refine (hin j h).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [C.hτ0]) (Wt_pos _ _ _).le
  · have h1 := Wt_big C.n C.L C.R j (lt_of_not_ge h) C.hR
    calc nv C.II (v j) ≤ C.Big * (C.p3 + 1) := hout j
      _ ≤ (1 + C.R / C.n) ^ C.L * C.τ := C.hτ
      _ ≤ PolynomialGrowthWeight C.n C.L j * C.τ := mul_le_mul_of_nonneg_right h1 C.hτ0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Wt_pos _ _ _).le

lemma big_le : C.Big ≤ C.Big * (C.p3 + 1) := by
  have := C.big_nonneg; have := C.p3_nonneg; nlinarith

lemma hκa : Summable (fun m => ‖C.κa m‖ * PolynomialGrowthWeight C.n C.L m) ∧ ∑' m, ‖C.κa m‖ * PolynomialGrowthWeight C.n C.L m ≤ C.S := C.hκ _ (by simp)
lemma hκ3 : Summable (fun m => ‖C.κ3 m‖ * PolynomialGrowthWeight C.n C.L m) ∧ ∑' m, ‖C.κ3 m‖ * PolynomialGrowthWeight C.n C.L m ≤ C.S := C.hκ _ (by simp)
lemma hκ4 : Summable (fun m => ‖C.κ4 m‖ * PolynomialGrowthWeight C.n C.L m) ∧ ∑' m, ‖C.κ4 m‖ * PolynomialGrowthWeight C.n C.L m ≤ C.S := C.hκ _ (by simp)
lemma hκ' : Summable (fun m => ‖C.κ' m‖ * PolynomialGrowthWeight C.n C.L m) ∧ ∑' m, ‖C.κ' m‖ * PolynomialGrowthWeight C.n C.L m ≤ C.S := C.hκ _ (by simp)
lemma hκχ : Summable (fun m => ‖C.κχ m‖ * PolynomialGrowthWeight C.n C.L m) ∧ ∑' m, ‖C.κχ m‖ * PolynomialGrowthWeight C.n C.L m ≤ C.S := C.hκ _ (by simp)

lemma S_nonneg : 0 ≤ C.S :=
  (tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (Wt_pos _ _ _).le).trans C.hκa.2

lemma hs_l (κ : ℤ → ℂ) (F : ℤ → ℤ → ℂ) (y : ℤ → ℤ → ℂ) (k : ℤ) (t : ℤ)
    (h : HasSum (fun m => κ m * F t (k + m)) (y t k)) :
    HasSum (fun m => κ m * C.vl F (k + m) t) (C.vl y k t) := by
  have := h.mul_left (C.l t : ℂ)
  simp only [vl]
  have e : (fun m => κ m * ((C.l t : ℂ) * F t (k + m))) = fun i => (C.l t : ℂ) * (κ i * F t (k + i)) := by
    funext m; ring
  rw [e]; exact this

end Core
end ArtinGaloisProofs.CutoffOperatorEstimate
