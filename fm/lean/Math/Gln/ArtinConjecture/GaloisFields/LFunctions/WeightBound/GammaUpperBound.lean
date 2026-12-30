import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.GammaProductNorm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

def gammaNumeratorArgument (s : ℂ) (x : ℤ × ℤ × ℂ) : ℂ := 1 / 2 - s - x.2.2 + (((|2 * x.1 + x.2.1| : ℤ)) : ℂ) / 2

theorem gammaArgument_re (s : ℂ) (x : ℤ × ℤ × ℂ) :
    (gammaNumeratorArgument s x).re = 1 / 2 - s.re - x.2.2.re + (|2 * x.1 + x.2.1| : ℤ) / 2 := by
  simp [gammaNumeratorArgument, Complex.div_ofNat_re]

theorem zz_im_eq_neg (s : ℂ) (x : ℤ × ℤ × ℂ) : (gammaNumeratorArgument s x).im = -(s + x.2.2).im := by
  simp [gammaNumeratorArgument, Complex.div_ofNat_im]; ring

theorem factor_lower (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (L : ℕ) (s : ℂ) (x : ℤ × ℤ × ℂ)
    (hl : |(x.1 : ℝ)| ≤ L) (hu : |x.2.2.re| ≤ 1 / 2 - θ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ θ / 2) :
    1 + max |(x.2.1 : ℝ)| ‖s + x.2.2‖ ≤ (4 * L + 4) * (1 + ‖gammaNumeratorArgument s x‖) := by
  have hre := gammaArgument_re s x
  have him := zz_im_eq_neg s x
  have n1 : (gammaNumeratorArgument s x).re ≤ ‖gammaNumeratorArgument s x‖ := Complex.re_le_norm _
  have n2 : |(gammaNumeratorArgument s x).im| ≤ ‖gammaNumeratorArgument s x‖ := Complex.abs_im_le_norm _
  have n3 : ‖s + x.2.2‖ ≤ |(s + x.2.2).re| + |(s + x.2.2).im| := Complex.norm_le_abs_re_add_abs_im _
  have hm : ((|2 * x.1 + x.2.1| : ℤ) : ℝ) = |2 * (x.1 : ℝ) + x.2.1| := by push_cast; rfl
  rw [hm] at hre
  have hk : |(x.2.1 : ℝ)| ≤ |2 * (x.1 : ℝ) + x.2.1| + 2 * |(x.1 : ℝ)| := by
    have := abs_sub (2 * (x.1 : ℝ) + x.2.1) (2 * (x.1 : ℝ))
    rw [abs_mul, abs_two] at this
    calc |(x.2.1 : ℝ)| = |2 * (x.1 : ℝ) + x.2.1 - 2 * x.1| := by ring_nf
      _ ≤ _ := this
  have hur := abs_le.mp hu
  have hsr : |(s + x.2.2).re| ≤ 1 := by
    rw [add_re, abs_le]; constructor <;> linarith
  rw [him, abs_neg] at n2
  have hz0 : 0 ≤ ‖gammaNumeratorArgument s x‖ := norm_nonneg _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have e1 : |(x.2.1 : ℝ)| ≤ (4 * L + 4) * (1 + ‖gammaNumeratorArgument s x‖) - 1 := by
    have : |2 * (x.1 : ℝ) + x.2.1| ≤ 2 * ‖gammaNumeratorArgument s x‖ := by linarith
    nlinarith
  have e2 : ‖s + x.2.2‖ ≤ (4 * L + 4) * (1 + ‖gammaNumeratorArgument s x‖) - 1 := by nlinarith
  have := max_le e1 e2
  linarith

theorem gammaC_ne_zero_of_re_pos (z : ℂ) (hz : 0 < z.re) : ComplexGammaFactor z ≠ 0 := by
  unfold ComplexGammaFactor
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hz)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)))

section gam
variable {k : Fld} [NumberField k] [IsCMField k]

theorem gam_upper (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ (z : ℂ) (d : ℝ), |d| ≤ 2 / θ → (2 / θ)⁻¹ ≤ z.re → (2 / θ)⁻¹ ≤ z.re + d →
      C⁻¹ * (1 + ‖z‖) ^ d * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + d)‖)
    (Tw : Tower2 k) (P : InfinitePlace k → Multiset (ℤ × ℂ))
    (hP1 : ∀ w, ∀ c ∈ P w, |c.2.re| ≤ 1 / 2 - θ) (hP2 : ∀ w, (P w).map (fun c => (c.1, -star c.2)) = P w)
    (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ θ / 2) :
    ‖gamInf Tw P s‖ ≤ ∏ w, ((Tw.l w.embedding ×ˢ P w).map fun x =>
      C * (2 * Real.pi) ^ (2 * s.re) * (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re))).prod := by
  unfold gamInf
  rw [norm_prod]
  apply Finset.prod_le_prod₀
  · intro w _; exact norm_nonneg _
  intro w _
  rw [norm_mprod]
  set M := Tw.l w.embedding ×ˢ P w with hMdef
  let num : ℤ × ℤ × ℂ → ℂ := fun x => ComplexGammaFactor (gammaNumeratorArgument s x)
  let den : ℤ × ℤ × ℂ → ℂ := fun x => ComplexGammaFactor (1 / 2 + s + x.2.2 + (((|2 * x.1 + x.2.1| : ℤ)) : ℂ) / 2)
  let ι : ℤ × ℤ × ℂ → ℤ × ℤ × ℂ := fun x => (x.1, (x.2.1, -star x.2.2))
  have hg : ∀ x : ℤ × ℤ × ℂ, ‖(let m : ℤ := |2 * x.1 + x.2.1|
      Complex.I ^ m.natAbs * ComplexGammaFactor (1 / 2 - s - x.2.2 + (m : ℂ) / 2) / ComplexGammaFactor (1 / 2 + s + x.2.2 + (m : ℂ) / 2))‖ =
      ‖num x‖ / ‖den x‖ := by
    intro x; simp only [num, den, gammaNumeratorArgument, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  rw [Multiset.map_congr rfl (fun x _ => hg x)]
  have hM : M.map ι = M := by
    rw [hMdef]
    have := map_product_snd (Tw.l w.embedding) (P w) (fun c => (c.1, -star c.2))
    rw [hP2 w] at this
    exact this
  apply prod_pair M ι hM num den
  · intro x hx
    have hx2 : x.2 ∈ P w := (Multiset.mem_product.mp hx).2
    have hu := abs_le.mp (hP1 w x.2 hx2)
    apply gammaC_ne_zero_of_re_pos
    have : (0 : ℝ) ≤ ((|2 * x.1 + x.2.1| : ℤ) : ℝ) := by positivity
    simp [Complex.div_ofNat_re]
    push_cast at this ⊢
    linarith
  · intro x hx
    have hx2 : x.2 ∈ P w := (Multiset.mem_product.mp hx).2
    have hu := abs_le.mp (hP1 w x.2 hx2)
    have hmz : (0 : ℝ) ≤ ((|2 * x.1 + x.2.1| : ℤ) : ℝ) := by positivity
    have hre := gammaArgument_re s x
    have := pair_ratio (2 / θ) C hC0 hC (|2 * x.1 + x.2.1|) s x.2.2
      (by rw [abs_of_nonneg (by linarith)]; have : (2 : ℝ) ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
          linarith)
      (by rw [inv_div]; have := hre; simp only [gammaNumeratorArgument] at this; rw [this]; linarith)
      (by rw [inv_div]; have := hre; simp only [gammaNumeratorArgument] at this; rw [this]; linarith)
    exact this
end gam
end ArtinGaloisProofs.a12_wt
