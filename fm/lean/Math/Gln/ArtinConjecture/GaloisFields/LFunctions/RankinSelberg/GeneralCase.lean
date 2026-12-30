import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FiniteFunctionComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.Orthogonality
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankinSelbergBound
open ArtinGalois.Pair ArtinGalois.Aut

theorem cont_bound {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hf : Sph f.φ) :
    ∃ (C : ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧
      (∀ z : ℂ, 0 < z.re → g z = z * Complex.exp (Z (cuspFormDatum f) (cuspFormDatum f) z)) ∧
      ∃ K₁ : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ K₁ * (2 + ‖z‖) ^ C := by
  obtain ⟨n, m, π, π', α, β, hn, hm, hu, hu', hα, hβ, e, e0, du⟩ := ArtinGaloisProofs.e_orth.pair_data f f hf hf
  have cf := ArtinGaloisProofs.e_orth.conv f hf
  obtain ⟨-, P2⟩ := RankinSelbergTheory.Main.part F n m π π' _ α β hn hm hu hu' hα hβ
  have hN : Near f f := Filter.Eventually.of_forall fun _ _ _ => rfl
  obtain ⟨φ, L, hφ, hP, hL, -, eq⟩ := P2 0 (du.2 hN)
  obtain ⟨C, N, hC⟩ := hP 0 2
  refine ⟨N, fun z => φ (1 + z), hφ.comp (differentiable_id.const_add 1), fun z hz => ?_, |C|, fun z h1 h2 => ?_⟩
  · show φ (1 + z) = z * Complex.exp (Z (cuspFormDatum f) (cuspFormDatum f) z)
    rw [ArtinGaloisProofs.e_orth.exp_Z hn hm hu hu' hα hβ cf cf e e0 hL hz, eq (1 + z) (by simp; linarith)]
    push_cast
    ring
  · have hb := hC (1 + z) (by simp; linarith) (by simp; linarith)
    have him : |(1 + z).im| = |z.im| := by simp
    have hz : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    show ‖φ (1 + z)‖ ≤ |C| * (2 + ‖z‖) ^ (N : ℝ)
    rw [Real.rpow_natCast]
    calc ‖φ (1 + z)‖ ≤ C * (1 + |(1 + z).im|) ^ N := hb
      _ ≤ |C| * (1 + |(1 + z).im|) ^ N := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (2 + ‖z‖) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by rw [him]; linarith) N) (abs_nonneg C)

end ArtinGaloisProofs.RankinSelbergBound

theorem ArtinGalois.PW.rankinSelbergGrowthOfInputs_holds : ArtinGalois.PW.RankinSelbergGrowthOfInputs := by
  unfold ArtinGalois.PW.RankinSelbergGrowthOfInputs ArtinGalois.PW.RankinSelbergPolynomialGrowth ArtinGalois.Par.AllF
  intro _ F _ _ f hf
  exact ⟨ArtinGaloisProofs.e_orth.conv f hf, ArtinGaloisProofs.RankinSelbergBound.cont_bound f hf⟩
