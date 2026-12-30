import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.WeightExtension
set_option autoImplicit false
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CauchyIdentityIntegerWeights
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory

def gg {m : ℕ} (q : ℝ) (α : Fin (m + 1) → ℂ) (μ : Dom (m + 1)) : ℝ := q⁻¹ ^ (∑ i, μ.1 i) * ‖RankinSelbergTheory.JT μ.1 α‖ ^ 2

theorem gg_eC_eq_inv_pow_mul {m : ℕ} {q : ℝ} (q0 : 0 < q) {α : Fin (m + 1) → ℂ} (hα : ∀ i, ‖α i‖ = 1) (μ : Dom (m + 1)) :
    gg q α (eC m μ) = q⁻¹ ^ (m + 1) * gg q α μ := by
  have a0 : ∀ i, α i ≠ 0 := fun i h => by simpa [h] using hα i
  have an : Antitone fun i => μ.1 i + 1 := (eC m μ).1.2.1
  have nn : ∀ i, 0 ≤ μ.1 i + 1 := fun i => by have := μ.nonneg i; omega
  have hJ : ‖RankinSelbergTheory.JT (fun i => μ.1 i + 1) α‖ = ‖RankinSelbergTheory.JT μ.1 α‖ := by
    rw [← schur_eq_jacobiTrudi an nn a0, schur_sh _ _ a0, schur_eq_jacobiTrudi μ.2.1 μ.nonneg a0, norm_mul, norm_prod,
      prod_eq_one (fun i _ => hα i), one_mul]
  have hs : ∑ i, (μ.1 i + 1) = ∑ i, μ.1 i + ((m + 1 : ℕ) : ℤ) := by
    rw [sum_add_distrib]; simp
  show q⁻¹ ^ (∑ i, (μ.1 i + 1)) * ‖RankinSelbergTheory.JT (fun i => μ.1 i + 1) α‖ ^ 2 = _
  rw [hJ, hs, zpow_add₀ (inv_ne_zero q0.ne'), zpow_natCast, gg]; ring

theorem main (m : ℕ) (q : ℝ) (α : Fin (m + 1) → ℂ) (hq : 1 < q) (hα : ∀ i, ‖α i‖ = 1) :
    HasSum (fun b : {b : Fin m → ℕ // Antitone b} => q ^ (-(∑ i, (b.1 i : ℝ))) * ‖RankinSelbergTheory.JT (ex b.1) α‖ ^ 2)
      ((1 - q ^ (-((m : ℝ) + 1))) * (∏ i, ∏ j, ‖1 - α i * conj (α j) / (q : ℂ)‖)⁻¹) := by
  have q0 : 0 < q := by linarith
  have a0 : ∀ i, α i ≠ 0 := fun i h => by simpa [h] using hα i
  have c0 : ∀ i, conj (α i) ≠ 0 := fun i => by simpa using a0 i
  have qc : ((q : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast q0.ne')
  have y0 : ∀ i, (q : ℂ)⁻¹ * conj (α i) ≠ 0 := fun i => mul_ne_zero qc (c0 i)
  have hn : ∀ a i, ‖α a * ((q : ℂ)⁻¹ * conj (α i))‖ < 1 := fun a i => by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_conj, hα, hα, Complex.norm_real, Real.norm_of_nonneg q0.le,
      one_mul, mul_one]
    exact inv_lt_one_of_one_lt₀ hq
  have hC := cauchy_identity_jacobiTrudi α (y := fun i => (q : ℂ)⁻¹ * conj (α i)) hn y0
  have tm : ∀ μ : Dom (m + 1), RankinSelbergTheory.JT μ.1 α * RankinSelbergTheory.JT μ.1 (fun i => (q : ℂ)⁻¹ * conj (α i)) = ((gg q α μ : ℝ) : ℂ) :=
    fun μ => by
      rw [← schur_eq_jacobiTrudi μ.2.1 μ.nonneg y0, (inSchurDual (m + 1) μ.1 (fun i => conj (α i)) μ.2.1 c0).2 _ qc,
        schur_eq_jacobiTrudi μ.2.1 μ.nonneg c0, JT_map_conj, gg]
      push_cast
      rw [← Complex.mul_conj']; ring
  have hC' : HasSum (fun μ : Dom (m + 1) => ((gg q α μ : ℝ) : ℂ))
      (∏ a, ∏ i, (1 - α a * ((q : ℂ)⁻¹ * conj (α i))))⁻¹ := by
    convert hC using 1; funext μ; exact (tm μ).symm
  have sg : Summable (gg q α) := Complex.summable_ofReal.1 hC'.summable
  set S := ∑' μ, gg q α μ with hSdef
  have hR : HasSum (gg q α) S := sg.hasSum
  have hS : (S : ℂ) = (∏ a, ∏ i, (1 - α a * ((q : ℂ)⁻¹ * conj (α i))))⁻¹ :=
    (Complex.hasSum_ofReal.2 hR).unique hC'
  have g0 : ∀ μ, 0 ≤ gg q α μ := fun μ => mul_nonneg (zpow_nonneg (inv_nonneg.2 q0.le) _) (sq_nonneg _)
  have S0' : 0 ≤ S := tsum_nonneg g0
  have hSv : S = (∏ i, ∏ j, ‖1 - α i * conj (α j) / (q : ℂ)‖)⁻¹ := by
    have e : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_of_nonneg S0']
    rw [← e, hS, norm_inv, norm_prod]
    congr 1; refine prod_congr rfl fun a _ => ?_
    rw [norm_prod]; refine prod_congr rfl fun i _ => ?_
    congr 2; ring
  have split := sg.tsum_subtype_add_tsum_subtype_compl (S0 m)
  have hc : ∑' x : ((S0 m)ᶜ : Set (Dom (m + 1))), gg q α x = q⁻¹ ^ (m + 1) * S := by
    rw [← (eC m).tsum_eq]
    simp only [gg_eC_eq_inv_pow_mul q0 hα]
    rw [tsum_mul_left]
  have hs : HasSum (fun x : S0 m => gg q α x) (S - q⁻¹ ^ (m + 1) * S) := by
    have e : S = ∑' x : S0 m, gg q α x + ∑' x : ((S0 m)ᶜ : Set (Dom (m + 1))), gg q α x := by
      rw [split]
    rw [← hc]; nth_rewrite 1 [e]; rw [add_sub_cancel_right]
    exact (sg.subtype _).hasSum
  have hb := (eB m).hasSum_iff.2 hs
  have pw : q ^ (-((m : ℝ) + 1)) = q⁻¹ ^ (m + 1) := by
    rw [Real.rpow_neg q0.le, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, inv_pow]
  rw [pw, ← hSv, sub_mul, one_mul]
  convert hb using 1
  funext b
  show _ = q⁻¹ ^ (∑ i, ex b.1 i) * ‖RankinSelbergTheory.JT (ex b.1) α‖ ^ 2
  rw [sum_ex, Real.rpow_neg q0.le, show (∑ i, (b.1 i : ℝ)) = ((∑ i, (b.1 i : ℤ) : ℤ) : ℝ) by push_cast; rfl,
    Real.rpow_intCast, _root_.inv_zpow]

end ArtinGaloisProofs.CauchyIdentityIntegerWeights
