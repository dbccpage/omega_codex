import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.ThreeEigenformVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.EigenformPieces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem a_div_le_one (z : ℤ_[p]) (n : ℕ) :
    ‖(z : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 ↔ ‖z‖ ≤ InvPrimePow₂ p n := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hpR _)]
  exact Iff.rfl

theorem a_U2_iff (a : ℤ_[p]) : a ∈ U2 p ↔ ‖a - 1‖ ≤ InvPrimePow₂ p 2 := by
  show ‖a - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) ↔ ‖a - 1‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ))
  norm_num

theorem linearFormCharacter_lc {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) :
    IsLocallyConstant (fun x : Lat p ι => e (((l x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous l := LinearMap.continuous_on_pi l
  have hO : IsOpen (Metric.closedBall (l x) (InvPrimePow₂ p n)) :=
    (IsUltrametricDist.isClopen_closedBall (l x) (invPrimePow_pos n).ne').isOpen
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (Metric.mem_closedBall_self (invPrimePow_pos n).le))] with y hy
  have hy' : ‖l y - l x‖ ≤ InvPrimePow₂ p n := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have h1 : e (((l y - l x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) = 1 :=
    (he.2 _).2 ((a_div_le_one _ n).2 hy')
  have h2 : ((l y : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n =
      ((l y - l x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n + ((l x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n := by
    push_cast; ring
  show e _ = e _
  rw [h2, he.1, h1, one_mul]

def linearFormCharacter {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) : LocallyConstant (Lat p ι) ℂ_[p] :=
  ⟨_, linearFormCharacter_lc he l n⟩

theorem linearFormCharacter_apply {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) (x : Lat p ι) :
    linearFormCharacter he l n x = e (((l x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) := rfl

theorem linearFormCharacter_zero {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) : linearFormCharacter he l n 0 = 1 := by
  rw [linearFormCharacter_apply, map_zero]
  push_cast
  rw [zero_div]
  exact (he.2 0).2 (by simp)

theorem linearFormCharacter_add {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι]
    (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) (x y : Lat p ι) :
    linearFormCharacter he l n (x + y) = linearFormCharacter he l n x * linearFormCharacter he l n y := by
  simp only [linearFormCharacter_apply, map_add]
  push_cast
  rw [add_div, he.1]

theorem fourier_bound_res_indicator (hD1 : D1_Cut p) (hD1F : AddCharIntegerKernelFacts p) {ι : Type} [Fintype ι]
    (μ : Dist p (Lat p ι)) (K κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p])
    (g : LocallyConstant (Lat p ι) ℂ_[p]) (hκK : κ ≤ K)
    (hss : ∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) (hF : FT p μ 1) (hγ : ‖γ - 1‖ ≤ InvPrimePow₂ p κ)
    (hg : IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K}) :
    FT p (res p μ g) ((p : ℝ) ^ (2 + K - κ)) := by
  obtain ⟨e, he⟩ := hD1
  obtain ⟨-, -, hen, -, hsum⟩ := hD1F e he
  set m := K - κ with hm
  have hKm : K = m + κ := by omega
  let l1 : ℕ → Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := fun j => j • s'
  let l2 : ℕ → Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := fun k => k • (s - γ • s')
  let c : ℕ → ℂ_[p] := fun j => e ((j : ℚ_[p]) * (-1 / (p : ℚ_[p]) ^ 2))
  let C : ℂ_[p] := (((p ^ 2 : ℕ) : ℂ_[p]))⁻¹ * (((p ^ m : ℕ) : ℂ_[p]))⁻¹
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ x, g x = C * (∑ j ∈ Finset.range (p ^ 2), c j * linearFormCharacter he (l1 j) 2 x) *
      (∑ k ∈ Finset.range (p ^ m), linearFormCharacter he (l2 k) K x) := by
    intro x
    have e1 : ∀ j : ℕ, c j * linearFormCharacter he (l1 j) 2 x =
        e ((j : ℚ_[p]) * (((s' x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ 2)) := by
      intro j
      rw [linearFormCharacter_apply, ← he.1]
      congr 1
      simp only [l1, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast; ring
    have e2 : ∀ k : ℕ, linearFormCharacter he (l2 k) K x =
        e ((k : ℚ_[p]) * (((s x - γ * s' x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ K)) := by
      intro k
      rw [linearFormCharacter_apply]
      congr 1
      simp only [l2, LinearMap.smul_apply, LinearMap.sub_apply, nsmul_eq_mul, smul_eq_mul]
      push_cast; ring
    have hz : ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p κ := by
      have e3 : s x - γ * s' x = (s x - s' x) + (1 - γ) * s' x := by ring
      rw [e3]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hss x) ?_)
      rw [norm_mul, ← norm_neg (1 - γ), neg_sub]
      exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hγ
    simp_rw [e1, e2]
    have c1 : ‖(p : ℚ_[p]) ^ 2 * (((s' x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ 2)‖ ≤ 1 := by
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
      exact PadicInt.norm_le_one _
    have c2 : ‖(p : ℚ_[p]) ^ m * (((s x - γ * s' x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ K)‖ ≤ 1 := by
      have : (p : ℚ_[p]) ^ m * (((s x - γ * s' x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ K) =
          ((s x - γ * s' x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ κ := by
        rw [hKm, pow_add]; field_simp
      rw [this]
      exact (a_div_le_one _ κ).2 hz
    rw [hsum 2 _ c1, hsum m _ c2]
    have hp2 : ((p ^ 2 : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hpm : ((p ^ m : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    by_cases h1 : ‖s' x - 1‖ ≤ InvPrimePow₂ p 2
    · by_cases h2 : ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K
      · rw [if_pos ((a_div_le_one _ 2).2 h1), if_pos ((a_div_le_one _ K).2 h2),
          (hg x).1 ⟨(a_U2_iff _).2 h1, h2⟩]
        simp only [C]
        field_simp
      · rw [if_pos ((a_div_le_one _ 2).2 h1), if_neg (fun h => h2 ((a_div_le_one _ K).1 h)),
          mul_zero, (hg x).2 (fun h => h2 h.2)]
    · rw [if_neg (fun h => h1 ((a_div_le_one _ 2).1 h)), mul_zero, zero_mul, (hg x).2 (fun h => h1 ((a_U2_iff _).1 h.1))]
  intro ψ hψ0 hψ
  rw [base_res_apply]
  have hfun : g * ψ = C • ∑ j ∈ Finset.range (p ^ 2), ∑ k ∈ Finset.range (p ^ m),
      c j • (linearFormCharacter he (l1 j) 2 * linearFormCharacter he (l2 k) K * ψ) := by
    ext x
    rw [LocallyConstant.mul_apply, LocallyConstant.smul_apply, d_sum_apply, key x]
    simp only [d_sum_apply, LocallyConstant.smul_apply, LocallyConstant.mul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hC : ‖C‖ = (p : ℝ) ^ (2 + K - κ) := by
    simp only [C, norm_mul, norm_inv, Nat.cast_pow, norm_pow, d_norm_p_C, inv_pow, inv_inv]
    rw [← pow_add]
    congr 1
    omega
  have hS : ‖∑ j ∈ Finset.range (p ^ 2), ∑ k ∈ Finset.range (p ^ m),
      c j * μ (linearFormCharacter he (l1 j) 2 * linearFormCharacter he (l2 k) K * ψ)‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro k _
    rw [norm_mul, hen, one_mul]
    apply hF
    · simp only [LocallyConstant.mul_apply, linearFormCharacter_zero, hψ0, mul_one]
    · intro x y
      simp only [LocallyConstant.mul_apply, linearFormCharacter_add, hψ]
      ring
  rw [hfun, map_smul, map_sum, smul_eq_mul, norm_mul, hC]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  calc (p : ℝ) ^ (2 + K - κ) * _ ≤ (p : ℝ) ^ (2 + K - κ) * 1 :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := mul_one _

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
