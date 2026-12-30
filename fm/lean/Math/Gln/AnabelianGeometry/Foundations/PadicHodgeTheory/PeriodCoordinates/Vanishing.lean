import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.LogarithmVanishing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.LogarithmSeries
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.LeadingCoefficientZero
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.MonomialDecomposition
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.InertiaElement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem periodRelationTransfer_of_inertia (hKz : PeriodRangeStatement) (hN1 : N1) (hN2 : N2) (hN3 : N3) (hL3 : L3) (hM9 : M9) (hW1 : W1)
    (hDiv : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite) (hIn : ExistsInertiaMovingSecondOrder) : PeriodRelationTransfer := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X ζ s V hSr hZt hTz m p c hc x
  have hAc : Ac b.j k τ := X.pl.1.1
  obtain ⟨k₀, hk₀⟩ := hM9 l Ω κ F b M k τ hAc
  obtain ⟨hkk, -, hM⟩ := hk₀ k₀ le_rfl
  have hGk : ∀ σ, IsIsometryFixingField k₀ σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun a ha => hσ.2 a (hkk ha)⟩
  have hM' := hM (fun σ hσ => hSr σ (hGk σ hσ))
  obtain ⟨σ, hσk, hσI, c0, halg, hc0, hne⟩ := hIn l k₀
  have hσ : IsInertiaElement₄ k₀ σ := ⟨hσk, hσI⟩
  have hσk' : IsIsometryFixingField k σ := hGk σ hσk
  have hζn : ∀ y, ‖ζ y‖ ≤ ‖y‖ := fun y => (hZt.1 y).1
  have hζA : ∀ y ∈ S.C.A, ζ y ∈ S.C.A := fun y hy => (hZt.1 y).2.1 hy
  have hζB : ∀ y ∈ S.C.B, ζ y ∈ S.C.B := fun y hy => (hZt.1 y).2.2 hy
  have hζc := hZt.2.2.1
  obtain ⟨w0, hw0⟩ := (b.ok.2.2.2 c0).2 halg
  set B : ℝ := ∑ i, ‖(c i : ℂ_[l])‖ with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  have he0 : ∀ q ∈ S.D.Γ, PolarCombination S ζ p c (DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) = 0 := by
    intro q hq
    have hβ := leading_coeff_eq_zero_of_hasSum_zero (l := l) (fun n : ℕ => -(((n + 1 : ℕ) : ℂ_[l]))⁻¹ * (-1) ^ (n + 1) *
        (2 * c0 ^ (n + 1) - σ c0 ^ (n + 1) - σ.symm c0 ^ (n + 1)) *
        PolarCombination S ζ p c (DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) ^ (n + 1))) B hB0 (fun n => ?_) (fun kk hkk1 => ?_)
    · simp only [pow_one, zero_add, Nat.cast_one, inv_one] at hβ
      have hne' : 2 * c0 - σ c0 - σ.symm c0 ≠ 0 := by
        intro h
        apply hne
        have h2 := congrArg σ h
        rw [map_sub, map_sub, map_mul, RingEquiv.apply_symm_apply, map_zero] at h2
        have h22 : σ (2 : ℂ_[l]) = 2 := map_ofNat σ 2
        rw [h22] at h2
        linear_combination -h2
      have h3 : (2 * c0 - σ c0 - σ.symm c0) * PolarCombination S ζ p c (DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) = 0 := by
        linear_combination hβ
      exact (mul_eq_zero.1 h3).resolve_left hne'
    · have hψ := norm_polarCombination_le S ζ p c hζn (DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) ^ (n + 1))
      have he1 : ‖DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) ^ (n + 1)‖ ≤ 1 :=
        (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) (norm_discMonomial_le_one S _ _))
      have hc1 : ‖c0‖ ≤ 1 := hc0.le
      have h2 : ‖(2 : ℂ_[l])‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one ℂ_[l] 2
      have hbr : ‖2 * c0 ^ (n + 1) - σ c0 ^ (n + 1) - σ.symm c0 ^ (n + 1)‖ ≤ 1 := by
        have a1 : ‖2 * c0 ^ (n + 1)‖ ≤ 1 := by
          rw [norm_mul, norm_pow]; exact mul_le_one₀ h2 (by positivity) (pow_le_one₀ (norm_nonneg _) hc1)
        have a2 : ‖σ c0 ^ (n + 1)‖ ≤ 1 := by rw [norm_pow, hσk.1]; exact pow_le_one₀ (norm_nonneg _) hc1
        have a3 : ‖σ.symm c0 ^ (n + 1)‖ ≤ 1 := by
          rw [norm_pow, (galois_fixing_symm σ hσk).1]; exact pow_le_one₀ (norm_nonneg _) hc1
        exact (norm_sub_le_max_of_ultrametric _ _).trans (max_le ((norm_sub_le_max_of_ultrametric _ _).trans (max_le a1 a2)) a3)
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      calc ‖(((n + 1 : ℕ) : ℂ_[l]))⁻¹‖ * ‖2 * c0 ^ (n + 1) - σ c0 ^ (n + 1) - σ.symm c0 ^ (n + 1)‖ *
            ‖PolarCombination S ζ p c (DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) ^ (n + 1))‖ ≤ (n + 1 : ℝ) * 1 * (B * 1) := by
            gcongr
            · exact norm_inv_natCast_succ_le n
            · exact hψ.trans (mul_le_mul_of_nonneg_left he1 hB0)
        _ = B * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    · have ht : σ ((l : ℂ_[l]) ^ kk) = (l : ℂ_[l]) ^ kk := by rw [map_pow, map_natCast]
      have htn : ‖(l : ℂ_[l]) ^ kk‖ ≤ 1 := by
        rw [norm_pow, norm_prime_padicComplex₁₅]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le))
      have hd : ‖(l : ℂ_[l]) ^ kk * c0‖ < 1 := by
        rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) htn) hc0
      have halg' : IsAlgebraic ℚ_[l] ((l : ℂ_[l]) ^ kk * c0) := by
        refine (b.ok.2.2.2 _).1 ⟨(l : Ω) ^ kk * w0, ?_⟩
        rw [map_mul, map_pow, map_natCast, hw0]
      have h0 := polarSecondDifference_log_one_add_eq_zero hKz hN1 hN2 hN3 hL3 hW1 hDiv S X ζ s V hZt hTz p c hc k₀ hkk hM' σ hσ q hq _ halg' hd
      exact hasSum_log_series_second_difference hN3 hL3 S ζ hζc hζn p c σ hσk' q.1 (-(q.2 + 1 : ℤ)) c0 _ ht hd h0
  show PolarCombination S ζ p c x = 0
  rw [polarCombination_eq_projection S ζ p c hζA hζB x, eq_sum_discMonomial_of_projection_eq S (S.C.h x) (splitting_h_h S.C x), ← polarCombinationHom_apply, map_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [polarCombinationHom_apply, psi_const_mul S ζ p c hζc, he0 q hq, mul_zero]
end PadicSections.G.LocalCurveModels
