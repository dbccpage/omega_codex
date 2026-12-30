import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.FlatTropicalDistance
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionProperties
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Functoriality

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix Family Reduction.Rosati Real
open Reduction (IsLipschitz HasLipschitzMultiple)

variable {K : Type} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

theorem norm_three_eq_one : ‖(3 : ℂ_[2])‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[2] ℂ_[2]) 3, norm_algebraMap']
  exact (Padic.norm_natCast_eq_one_iff (n := 3)).2 (by norm_num)

variable (h₃ : ‖(3 : K)‖ = 1)
include h₃

namespace Tropical
variable (hΩ : IsPeriodMatrix Ω)
include hΩ

theorem tropicalTheta_add_of_eq_zero {κ : Fin (g + g) → ℚ} (hκ : tropicalTheta ι Ω κ = 0) (x : Fin (g + g) → ℚ) :
    tropicalTheta ι Ω (x + κ) = distSq ι Ω x := by
  rw [← (isFlat_distSq ι h₃ hΩ).add_of_eq_zero x (y := κ - (3 : ℚ) • peak ι Ω) (by simpa [distSq]), distSq,
    add_assoc, sub_add_cancel]

theorem goodReduction_iff_tropicalTheta : GoodReduction ι Ω ↔ ∀ x, tropicalTheta ι Ω x = 0 := by
  refine ⟨fun good x => le_antisymm ?_ ((isTriadic_tropicalTheta ι h₃ hΩ).nonneg x), fun zero x y => ?_⟩
  · obtain ⟨n, hn⟩ := good ((3⁻¹ : ℚ) • x) (peak ι Ω)
    rw [← smul_add] at hn
    replace hn := hn.trans ((isPeriodic_thetaAbs ι Ω).apply_division_le_divisionMax 3 x n)
    rw [thetaAbs_peak ι h₃ hΩ, divisionMax_three ι h₃ hΩ, le_mul_iff_one_le_right (thetaSup_pos ι h₃ hΩ),
      one_le_exp_iff] at hn
    linarith
  · obtain ⟨n, hn⟩ := (isPeriodic_thetaAbs ι Ω).exists_eq_divisionMax 3 ((3 : ℚ) • x)
    exact ⟨n, (thetaAbs_le_thetaSup ι h₃ hΩ y).trans_eq (by simpa [divisionMax_three ι h₃ hΩ, zero] using hn.symm)⟩

theorem goodReduction_iff_distSq : GoodReduction ι Ω ↔ ∀ x, distSq ι Ω x = 0 :=
  (goodReduction_iff_tropicalTheta ι h₃ hΩ).trans (Equiv.addRight _).surjective.forall

theorem isLipschitz_distSq (hΩ' : IsPeriodMatrix Ω') {φ} (hφ : IsHom Ω Ω' φ) :
    IsLipschitz (distSq ι Ω) (distSq ι Ω') φ := by
  have flat := isFlat_distSq ι h₃ hΩ
  have flat' := isFlat_distSq ι h₃ hΩ'
  obtain ⟨u, hu, ⟨v, hv⟩, H⟩ := exists_cayley hΩ.1 hΩ'.1 hφ
  have hα := ((IsRationalHom.of_isHom hφ).mul hu).smul 4
  have hβ : (2 : ℚ) • u - 1 ∈ endomorphisms Ω := sub_mem (Subalgebra.smul_mem _ hu _) (one_mem _)
  let S := Reduction.HasLipschitzMultiple.subalgebra flat
  have first := Reduction.HasLipschitzMultiple.of_exists flat'
    (exists_distSq_le ι h₃ hΩ hΩ' hΩ hα hβ 1 (by rwa [one_smul]))
  have second : (2 : ℚ) • u - 1 ∈ S := Reduction.HasLipschitzMultiple.of_exists flat
    (exists_distSq_le ι h₃ hΩ hΩ hΩ' hβ hα 1 (by rw [one_smul]; exact (add_comm _ _).trans H))
  have mem : v ∈ S := mem_of_mul_eq_one (by simpa using S.smul_mem (S.add_mem second S.one_mem) 2⁻¹) hv
  exact Reduction.HasLipschitzMultiple.isLipschitz
    (by simpa [Matrix.mul_assoc, hv] using first.mul (S.smul_mem mem 4⁻¹)) flat' (isDivisible_distSq ι h₃ hΩ)

end Tropical
open Tropical

theorem thetaIsBounded : ThetaIsBounded ι := fun _ _ hΩ =>
  ⟨thetaSup_pos ι h₃ hΩ, thetaAbs_le_thetaSup ι h₃ hΩ, exists_thetaAbs_eq_thetaSup ι h₃ hΩ⟩

theorem goodReductionTestOnNineTorsion : GoodReductionTestOnNineTorsion₂ ι := by
  intro g Ω hΩ H
  have hν := isTriadic_tropicalTheta ι h₃ hΩ
  have le (x y : Fin (g + g) → ℤ) :
      tropicalTheta ι Ω ((3⁻¹ : ℚ) • (Int.cast ∘ x)) ≤ tropicalTheta ι Ω ((3⁻¹ : ℚ) • (Int.cast ∘ y)) := by
    have : divisionMax 3 (thetaAbs ι Ω) ((3⁻¹ : ℚ) • (Int.cast ∘ y)) ≤
        divisionMax 3 (thetaAbs ι Ω) ((3⁻¹ : ℚ) • (Int.cast ∘ x)) := ciSup_le fun m => by
      obtain ⟨n, hn⟩ := H x (y + 3 • m)
      exact le_of_eq_of_le (congrArg _ (by ext; simp; ring))
        (hn.trans ((isPeriodic_thetaAbs ι Ω).le_divisionMax_of_mul_eq 3 n fun i => by simp; ring))
    simp only [divisionMax_three ι h₃ hΩ, mul_le_mul_iff_right₀ (thetaSup_pos ι h₃ hΩ), exp_le_exp] at this
    linarith
  have zero (x : Fin (g + g) → ℤ) : tropicalTheta ι Ω ((3⁻¹ : ℚ) • (Int.cast ∘ x)) = 0 := by
    obtain ⟨n, hn⟩ := hν.exists_third 0
    rw [zero_add] at hn
    have : tropicalTheta ι Ω 0 ≤ tropicalTheta ι Ω ((3⁻¹ : ℚ) • (Int.cast ∘ n)) := by simpa using le 0 n
    exact le_antisymm (by linarith [le x n]) (hν.nonneg _)
  refine (goodReduction_iff_tropicalTheta ι h₃ hΩ).2 fun x => le_antisymm (neg_nonneg.1 ?_) (hν.nonneg x)
  refine IsPeriodic.nonneg (ν := (-tropicalTheta ι Ω ·)) (fun x n => congrArg _ (hν.periodic x n)) (fun x => ?_) x
  obtain ⟨n, hn⟩ := hν.exists_third ((3 : ℚ) • x)
  rw [hn, smul_add, inv_smul_smul₀ three_ne_zero, tropicalTheta_add_of_eq_zero ι h₃ hΩ (zero n),
    ← tropicalTheta_add_of_eq_zero ι h₃ hΩ (zero 0)]
  simp

theorem goodReductionOfQuotient : GoodReductionOfQuotient ι := by
  intro g g' Ω Ω' α hΩ hΩ' hα onto good
  have num : α.num.map Int.cast = (α.den : ℚ) • α := by
    ext i j
    rw [Matrix.smul_apply, ← α.num_div_den i j, smul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 α.den_ne_zero)]
    rfl
  obtain ⟨A, hA⟩ := num ▸ hα.smul α.den
  obtain ⟨C, hC⟩ := isLipschitz_distSq ι h₃ hΩ hΩ' (φ := α.num) ⟨A, .trans (congrArg _ (by ext; simp)) hA⟩
  refine (goodReduction_iff_distSq ι h₃ hΩ').2 fun y => le_antisymm ?_ ((isFlat_distSq ι h₃ hΩ').nonneg _)
  obtain ⟨x, hx⟩ := onto ((α.den⁻¹ : ℚ) • y)
  simpa [(goodReduction_iff_distSq ι h₃ hΩ).1 good, num, smul_mulVec, hx, α.den_ne_zero] using hC x

end MainClauses.AnabelianReciprocity.ProP.Two
