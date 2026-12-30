import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Part02

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace WeilPairingFormula

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingBilinear₂ PadicSections.G.WeilPairingData PadicSections.G.PairingDiscreteLogarithmMatrix Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {l : ℕ} [hl : Fact l.Prime]
  {ζ : ℕ → Ω} {n : Type} [Fintype n] {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T}

theorem sum_smul_levelVector (j : ℕ) (a : n → ℕ) (i' : n) :
    (∑ i, a i • vv (l := l) j i) i' = ((l : ℚ_[l]) ^ j)⁻¹ * (a i' : ℚ_[l]) := by
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i']
  · simp [vv, nsmul_eq_mul, mul_comm]
  · intro b _ hb
    simp [vv, Pi.single_apply, Ne.symm hb]
  · simp

theorem cl_of (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (z : n → ℤ_[l]) :
    ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (z i : ℚ_[l])) =
      cl T (∑ i, (z i).appr j • TorsionBasisLift₂ (ι := ι) j i) := by
  have e : cl T (∑ i, (z i).appr j • TorsionBasisLift₂ (ι := ι) j i) = ι (∑ i, (z i).appr j • vv j i) := by
    have h0 : cl T (∑ i, (z i).appr j • TorsionBasisLift₂ (ι := ι) j i) =
        QuotientAddGroup.mk' T.Λ (∑ i, (z i).appr j • TorsionBasisLift₂ (ι := ι) j i) := rfl
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, map_nsmul]
    exact congrArg (fun t => (z i).appr j • t) (Apt_cl j i)
  rw [e, ← sub_eq_zero, ← map_sub, hP.ker]
  intro i'
  rw [Pi.sub_apply, sum_smul_levelVector, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  have hm : z i' - ((z i').appr j : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := PadicInt.appr_spec j _
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hm
  have hm' : ‖(z i' : ℚ_[l]) - ((z i').appr j : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := hm
  rw [norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  rw [_root_.zpow_neg, zpow_natCast] at hm'
  have hpos : (0 : ℝ) < (l : ℝ) ^ j := pow_pos (by exact_mod_cast hl.out.pos) j
  calc (l : ℝ) ^ j * ‖(z i' : ℚ_[l]) - ((z i').appr j : ℚ_[l])‖ ≤ (l : ℝ) ^ j * ((l : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_left hm' hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

theorem term_mem (j : ℕ) (k a b : ℕ) (P x y : ℤ_[l])
    (hk : P - (k : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j})
    (ha : x - (a : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j})
    (hb : y - (b : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j}) :
    (k : ℤ_[l]) * ((a : ℤ_[l]) * b) - x * (P * y) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  have : (k : ℤ_[l]) * ((a : ℤ_[l]) * b) - x * (P * y) =
      -((P - k) * ((a : ℤ_[l]) * b)) - P * ((x - a) * b) - x * P * (y - b) := by ring
  rw [this]
  refine Ideal.sub_mem _ (Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hk))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ha))) (Ideal.mul_mem_left _ _ hb)

theorem formula (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (x y : n → ℤ_[l]) (A B : T.M)
    (hA : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (x i : ℚ_[l])) = cl T A)
    (hB : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (y i : ℚ_[l])) = cl T B) :
    T.ee (l ^ j) A B = ζ j ^ PadicInt.appr (x ⬝ᵥ (Psi ζ ι : Matrix n n ℤ_[l]) *ᵥ y) j := by
  have bj := hP.bil j
  have hS : ∀ z : n → ℤ_[l], ∑ i, (z i).appr j • TorsionBasisLift₂ (ι := ι) j i ∈ T.TorsionPreimageSubgroup (l ^ j) := fun z =>
    (T.TorsionPreimageSubgroup (l ^ j)).sum_mem fun i _ => WeilPairingBilinear₂.nsmul_mem (Apt_mem hP j i) _
  have dA : A - ∑ i, (x i).appr j • TorsionBasisLift₂ (ι := ι) j i ∈ T.Λ := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    show cl T A = cl T _
    rw [← hA, cl_of hP]
  have dB : B - ∑ i, (y i).appr j • TorsionBasisLift₂ (ι := ι) j i ∈ T.Λ := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    show cl T B = cl T _
    rw [← hB, cl_of hP]
  rw [weilPairing_congr bj (hS x) (hS y) dA dB, weilPairing_sum_nsmul_sum_nsmul bj _ _ (fun i => Apt_mem hP j i)
    (fun i => Apt_mem hP j i)]
  simp only [← pow_pairingExponent_eq_weilPairing hP, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  apply zeta_appr hP.zt
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i' _ => ?_
  exact term_mem j _ _ _ _ _ _ (by simpa using Psi_spec hP j i i')
    (PadicInt.appr_spec j (x i)) (PadicInt.appr_spec j (y i'))

end WeilPairingFormula
end G
end PadicSections
