import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingAntisymmetric

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace WeilPairingDetUnit

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingBilinear₂ PadicSections.G.WeilPairingData PadicSections.G.PairingDiscreteLogarithmMatrix PadicSections.G.WeilPairingFormula PadicSections.G.WeilPairingAntisymmetry Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {l : ℕ} [hl : Fact l.Prime]
  {ζ : ℕ → Ω} {n : Type} [Fintype n] {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T}

theorem det_unit (hP : WeilPairingHypotheses T ζ ι) : IsUnit (Matrix.of (Psi ζ ι)).det := by
  by_contra hdet
  have hmem : (Matrix.of (Psi ζ ι)).det ∈ IsLocalRing.maximalIdeal ℤ_[l] :=
    (IsLocalRing.mem_maximalIdeal _).2 hdet
  have h0 : PadicInt.toZMod (Matrix.of (Psi ζ ι)).det = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hmem
  rw [RingHom.map_det] at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  let x : n → ℤ_[l] := fun i => ((c i).val : ℤ_[l])
  have hxc : ∀ i, PadicInt.toZMod (x i) = c i := fun i => by simp [x]
  have hvm : ∀ i', (x ᵥ* (Matrix.of (Psi ζ ι))) i' ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    intro i'
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    have := congrFun hc i'
    simp only [vecMul, dotProduct, map_sum, map_mul, hxc] at this ⊢
    simpa [RingHom.mapMatrix_apply, Matrix.of_apply] using this
  have hz : ∀ y : n → ℤ_[l], x ⬝ᵥ (Matrix.of (Psi ζ ι)) *ᵥ y ∈ Ideal.span {(l : ℤ_[l]) ^ 1} := by
    intro y
    rw [dotProduct_mulVec, span_one]
    exact Ideal.sum_mem _ fun i' _ => Ideal.mul_mem_right _ _ (hvm i')
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (ι (((l : ℚ_[l]) ^ 1)⁻¹ • fun i => (x i : ℚ_[l])))
  have hne : ((l : ℚ_[l]) ^ 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
  have hAm : A ∈ T.TorsionPreimageSubgroup (l ^ 1) := by
    refine mem_torsion_of_norm_pow_mul_le_one hP hA 1 fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
    exact (x i).2
  have hAΛ : A ∈ T.Λ := by
    refine hP.nd A hAm fun B hB => ?_
    obtain ⟨w, hw⟩ := (hP.ran (cl T B)).2 ⟨1, by
      show ((l ^ 1 • B : T.M) : ThetaQuotientGroup T) = 0
      exact (QuotientAddGroup.eq_zero_iff _).2 hB⟩
    have hlw : ∀ i, ‖((l : ℚ_[l]) ^ 1 * w i)‖ ≤ 1 := by
      have : ι ((l ^ 1 : ℕ) • w) = 0 := by
        rw [map_nsmul, hw]
        show ((l ^ 1 • B : T.M) : ThetaQuotientGroup T) = 0
        exact (QuotientAddGroup.eq_zero_iff _).2 hB
      intro i
      have := (hP.ker _).1 this i
      simpa [nsmul_eq_mul] using this
    let y : n → ℤ_[l] := fun i => ⟨_, hlw i⟩
    have hy : ι (((l : ℚ_[l]) ^ 1)⁻¹ • fun i => (y i : ℚ_[l])) = cl T B := by
      rw [← hw]
      congr 1
      funext i
      show ((l : ℚ_[l]) ^ 1)⁻¹ * ((l : ℚ_[l]) ^ 1 * w i) = w i
      rw [inv_mul_cancel_left₀ hne]
    rw [formula hP 1 x y A B hA.symm hy]
    have hz' : x ⬝ᵥ (Psi ζ ι : Matrix n n ℤ_[l]) *ᵥ y ∈ Ideal.span {(l : ℤ_[l]) ^ 1} := hz y
    have := zeta_appr hP.zt 1 0 _ (by
      rw [Nat.cast_zero, zero_sub]; exact (Ideal.neg_mem_iff _).2 hz')
    rw [← this, pow_zero]
  have h1 : ι (((l : ℚ_[l]) ^ 1)⁻¹ • fun i => (x i : ℚ_[l])) = 0 := by
    rw [← hA]; exact (QuotientAddGroup.eq_zero_iff _).2 hAΛ
  apply hc0
  funext i
  have h2 := (hP.ker _).1 h1 i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, pow_one, Padic.norm_p, inv_inv] at h2
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  have h3 : ‖x i‖ ≤ (l : ℝ) ^ (-(1 : ℕ) : ℤ) := by
    rw [_root_.zpow_neg, zpow_natCast, pow_one]
    show ‖(x i : ℚ_[l])‖ ≤ (l : ℝ)⁻¹
    calc ‖(x i : ℚ_[l])‖ = (l : ℝ)⁻¹ * ((l : ℝ) * ‖(x i : ℚ_[l])‖) := by field_simp
      _ ≤ (l : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hl0.le)
      _ = (l : ℝ)⁻¹ := mul_one _
  have h4 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h3
  rw [span_one, ← PadicInt.ker_toZMod, RingHom.mem_ker, hxc] at h4
  exact h4

end WeilPairingDetUnit
end G
end PadicSections
