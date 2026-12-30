import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Statement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem finiteDimensional_adjoin_of_monogenic {k L : Type} [Field k] [Field L] [Algebra k L] {y : L} {Fs : Finset k} {th : L}
    (h : IsMonogenicModelData k y Fs th) : FiniteDimensional (IntermediateField.adjoin k {y}) L := by
  obtain ⟨-, -, -, Fb, hmon, hdeg, hev, -⟩ := h
  by_contra hfd
  have h0 : Module.finrank (IntermediateField.adjoin k {y}) L = 0 := Module.finrank_of_not_finite hfd
  rw [h0] at hdeg
  have h1 : Fb = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  rw [h1] at hev
  simp at hev

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K)
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ht : Idx X.J X.t → Kt)

def ScalingSubgroup : Subgroup (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) where
  carrier := ScalingGaloisElements X Kt yt ht
  one_mem' := fun i => ⟨1, by simp⟩
  mul_mem' := by
    intro a b ha hb i
    obtain ⟨c1, h1⟩ := ha i
    obtain ⟨c2, h2⟩ := hb i
    refine ⟨c1 * c2, ?_⟩
    have hc : a (algebraMap X.k Kt c2) = algebraMap X.k Kt c2 := by
      rw [IsScalarTower.algebraMap_apply X.k (IntermediateField.adjoin X.k {yt}) Kt]
      exact a.commutes _
    rw [AlgEquiv.mul_apply, h2, map_mul, hc, h1, map_mul]
    ring
  inv_mem' := by
    intro a ha i
    obtain ⟨c, h⟩ := ha i
    by_cases hc : c = 0
    · refine ⟨0, ?_⟩
      have : ht i = 0 := by
        apply a.injective
        rw [h, hc]; simp
      rw [this]; simp
    · refine ⟨c⁻¹, ?_⟩
      have hc' : a⁻¹ (algebraMap X.k Kt c) = algebraMap X.k Kt c := by
        rw [IsScalarTower.algebraMap_apply X.k (IntermediateField.adjoin X.k {yt}) Kt]
        exact a⁻¹.commutes _
      have e : ht i = algebraMap X.k Kt c * a⁻¹ (ht i) := by
        have := congrArg (a⁻¹ : Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) h
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, map_mul, hc'] at this
        exact this
      have hcK : algebraMap X.k Kt c ≠ 0 := by simpa using hc
      have h4 : algebraMap X.k Kt c⁻¹ * ht i = a⁻¹ (ht i) := by
        conv_lhs => rw [e]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      exact h4.symm

theorem mem_scalingSubgroup_iff (de) : de ∈ ScalingSubgroup X Kt yt ht ↔ de ∈ ScalingGaloisElements X Kt yt ht := Iff.rfl

theorem finite_algEquiv_adjoin_simple [FiniteDimensional (IntermediateField.adjoin X.k {yt}) Kt] :
    Finite (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) := inferInstance

end

end Hzk
end G
end PadicSections
