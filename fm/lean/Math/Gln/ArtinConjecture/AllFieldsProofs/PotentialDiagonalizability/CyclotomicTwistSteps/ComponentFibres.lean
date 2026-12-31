import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CyclotomicTwistNorm
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

theorem fib_nonempty {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData 𝒦 E)
    (ψ : SpecialFibreComponents E) : ∃ τ, X.j τ = ψ := by
  by_contra hne
  push Not at hne
  have hu : IsUnit (PadicHodge.red ψ (∏ τ, X.ξ τ)) := by
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun τ _ => X.inact τ ψ (fun h => hne τ h.symm)
  have hu2 := ((X.prod.map (PadicHodge.red ψ)).isUnit_iff).1 hu
  have hr : PadicHodge.red ψ ((1 : OE E) ⊗ₜ xi p) = - PadicHodge.pb p := by
    simp only [PadicHodge.red, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    exact PadicHodge.cc_xi
  rw [hr, PadicHodge.integerTilt_isUnit_iff_tiltNorm_eq_one, PadicHodge.tiltNorm_neg, PadicHodge.tiltNorm_pFlat₄] at hu2
  exact absurd hu2 DworkFamily.St.norm_p_lt.ne

end ArtinAllFieldsProofs.CyclotomicTwistNorm
