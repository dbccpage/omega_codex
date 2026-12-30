import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.TorVanishing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.ActionMultiplicative
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
open scoped TensorProduct
namespace ArtinGaloisProofs.strict
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ιQ_eq' (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (o : O) :
    ιQ p O o = AdicCompletion.of (Ideal.span {AnnulusTensorVariable p O}) (AnnulusTensor p O) (o ⊗ₜ 1) := by
  rw [ιQ, RingHom.comp_apply, iRC, compMap_of, baseChangeInclusion_apply_eq_tmul_one]; rfl

theorem mem_of_ιQ (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (o : O) (k : ℕ)
    (h : ιQ p O o ∈ Ideal.span {AnnulusBaseChangeX p O} ^ k) : iR p O o ∈ Ideal.span {AnnulusTensorVariable p O} ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨y, hy⟩ := h
  have h1 := congrArg (AdicCompletion.evalₐ (Ideal.span {AnnulusTensorVariable p O}) k) hy
  rw [map_mul, map_pow, AnnulusBaseChangeX, ιQ_eq', ιQ_eq', AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of] at h1
  have h2 : ((PolynomialVariableImage p O ⊗ₜ[Polynomial ℤ_[p]] (1 : Q p) : AnnulusTensor p O)) ^ k ∈ Ideal.span {AnnulusTensorVariable p O} ^ k := by
    apply Ideal.pow_mem_pow
    apply Ideal.subset_span
    rw [Set.mem_singleton_iff, AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one]
  rw [← map_pow, (Ideal.Quotient.eq_zero_iff_mem).2 h2, mul_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at h1
  rwa [baseChangeInclusion_apply_eq_tmul_one]

theorem tilt_eq_zero_or_eq_zero_of_mul_eq_zero {x y : Fl p} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have e := congrArg nF h
  rw [PadicHodge.fl1.mul, (PadicHodge.fl1.zero 0).2 rfl, mul_eq_zero] at e
  exact e.imp (PadicHodge.fl1.zero x).1 (PadicHodge.fl1.zero y).1

theorem eq_zero_of_mulX_one_eq_zero {z : Fl p} (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) {c : ArtinGalois.FrobeniusAnnulusCircle.Circ p} (h : ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 c = 0) : c = 0 := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow at h
  have h1 : ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ 1 • c = 0 :=
    Finsupp.mapDomain_injective (add_left_injective ((1 : ℕ) : ℤ)) (h.trans Finsupp.mapDomain_zero.symm)
  have hv : ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ 1 ≠ 0 := by rw [pow_one]; exact ArtinGaloisProofs.CircleCohomologyDescent.varpi_ne_zero hz
  ext n
  have h2 := congrArg (fun f => f n) h1
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h2
  rcases tilt_eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3
  · exact absurd h3 hv
  · simpa using h3

end
end ArtinGaloisProofs.strict
