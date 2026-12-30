import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


theorem hensel {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] (P : Polynomial 𝔒) (m : P.Monic) :
    ∃ (Q R : Polynomial 𝔒) (d : ℕ), Q.map (residue 𝔒) = Polynomial.X ^ d ∧ IsUnit (R.coeff 0) ∧ P = Q * R := by
  have := ArtinSoluble.CA.IsCNL.isAdicComplete (R := 𝔒)
  have hP : (P : PowerSeries 𝔒).map (residue 𝔒) ≠ 0 := by
    rw [← Polynomial.polynomial_map_coe, Ne, Polynomial.coe_eq_zero_iff]
    exact (m.map _).ne_zero
  obtain ⟨Q, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hP
  obtain ⟨hQ, hu, e⟩ := H
  have hdeg : Q.degree = ((Q : PowerSeries 𝔒).map (Ideal.Quotient.mk (maximalIdeal 𝔒))).order.toNat := by
    have hc : Q.natDegree = ((Q : PowerSeries 𝔒).map (Ideal.Quotient.mk (maximalIdeal 𝔒))).order :=
      hQ.coe_natDegree_eq_order_map (Q : PowerSeries 𝔒) 1 (by simp) (by simp)
    rw [← hc, ENat.toNat_natCast, Polynomial.degree_eq_natDegree hQ.monic.ne_zero]
  have hr : (P %ₘ Q).degree < ((Q : PowerSeries 𝔒).map (Ideal.Quotient.mk (maximalIdeal 𝔒))).order.toNat :=
    (Polynomial.degree_modByMonic_lt P hQ.monic).trans_eq hdeg
  have heq : (Q : PowerSeries 𝔒) * ((P /ₘ Q : Polynomial 𝔒) : PowerSeries 𝔒) + ((P %ₘ Q : Polynomial 𝔒) : PowerSeries 𝔒)
      = (Q : PowerSeries 𝔒) * h + ((0 : Polynomial 𝔒) : PowerSeries 𝔒) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_add, add_comm, Polynomial.modByMonic_add_div, Polynomial.coe_zero, add_zero]
    exact e
  obtain ⟨h1, h2⟩ := hQ.isWeierstrassDivisorAt'.eq_of_mul_add_eq_mul_add hr
    (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _) heq
  refine ⟨Q, P /ₘ Q, Q.natDegree, hQ.map_eq_X_pow, ?_, ?_⟩
  · have := PowerSeries.isUnit_iff_constantCoeff.1 hu
    rwa [← h1, Polynomial.constantCoeff_coe] at this
  · conv_lhs => rw [← Polynomial.modByMonic_add_div P Q, h2, zero_add]


end ArtinAllFieldsProofs.FiniteSlopeHomology
