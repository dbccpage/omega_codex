import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.ClosedForm

namespace AbsoluteGrothendieck.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sz_E_eq {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c t f = ∑ j, t j * auxiliaryDerivationDatum p (c j) f := by
  simp only [senDerivation₂, auxiliaryDerivationDatum, invariantDerivationPadicComplex, powerSeriesPartialDeriv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem coefficientwiseDerivation_sum_C_mul {CC : Type} [NontriviallyNormedField CC] (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC}
    (hD : isLogDerivations S D) (k : Fin S.g) (f : Fin S.g → PowerSeries CC)
    (hf : ∀ j n, PowerSeries.coeff n (f j) ∈ S.FF) (hy : ∀ j, S.y j ∈ S.FF) :
    CoefficientwiseDerivation₂ (D k) (∑ j, PowerSeries.C (S.y j) * f j) =
      PowerSeries.C (S.y k) * f k + ∑ j, PowerSeries.C (S.y j) * CoefficientwiseDerivation₂ (D k) (f j) := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, map_sum, map_add, PowerSeries.coeff_C_mul]
  have h1 : ∀ s : Finset (Fin S.g), D k (∑ j ∈ s, S.y j * PowerSeries.coeff n (f j)) =
      ∑ j ∈ s, D k (S.y j * PowerSeries.coeff n (f j)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have := (hD k).2.2.2.1 0 S.C'.zero_mem
      simpa using this
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, (hD k).2.1 _ (mul_mem (hy i) (hf i n)) _
        (sum_mem fun j _ => mul_mem (hy j) (hf j n)), ih]
  rw [h1]
  have h2 : ∀ j, D k (S.y j * PowerSeries.coeff n (f j)) =
      (if k = j then S.y j * PowerSeries.coeff n (f j) else 0) + S.y j * D k (PowerSeries.coeff n (f j)) := by
    intro j
    rw [(hD k).2.2.1 _ (hy j) _ (hf j n), (hD k).2.2.2.2.1 j]
    split_ifs <;> ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sz_comm {A : Type} [CommRing A] {m n : ℕ} (θ : Fin n → A) (s g : A) (dg : Fin n → A)
    (C : Fin n → Matrix (Fin m) (Fin m) A) (dC : Fin n → Fin n → Matrix (Fin m) (Fin m) A) (k : Fin n)
    (hF : ∀ j, g • dC k j - dg k • C j - (g • dC j k - dg j • C k) + (C k * C j - C j * C k) = 0) :
    g • (θ k • C k + ∑ j, (θ j * (θ k * s)) • dC k j) - (θ k * s * dg k) • (∑ j, θ j • C j) +
      s • ((θ k • C k) * (∑ j, θ j • C j) - (∑ j, θ j • C j) * (θ k • C k)) -
      (g • (θ k • C k + (s * θ k) • ∑ j, θ j • dC j k) - ((∑ j, θ j * dg j) * s) • θ k • C k) = 0 := by
  have h : ∑ j, (θ k * s * θ j) • (g • dC k j - dg k • C j - (g • dC j k - dg j • C k) +
      (C k * C j - C j * C k)) = 0 := Finset.sum_eq_zero fun j _ => by rw [hF j, smul_zero]
  rw [← h]
  simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, smul_add, smul_sub, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∀ j, g * (θ j * (θ k * s)) = θ k * s * θ j * g := fun j => by ring
  have e2 : ∀ j, θ k * s * dg k * θ j = θ k * s * θ j * dg k := fun j => by ring
  have e3 : ∀ j, s * (θ j * θ k) = θ k * s * θ j := fun j => by ring
  have e3' : ∀ j, s * (θ k * θ j) = θ k * s * θ j := fun j => by ring
  have e4 : ∀ j, g * (s * θ k * θ j) = θ k * s * θ j * g := fun j => by ring
  have e5 : ∀ j, θ j * dg j * s * θ k = θ k * s * θ j * dg j := fun j => by ring
  simp only [e1, e2, e3, e3', e4, e5]
  abel

end
end AbsoluteGrothendieck.TransportRankOne.S0
