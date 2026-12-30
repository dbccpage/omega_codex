import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.FoxCalculus.FoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem dZ_add_smul {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (m m' : Fin R → padicIntMvPowerSeries p h) (c : padicIntMvPowerSeries p h) :
    dZ p δ (m + c • m') = dZ p δ m + c * dZ p δ m' := by
  simp only [dZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc]

theorem dZ_single {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (r : Fin R) :
    dZ p δ (Pi.single r 1) = th p (δ r) - 1 := by
  simp only [dZ]
  rw [Finset.sum_eq_single r (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp)]
  simp

theorem fin_castAdd_zero_eq {R : ℕ} (r : Fin R) : (Fin.castAdd 0 r : Fin (R + 0)) = r := Fin.ext rfl

theorem isLocallyConstant_toZModPow_of_isHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) :
    IsLocallyConstant fun v : V => fun j => PadicInt.toZModPow k (ab (v : F) j) :=
  isLocallyConstant_pi_fin fun j => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict

theorem dZ_foxDerivative_eq_th_sub_one₂ {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : Data p M act c up U) : ∀ v ∈ M.V, dZ p (del p M) (M.D v) = th p (M.ab v) - 1 := by
  obtain ⟨hP, hF, -⟩ := hD
  have hb : IsFreeProPBasis p M.V M.R M.b := M.ex.2.1
  have hab := hP.2.2.1
  intro v hv
  have key := crossedMap_ext_of_basis (p := p) (h := M.h) hb (a := fun v : M.V => M.ab (v : X.F))
    (fun v w => abelianCoords_mul hab v.2 w.2) (isLocallyConstant_toZModPow_of_isHom hab)
    (E1 := fun v : M.V => dZ p (del p M) (M.D (v : X.F))) (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1)
    (fun v w => by
      show dZ p (del p M) (M.D ((v : X.F) * w)) = _
      rw [hF.1 v v.2 w w.2, dZ_add_smul])
    (fun v w => by
      show th p (M.ab ((v : X.F) * w)) - 1 = _
      rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add]; ring)
    (fun k => by
      have e : (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (dZ p (del p M) (M.D (v : X.F)))) =
          fun v : M.V => ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) *
            Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (del p M r) - 1) := by
        funext v; simp only [dZ, map_sum, map_mul]
      rw [e]
      exact (isLocallyConstant_pi_fin (f := fun v : M.V => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r))
        fun r => hF.2.2.2.1 k r).comp fun g => ∑ r, g r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (del p M r) - 1))
    (fun k => by
      simp only [map_sub, map_one]
      exact (isLocallyConstant_mk_binomialMonomial hab k).sub (IsLocallyConstant.const _))
    (fun r => by
      show dZ p (del p M) (M.D ((M.b r : M.V) : X.F)) = th p (M.ab ((M.b r : M.V) : X.F)) - 1
      rw [hF.2.1 r, fin_castAdd_zero_eq, dZ_single]; rfl)
    ⟨v, hv⟩
  exact key

variable (p) in
def coeffDivisibilityIdeal (h K : ℕ) : Ideal (padicIntMvPowerSeries p h) where
  carrier := {f | ∀ I : Fin h →₀ ℕ, (p : ℤ_[p]) ^ (K - I.degree) ∣ coeff I f}
  add_mem' := fun ha hb I => by rw [map_add]; exact dvd_add (ha I) (hb I)
  zero_mem' := fun I => by rw [map_zero]; exact dvd_zero _
  smul_mem' := fun r f hf I => by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have hdeg : q.2.degree ≤ I.degree := by rw [← hq', map_add]; omega
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans (hf q.2)) _

theorem maximalIdeal_le_coeffFiltration_one (h : ℕ) : padicSeriesMaximalIdeal p h ≤ coeffDivisibilityIdeal p h 1 := by
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | ⟨i, rfl⟩) I
  · rw [coeff_C]
    split_ifs with hI
    · subst hI; simp
    · exact dvd_zero _
  · rw [coeff_X]
    split_ifs with hI
    · subst hI; simp
    · exact dvd_zero _

theorem coeffFiltration_mul_one_le_succ (h K : ℕ) : coeffDivisibilityIdeal p h K * coeffDivisibilityIdeal p h 1 ≤ coeffDivisibilityIdeal p h (K + 1) := by
  refine Ideal.mul_le.2 fun a ha b hb I => ?_
  show (p : ℤ_[p]) ^ (K + 1 - I.degree) ∣ coeff I (a * b)
  rw [coeff_mul]
  refine Finset.dvd_sum fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have hdeg : I.degree = q.1.degree + q.2.degree := by rw [← hq', map_add]
  refine (pow_dvd_pow _ (?_ : K + 1 - I.degree ≤ (K - q.1.degree) + (1 - q.2.degree))).trans ?_
  · omega
  · rw [pow_add]; exact mul_dvd_mul (ha q.1) (hb q.2)

theorem maximalIdeal_pow_le_coeffFiltration (h K : ℕ) : padicSeriesMaximalIdeal p h ^ K ≤ coeffDivisibilityIdeal p h K := by
  induction K with
  | zero => intro f _ I; simp
  | succ K ih => rw [pow_succ]; exact (Ideal.mul_mono ih (maximalIdeal_le_coeffFiltration_one h)).trans (coeffFiltration_mul_one_le_succ h K)

theorem continuous_coeff_of_locallyConstant_mod_pow {Y : Type} [TopologicalSpace Y] {h : ℕ} (f : Y → padicIntMvPowerSeries p h)
    (hf : ∀ k, IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (f y)) (I : Fin h →₀ ℕ) :
    Continuous fun y => coeff I (f y) := by
  refine AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.continuous_of_isLocallyConstant_toZModPow p _ fun k => ?_
  rw [IsLocallyConstant.iff_exists_open]
  intro y0
  refine ⟨_, (hf (k + I.degree)).isOpen_fiber (Ideal.Quotient.mk _ (f y0)), rfl, fun y hy => ?_⟩
  have h1 : f y - f y0 ∈ padicSeriesMaximalIdeal p h ^ (k + I.degree) := Ideal.Quotient.eq.1 hy
  have h2 := maximalIdeal_pow_le_coeffFiltration h _ h1 I
  rw [Nat.add_sub_cancel, map_sub] at h2
  rw [← sub_eq_zero, ← map_sub, ← pow_dvd_iff_toZModPow_eq_zero₃]
  exact h2

theorem evZ_iA_eq_ev {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : evZ p ζ (iA p f) = AbsoluteGrothendieck.DeterminantFactorization.ev p ζ f := by
  simp only [evZ, evalCpPowerSeries, iA, AbsoluteGrothendieck.DeterminantFactorization.ev, evalPadicIntSeries, coeff_map]

end AbsoluteGrothendieck.TransportRankOne.Cof
