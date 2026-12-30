import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.CompactMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.DeterminantSlices.TranslationInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.RationalInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroOnePlaceFirst
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem logNormDet_mul_eq_add₂ (hl : IdeleLogNormProperties k) (a b : G k m) : lnd (a * b) = lnd a + lnd b := by
  unfold lnd; rw [map_mul, hl.mul]

theorem tr0 (hR : St_right) (hl : IdeleLogNormProperties k) (Mk : MatApi k m) (MA : MatApi (Ad k) m) (w : ℂ) (H : G k m → ℂ) (hH : Measurable H) (hZ : IsInvariantUnipotentTrivialColumns 0 H)
    (y : G k m) (hy : lnd y = 0) :
    (IntegrableOn (fun g => H (g * y) * exp (w * lnd g)) {g | lnd g < 0} (qm k m 0) ↔ IntegrableOn (fun g => H g * exp (w * lnd g)) {g | lnd g < 0} (qm k m 0)) ∧
    ∫ g in {g | lnd g < 0}, H (g * y) * exp (w * lnd g) ∂qm k m 0 = ∫ g in {g | lnd g < 0}, H g * exp (w * lnd g) ∂qm k m 0 := by
  have hlc : Continuous (lnd : G k m → ℝ) := hl.cont.comp Matrix.GeneralLinearGroup.continuous_det
  set S := {g : G k m | lnd g < 0} with hSdef
  have hS : MeasurableSet S := (isOpen_lt hlc continuous_const).measurableSet
  set F : G k m → ℂ := fun g => H g * exp (w * lnd g) with hF
  have hFm : Measurable F := hH.mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp hlc))).measurable
  have hSy : ∀ g, g * y ∈ S ↔ g ∈ S := by
    intro g; simp only [hSdef, Set.mem_setOf_eq, logNormDet_mul_eq_add₂ hl, hy, add_zero]
  have hlγ : ∀ γ : GL (Fin m) k, IsUnipotentFromRow 0 γ → ∀ g, lnd (rat γ * g) = lnd g := by
    intro γ hγ g
    have hz := EulerFactorisationNonvanishing.uni_rat Mk MA hγ
    have hu : Uni (rat γ : G k m) := ((MA.z0 _).2.1).2 hz
    have hd : lnd (rat γ : G k m) = 0 := by
      unfold lnd; rw [(MA.z0 _).2.2.2.2.2.2 hu]
      have := hl.mul 1 1
      rw [mul_one] at this; linarith
    rw [logNormDet_mul_eq_add₂ hl, hd, zero_add]
  have hF0m : Measurable (S.indicator F) := hFm.indicator hS
  have hQ0 : IsInvariantRationalUnipotentFromRow 0 (S.indicator F) := by
    intro γ g hγ
    have e1 : F (rat γ * g) = F g := by
      simp only [hF]; rw [hZ _ g (EulerFactorisationNonvanishing.uni_rat Mk MA hγ), hlγ γ hγ]
    have e2 : rat γ * g ∈ S ↔ g ∈ S := by simp only [hSdef, Set.mem_setOf_eq, hlγ γ hγ]
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem (e2.2 hg), Set.indicator_of_mem hg, e1]
    · rw [Set.indicator_of_notMem (fun h => hg (e2.1 h)), Set.indicator_of_notMem hg]
  have h1 : (fun g => S.indicator F (g * y)) = S.indicator (fun g => H (g * y) * exp (w * lnd g)) := by
    funext g
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem ((hSy g).2 hg), Set.indicator_of_mem hg]; simp only [hF, logNormDet_mul_eq_add₂ hl, hy, add_zero]
    · rw [Set.indicator_of_notMem (fun h => hg ((hSy g).1 h)), Set.indicator_of_notMem hg]
  have := SliceTranslationInvariance.main (G k m) (G k m) (qm k m 0) (qm k m 0) (fun g => S.indicator F (g * y)) (S.indicator F) 1 one_pos
    (hF0m.comp (continuous_mul_const y).measurable) hF0m (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hR k m 0 (h ∘ S.indicator F) (hh.comp hF0m) (fun γ g hγ => by
        simp only [Function.comp, hQ0 γ g hγ])).1 y)
  rw [h1, integrable_indicator_iff hS, integrable_indicator_iff hS, integral_indicator hS, integral_indicator hS, Complex.ofReal_one, one_mul] at this
  exact this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.St_right → ForcedZeros.CompactMeanIntegrable := by
  intro hb hc hl hm hR k _ _ _ m v J _ κ H κ₀ s₀ P K hJ hκ hH hZ hint hCont
  obtain ⟨Jf, h1, h2, h3, h4⟩ := hCont
  refine ⟨Jf, h1, h2, h3, fun s hs => ?_⟩
  rw [← h4 s hs]
  have hy : ∀ j, lnd (finitePlaceEmbedding v (κ j) : G k m) = 0 := fun j =>
    EulerFactorisationIwasawaSplitting.logNormDet_eq_zero_of_integral (hb k) (hl k) _ ((hc k m).jF v _).1 fun u => by
      by_cases hu : u = v
      · subst hu; rw [((hc k m).jF u _).2.1]; exact hκ j
      · rw [((hc k m).jF v _).2.2 u hu]; exact one_mem _
  have htr := fun j => tr0 hR (hl k) (hm k m) (hm (Ad k) m) (s - κ₀) H hH hZ _ (hy j)
  have hI : IntegrableOn (fun g => H g * exp ((s - κ₀) * lnd g)) {g | lnd g < 0} (qm k m 0) := (hint s hs).integrableOn
  have hcard : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : (fun g => mv v κ H g * exp ((s - κ₀) * lnd g)) = fun g => (Fintype.card J : ℂ)⁻¹ * ∑ j, H (g * finitePlaceEmbedding v (κ j)) * exp ((s - κ₀) * lnd g) := by
    funext g; unfold mv; rw [mul_assoc, Finset.sum_mul]
  rw [e, integral_const_mul, integral_finsetSum _ fun j _ => (htr j).1.2 hI]
  simp only [(htr _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end GeneralLinearForms.Proofs₂.ForcedZeroOnePlaceFirst
