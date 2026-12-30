import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.RestrictionRingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.TorsionPointValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogBoundedDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.CoefficientDerivation

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (hS : TorsionTranslationRingHom p) {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
include hS hζ

theorem torsionShift_add₂ {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    shift p ζ (f + g) = shift p ζ f + shift p ζ g := (((hS h).2.2.2.2.2 ζ hζ).2.1 f g hf hg).1
theorem torsionShift_mul₂ {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    shift p ζ (f * g) = shift p ζ f * shift p ζ g := (((hS h).2.2.2.2.2 ζ hζ).2.1 f g hf hg).2
theorem torsionShift_C₂ (a : ℂ_[p]) : shift p ζ (MvPowerSeries.C a : padicComplexPowerSeries p h) = MvPowerSeries.C a :=
  ((hS h).2.2.2.2.2 ζ hζ).2.2.1 a
theorem torsionShift_sum {ι : Type} (t : Finset ι) {f : ι → padicComplexPowerSeries p h} (hf : ∀ i, f i ∈ polydiscFunctionSubring p h) :
    shift p ζ (∑ i ∈ t, f i) = ∑ i ∈ t, shift p ζ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using torsionShift_C₂ hS hζ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, torsionShift_add₂ hS hζ (hf a) (sum_mem fun i _ => hf i), ih]
theorem sh_log (a : Fin h → ℂ_[p]) : (∑ i, MvPowerSeries.C (a i) * logOneAddX₂ p i) ∈ polydiscFunctionSubring p h ∧
    shift p ζ (∑ i, MvPowerSeries.C (a i) * logOneAddX₂ p i) = ∑ i, MvPowerSeries.C (a i) * logOneAddX₂ p i := by
  have hm : ∀ i, MvPowerSeries.C (a i) * logOneAddX₂ p i ∈ polydiscFunctionSubring p h := fun i =>
    mul_mem (C_mem_polydiscFunctionSubring _) ((hS h).2.2.1 i)
  refine ⟨sum_mem fun i _ => hm i, ?_⟩
  rw [torsionShift_sum hS hζ _ hm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [torsionShift_mul₂ hS hζ (C_mem_polydiscFunctionSubring _) ((hS h).2.2.1 i), torsionShift_C₂ hS hζ, ((hS h).2.2.2.2.2 ζ hζ).2.2.2.2.2.1]
theorem dth_mem_and_shift_dth (c : padicRationalSpace p h →+ ℂ_[p]) {f : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) :
    auxiliaryDerivationDatum p c f ∈ polydiscFunctionSubring p h ∧ shift p ζ (auxiliaryDerivationDatum p c f) = auxiliaryDerivationDatum p c (shift p ζ f) := by
  have hm : ∀ i, MvPowerSeries.C (c (Pi.single i 1)) * invariantDerivationPadicComplex p i f ∈ polydiscFunctionSubring p h := fun i =>
    mul_mem (C_mem_polydiscFunctionSubring _) ((hS h).2.2.2.1 i f hf)
  refine ⟨sum_mem fun i _ => hm i, ?_⟩
  rw [auxiliaryDerivationDatum, auxiliaryDerivationDatum, torsionShift_sum hS hζ _ hm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [torsionShift_mul₂ hS hζ (C_mem_polydiscFunctionSubring _) ((hS h).2.2.2.1 i f hf), torsionShift_C₂ hS hζ,
      ((hS h).2.2.2.2.2 ζ hζ).2.2.2.2.2.2.1 i f hf]
end

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {ζ : Fin (d + 1 + e) → ℂ_[p]}

theorem torsionShift_log_combinations (hS : TorsionTranslationRingHom p) (hζ : IsPrimePowerTorsionPoint p ζ) (hHT : openActionHodgeTateData p d e act c up)
    (hL : isLogHodgeTateDecomposition p d e c up t u) :
    (∀ j, t j ∈ polydiscFunctionSubring p _ ∧ shift p ζ (t j) = t j) ∧ ∀ l, u l ∈ polydiscFunctionSubring p _ ∧ shift p ζ (u l) = u l := by
  refine ⟨fun j => ?_, fun l => ?_⟩
  · rw [th_eq_logCoordinate_castAdd₂ hHT hL, invMatrixLogCoordinate]
    exact sh_log hS hζ _
  · rw [u_eq_logCoordinate_natAdd₂ hHT hL, invMatrixLogCoordinate]
    exact sh_log hS hζ _

theorem sh_E (hS : TorsionTranslationRingHom p) (hζ : IsPrimePowerTorsionPoint p ζ) (hHT : openActionHodgeTateData p d e act c up)
    (hL : isLogHodgeTateDecomposition p d e c up t u) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ polydiscFunctionSubring p _) :
    senDerivation₂ p d e c t f ∈ polydiscFunctionSubring p _ ∧ shift p ζ (senDerivation₂ p d e c t f) = senDerivation₂ p d e c t (shift p ζ f) := by
  have ht := (torsionShift_log_combinations hS hζ hHT hL).1
  have hm : ∀ j, t j * auxiliaryDerivationDatum p (c j) f ∈ polydiscFunctionSubring p _ := fun j => mul_mem (ht j).1 (dth_mem_and_shift_dth hS hζ _ hf).1
  rw [sz_E_eq, sz_E_eq]
  refine ⟨sum_mem fun j _ => hm j, ?_⟩
  rw [torsionShift_sum hS hζ _ hm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [torsionShift_mul₂ hS hζ (ht j).1 (dth_mem_and_shift_dth hS hζ _ hf).1, (ht j).2, (dth_mem_and_shift_dth hS hζ _ hf).2]

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
