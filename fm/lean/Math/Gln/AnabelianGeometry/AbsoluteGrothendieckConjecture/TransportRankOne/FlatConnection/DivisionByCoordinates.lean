import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.MaximalIndependentFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.GaugeCurvature

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def boundedFunctionSubring₂ (hD : PowerSeriesDivisionStep p) (hp : 3 ≤ p) (h : ℕ) : Subring (padicComplexPowerSeries p h) where
  carrier := {f | Bd p f}
  mul_mem' := fun ha hb => (((hD hp h).1 _ ha).2.2.1 _ hb).2
  one_mem' := by simpa using bounded_C₂ (p := p) (h := h) 1
  add_mem' := fun ha hb => (((hD hp h).1 _ ha).2.2.1 _ hb).1
  zero_mem' := by simpa using bounded_C₂ (p := p) (h := h) 0
  neg_mem' := fun ⟨B, hB⟩ => ⟨B, fun I => by rw [map_neg, norm_neg]; exact hB I⟩

variable (hD : PowerSeriesDivisionStep p) (hp : 3 ≤ p)
theorem B_H {h : ℕ} {f : padicComplexPowerSeries p h} (hf : f ∈ boundedFunctionSubring₂ hD hp h) : f ∈ polydiscFunctionSubring p h := ((hD hp h).1 _ hf).1
theorem dth_mem_B_of_mem {h : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) {f : padicComplexPowerSeries p h} (hf : f ∈ boundedFunctionSubring₂ hD hp h) :
    auxiliaryDerivationDatum p φ f ∈ boundedFunctionSubring₂ hD hp h := sum_mem fun i _ => mul_mem (bounded_C₂ _) (((hD hp h).1 _ hf).2.1 i)

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
include hD hp

theorem hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring {h : ℕ} {f g : padicComplexPowerSeries p h} (hf : f ∈ boundedFunctionSubring₂ hD hp h) (hg : HasGrowthOrderLeOne p g) : HasGrowthOrderLeOne p (f * g) :=
  ((hD hp h).1 _ hf).2.2.2.1 g hg

theorem O_sum {ι : Type} (s : Finset ι) {f : ι → padicComplexPowerSeries p (d + 1 + e)} (hf : ∀ i, HasGrowthOrderLeOne p (f i)) :
    HasGrowthOrderLeOne p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (HasGrowthOrderLeOne p) (hD hp _).2.1 (by
    simpa using hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring hD hp (zero_mem _) ((hD hp _).2.2.1 ⟨0, by omega⟩)) fun i _ => hf i

theorem O_t (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (j : Fin (d + 1)) : HasGrowthOrderLeOne p (t j) := by
  rw [th_eq_logCoordinate_castAdd₂ hHT hL]
  exact O_sum hD hp _ fun i => hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring hD hp (bounded_C₂ _) ((hD hp _).2.2.1 i)

theorem exists_eq_sum_coordinates_mul_bounded (hL : isLogHodgeTateDecomposition p d e c up t u) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : HasGrowthOrderLeOne p f)
    (h0 : ∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ f = 0) :
    ∃ (a : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a' : Fin e → padicComplexPowerSeries p (d + 1 + e)),
      (∀ j, a j ∈ boundedFunctionSubring₂ hD hp _) ∧ (∀ l, a' l ∈ boundedFunctionSubring₂ hD hp _) ∧ f = ∑ j, t j * a j + ∑ l, u l * a' l := by
  obtain ⟨b, hb, he⟩ := (hD hp _).2.2.2.1 f hf h0
  refine ⟨fun j => ∑ i, C (c j (Pi.single i 1)) * b i, fun l => ∑ i, C (up l (Pi.single i 1)) * b i,
    fun j => sum_mem fun i _ => mul_mem (bounded_C₂ _) (hb i), fun j => sum_mem fun i _ => mul_mem (bounded_C₂ _) (hb i), ?_⟩
  rw [he]
  simp only [hL _, add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_zero_of_sum_coordinates_mul_eq_zero (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (a : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a' : Fin e → padicComplexPowerSeries p (d + 1 + e))
    (ha : ∀ j, a j ∈ boundedFunctionSubring₂ hD hp _) (ha' : ∀ l, a' l ∈ boundedFunctionSubring₂ hD hp _) (h0 : ∑ j, t j * a j + ∑ l, u l * a' l = 0)
    (j : Fin (d + 1)) : a j = 0 := by
  have hA : ∀ k, Fin.append a a' k ∈ boundedFunctionSubring₂ hD hp _ := fun k => by
    induction k using Fin.addCases with
    | left j => simpa using ha j
    | right l => simpa using ha' l
  have h1 : ∑ k, invMatrixLogCoordinate c up k * Fin.append a a' k = 0 := by
    rw [Fin.sum_univ_add, ← h0]
    simp only [Fin.append_left, Fin.append_right, ← th_eq_logCoordinate_castAdd₂ hHT hL, ← u_eq_logCoordinate_natAdd₂ hHT hL]
  have h2 := (hD hp _).2.2.2.2 (fun i => ∑ k, C (linearFormMatrixInv c up k i) * Fin.append a a' k)
    (fun i => show _ ∈ boundedFunctionSubring₂ hD hp _ from sum_mem fun k _ => mul_mem (bounded_C₂ _) (hA k)) (by
      rw [← h1]
      simp only [invMatrixLogCoordinate, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have h3 : ∑ i, C (linearFormMatrix c up i (Fin.castAdd e j)) * ∑ k, C (linearFormMatrixInv c up k i) * Fin.append a a' k = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [congrFun h2 i, Pi.zero_apply, mul_zero]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul] at h3
  rw [Finset.sum_comm] at h3
  simp only [← Finset.sum_mul, ← map_sum, mul_comm (linearFormMatrix c up _ _), ← Matrix.mul_apply, linearFormMatrixInv_mul_linearFormMatrix hHT,
    Matrix.one_apply, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.append_left] at h3
  exact h3

omit hD hp in
theorem E_mem_polydiscFunctionSubring_and_evZ_eq_zero (hS : TorsionTranslationRingHom p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ polydiscFunctionSubring p _) :
    senDerivation₂ p d e c t f ∈ polydiscFunctionSubring p _ ∧ evZ p ζ (senDerivation₂ p d e c t f) = 0 := by
  have ht : ∀ j, t j ∈ polydiscFunctionSubring p _ ∧ evZ p ζ (t j) = 0 := fun j => by
    rw [th_eq_logCoordinate_castAdd₂ hHT hL, invMatrixLogCoordinate]
    have := fun i => mul_mem (C_mem_polydiscFunctionSubring (linearFormMatrixInv c up (Fin.castAdd e j) i)) (show _ ∈ polydiscFunctionSubring p _ from (hS _).2.2.1 i)
    refine ⟨sum_mem fun i _ => this i, ?_⟩
    rw [evZ_sum hS hζ _ this]
    exact Finset.sum_eq_zero fun i _ => by
      rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) ((hS _).2.2.1 i), evZ_log hS hζ, mul_zero]
  have hd := fun j => mul_mem (ht j).1 (show _ ∈ polydiscFunctionSubring p _ from Hd_dth hS (c j) f hf)
  rw [sz_E_eq]
  refine ⟨sum_mem fun j _ => hd j, ?_⟩
  rw [evZ_sum hS hζ _ hd]
  exact Finset.sum_eq_zero fun j _ => by rw [evZ_mul hS hζ (ht j).1 (Hd_dth hS (c j) f hf), (ht j).2, zero_mul]

end
end AbsoluteGrothendieck.TransportRankOne.Fl
