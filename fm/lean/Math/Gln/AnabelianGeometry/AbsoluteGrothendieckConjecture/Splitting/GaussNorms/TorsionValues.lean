import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.OperatorOnRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf

namespace AbsoluteGrothendieck.WeightTowerSplitting.Bd
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.L0 (shift)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem evA_zA (ζ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : evA p ζ (zA p f) = ev p ζ f := by
  rw [← Pt.taylorCoeffAt_zero_eq_evA₂, Pt.taylorCoeffAt_zA_zero]

def holomorphicEvalHom {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : openDiscConvergentSubring p h →+* ℂ_[p] :=
  (MvPowerSeries.constantCoeff (σ := Fin h) (R := ℂ_[p])).comp (openDiscShiftRingHom hζ)
theorem holomorphicEvalHom_apply {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (f : openDiscConvergentSubring p h) : holomorphicEvalHom hζ f = evA p ζ f := rfl

variable {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ)
include hζ
theorem evA_add {f g : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (hg : g ∈ openDiscConvergentSubring p h) :
    evA p ζ (f + g) = evA p ζ f + evA p ζ g := (holomorphicEvalHom hζ).map_add ⟨f, hf⟩ ⟨g, hg⟩
theorem evA_mul {f g : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (hg : g ∈ openDiscConvergentSubring p h) :
    evA p ζ (f * g) = evA p ζ f * evA p ζ g := (holomorphicEvalHom hζ).map_mul ⟨f, hf⟩ ⟨g, hg⟩
theorem evA_sub {f g : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (hg : g ∈ openDiscConvergentSubring p h) :
    evA p ζ (f - g) = evA p ζ f - evA p ζ g := by
  rw [eq_sub_iff_add_eq, ← evA_add hζ (sub_mem hf hg) hg, sub_add_cancel]
theorem evA_sum {ι : Type*} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) (hf : ∀ i, f i ∈ openDiscConvergentSubring p h) :
    evA p ζ (∑ i ∈ s, f i) = ∑ i ∈ s, evA p ζ (f i) := by
  have := map_sum (holomorphicEvalHom hζ) (fun i => (⟨f i, hf i⟩ : openDiscConvergentSubring p h)) s
  simpa only [holomorphicEvalHom_apply, AddSubmonoidClass.coe_finsetSum] using this
theorem evA_EA_eq_zero (N : Matrix (Fin h) (Fin h) ℂ_[p]) {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) :
    evA p ζ (LogarithmicVectorField p N f) = 0 := by
  have h0 : ∀ j : Fin h, MvPowerSeries.constantCoeff (logOneAddX₂ p j) = 0 := fun j => by
    show logOneAddX₂ p j 0 = 0
    simp [logOneAddX₂]
  rw [evA, shift_discEuler_comm N hζ hf, discEuler_eq_sum_pderiv]
  simp [h0]
omit hζ
theorem evA_C₂ (ζ : Fin h → ℂ_[p]) (c : ℂ_[p]) : evA p ζ (MvPowerSeries.C c) = c := by
  rw [evA, torsionShift_C₃, MvPowerSeries.constantCoeff_C]

theorem bd_Rel (p : ℕ) [Fact p.Prime] : R.SenOperatorPreservesCycles p := by
  intro A act U N T s hG hP ζ hζ
  funext r
  have hT : ∀ i j, T i j ∈ openDiscConvergentSubring p A.h := fun i j ρ hρ => hG.2.1.1.2.2.1 ρ hρ i j
  have e := congrArg (evA p ζ) ((hP A act U N T hG.1 hG.2.1).2.2.1 r)
  rw [evA_EA_eq_zero hζ N (zA_mem_H _), evA_sum hζ _ _ fun l => mul_mem (hT l r) (zA_mem_H _)] at e
  rw [Pi.zero_apply, ← e, vecMul, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [evA_mul hζ (hT l r) (zA_mem_H _), evA_zA, mul_comm]
  rfl

end
end AbsoluteGrothendieck.WeightTowerSplitting.Bd
