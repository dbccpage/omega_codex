import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.ColumnMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaColumnAveraging
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.JacquetShalikaBound GeneralLinearForms.Proofs₂.UnfoldingColumnMean

theorem main : AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_uni → ColumnAveragingUnderIntegral := by
  intro _ hM hQ hU k _ _ _ n p f hp mf iQ iZ
  obtain ⟨cQ, sQ, hq, D, mD, eD, hD⟩ := hQ k n p
  obtain ⟨ν, B, sν, hν, htr, hinv, hconj, -, mB, hB1, -, hB, hcol⟩ := hU k n p
  have Mk := hM k n
  have MA := hM (Ad k) n
  have mapQ : ∀ γ : GL (Fin n) k, IsUnipotentFromRow p γ → IsUnipotentFromRow p (rat γ : G k n) := fun γ h =>
    (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 p h)
  have mapZ : ∀ γ : GL (Fin n) k, IsUnipotentTrivialColumns₂ p γ → IsUnipotentTrivialColumns₂ p (rat γ : G k n) := fun γ h =>
    (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.2 p h)
  have hle : ColumnAuxiliarySubgroup Mk p ≤ ColumnParabolicSubgroup Mk p := fun γ h => (Mk.qz p hp.le γ).2 ⟨γ, 1, h, by simp⟩
  have : Countable (ColumnParabolicSubgroup Mk p) := cQ
  have : Countable (ColumnAuxiliarySubgroup Mk p) := (Subgroup.inclusion_injective hle).countable
  have key : ∫⁻ g, ∫⁻ y in B, f (y * g) ∂ν ∂qm k n p = ∫⁻ g, f g ∂qm k n p := by
    rw [eD]
    refine core (rat : GL (Fin n) k →* G k n) (ColumnParabolicSubgroup Mk p) (ColumnAuxiliarySubgroup Mk p) hle ?_ {y | IsUnipotentTrivialColumns₂ p y} (fun y hy => (MA.zs p).2.2 y hy) ?_ ν hν
      (fun δ hδ => (htr _ (mapZ δ hδ)).2) hinv (fun γ hγ => hconj γ hγ) B D mB mD hB hD Measure.haar ?_ hB1 f mf
      (fun γ hγ g => iQ γ g hγ)
    · intro γ hγ δ hδ
      have := (Mk.nor p p γ⁻¹ δ le_rfl ((Mk.qs p).2.2 γ hγ) hδ).1
      rw [inv_inv] at this
      exact this
    · intro γ hγ y hy
      have := (MA.nor p p (rat γ)⁻¹ y le_rfl ((MA.qs p).2.2 _ (mapQ γ hγ)) hy).1
      rw [inv_inv] at this
      exact this
    · intro f mf
      rw [← eD]
      exact hq f mf
  rw [← key]
  apply lintegral_congr
  intro g
  exact hcol hp (fun y => f (y * g)) (mf.comp (measurable_mul_const g))
    (fun z y hz => by simp only [mul_assoc, iZ z (y * g) hz])

end GeneralLinearForms.Proofs₂.JacquetShalikaColumnAveraging
