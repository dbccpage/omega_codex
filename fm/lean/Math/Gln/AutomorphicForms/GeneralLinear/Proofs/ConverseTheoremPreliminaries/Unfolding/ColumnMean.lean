import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.ColumnMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

namespace GeneralLinearForms.Proofs₂.ColumnMeanInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.UnfoldingColumnMean

theorem main : St_base → UnipotentCosetIntegralAveraging := by
  intro hb k _ _ _ n p F hp mF iQ iZ iF
  obtain ⟨cQ, sQ, hq, D, mD, eD, hD⟩ := hb.qm k n 0
  obtain ⟨ν, B, sν, hν, htr, hinv, hconj, -, mB, hB1, -, hB, hcol⟩ := hb.uni k n p
  have Mk := hb.mat k n
  have MA := hb.mat (Ad k) n
  have q0p : ∀ {R : Type} [CommRing R] (γ : GL (Fin n) R), IsUnipotentFromRow 0 γ → IsUnipotentFromRow p γ :=
    fun γ h a b _ hba => h a b (Nat.zero_le _) hba
  have mapQ : ∀ γ : GL (Fin n) k, IsUnipotentFromRow 0 γ → IsUnipotentFromRow 0 (rat γ : G k n) := fun γ h =>
    (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 0 h)
  have mapZ : ∀ γ : GL (Fin n) k, IsUnipotentTrivialColumns₂ p γ → IsUnipotentTrivialColumns₂ p (rat γ : G k n) := fun γ h =>
    (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.2 p h)
  have hle : ColumnAuxiliarySubgroup Mk p ≤ ColumnParabolicSubgroup Mk 0 := fun γ h => ((Mk.z0 γ).1).1 h.1
  have : Countable (ColumnParabolicSubgroup Mk 0) := cQ
  have : Countable (ColumnAuxiliarySubgroup Mk p) := (Subgroup.inclusion_injective hle).countable
  have mcol : Measurable (col p : (Fin p → Ad k) → G k n) := cont_col.measurable
  have key : ∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow 0 f →
      ∫⁻ g, ∫⁻ y in B, f (y * g) ∂ν ∂qm k n 0 = ∫⁻ g, f g ∂qm k n 0 := by
    intro f mf hf
    rw [eD]
    refine core (rat : GL (Fin n) k →* G k n) (ColumnParabolicSubgroup Mk 0) (ColumnAuxiliarySubgroup Mk p) hle ?_ {y | IsUnipotentTrivialColumns₂ p y} (fun y hy => (MA.zs p).2.2 y hy) ?_ ν hν
      (fun δ hδ => (htr _ (mapZ δ hδ)).2) hinv (fun γ hγ => hconj γ (q0p γ hγ)) B D mB mD hB hD Measure.haar ?_ hB1 f mf
      (fun γ hγ g => hf γ g hγ)
    · intro γ hγ δ hδ
      have := (Mk.nor 0 p γ⁻¹ δ (Nat.zero_le p) ((Mk.qs 0).2.2 γ hγ) hδ).1
      rw [inv_inv] at this
      exact this
    · intro γ hγ y hy
      have := (MA.nor 0 p (rat γ)⁻¹ y (Nat.zero_le p) ((MA.qs 0).2.2 _ (mapQ γ hγ)) hy).1
      rw [inv_inv] at this
      exact this
    · intro f mf
      rw [← eD]
      exact hq f mf
  have e1 : ∀ g, avg (fun x : Fin p → Ad k => F (col p x * g)) = ∫ y in B, F (y * g) ∂ν := by
    intro g
    refine (map_eq_and_integral_eq_of_lintegral_indicator _ _ _ _ (mF.comp (mcol.mul_const g)) (mF.comp (measurable_mul_const g)) fun s hs => ?_).2
    exact (hcol hp (fun y => s.indicator 1 (F (y * g))) ((measurable_one.indicator hs).comp (mF.comp (measurable_mul_const g)))
      (fun z y hz => by simp only [mul_assoc, iZ z (y * g) hz])).symm
  simp_rw [e1]
  refine (cplx (qm k n 0) (ν.restrict B) F (fun g y => F (y * g)) mF ?_ (fun s hs => ?_) iF).symm
  · exact mF.comp (measurable_snd.mul measurable_fst)
  · exact key (fun g => s.indicator 1 (F g)) ((measurable_one.indicator hs).comp mF) (fun γ g hγ => by simp only [iQ γ g hγ])

end GeneralLinearForms.Proofs₂.ColumnMeanInvariance
