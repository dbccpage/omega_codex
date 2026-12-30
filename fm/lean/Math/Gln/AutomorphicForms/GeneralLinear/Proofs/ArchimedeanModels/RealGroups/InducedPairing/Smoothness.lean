import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.EquivariantMultilinearMaps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : JacquetFunctionals.FirstOrderTaylorSmoothNorm → SmoothOfFirstOrderTaylorExpansion → PrincipalSeriesMapSmoothValues := by
  intro hk6 hsm k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν _ _ _ _ _ P hBd hP φ hφ
  have hEq := fun φ h => (hP φ h).1
  have hLin := fun φ h => (hP φ h).2
  have hfl : ∀ (j : {φ : ι → Fn 𝕜 f.n // ∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))}) (i : ι) (p : Fin f.n × Fin f.n × Bool),
      ∀ i', Function.update j.1 i (fld p (j.1 i)) i' ∈ NormalisedPrincipalSeries (mir (x i')) :=
    fun j i p => update_mem_induced j.2 i ((k1d 𝕜 f.n (mir (x i)) _ _ (j.2 i) (j.2 i)).2.1 _)
  refine hsm k 𝕜 ι A f.n {φ : ι → Fn 𝕜 f.n // ∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))} (fun j => P j.1) (fun j i p => ⟨_, hfl j i p⟩) ?_ ?_ ⟨φ, hφ⟩
  · intro hI j i a b
    show P (Function.update j.1 i (fld (a, b, true) (j.1 i))) = 0
    have h0 : fld (a, b, true) (j.1 i) = 0 := by
      unfold fld
      simp only [if_true, hI, Matrix.single_zero]
      exact GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference.lie_zero' _
    rw [h0]
    exact T_zero (fun i => mir (x i)) P hLin j.2 i
  · intro j i
    exact core hk6 (fun i => mir (x i)) P (fun i g v => RepresentationAtInfinitePlace A i g v) hBd hEq hLin j.2 i

end GeneralLinearForms.Proofs₂.InducedPairingSmoothness
