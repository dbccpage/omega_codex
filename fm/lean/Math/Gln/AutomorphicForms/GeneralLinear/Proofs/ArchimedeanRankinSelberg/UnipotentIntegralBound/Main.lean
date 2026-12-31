import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralEstimate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem base {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] (L : List CharacterEntry) : UnipotentIntegralBound μ 0 L := by
  refine ⟨1, fun f _ B hB => ?_⟩
  have hd : (Measure.pi fun _ : {p : Fin 0 × Fin 0 // p.1 < p.2} => μ) = Measure.dirac default := by
    haveI : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p => p.1.1.elim0⟩
    exact Measure.pi_of_empty _ _
  rw [hd]
  haveI : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p => p.1.1.elim0⟩
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_dirac, one_mul]
  apply hB
  unfold IsUnitaryGL
  exact Subsingleton.elim _ _

theorem main : JacquetFunctionals.ExponentListShiftRules → UnipotentConvergenceRankStep → JacquetIntegralConvergenceBound := by
  intro hlst hgks 𝕜 _ _ _ μ hμ n
  haveI := hμ
  suffices H : ∀ L : List CharacterEntry, L.length = n → L.Pairwise (fun x y => y.2.re < x.2.re) → UnipotentIntegralBound μ n L from H
  induction n with
  | zero => intro L _ _; exact base μ L
  | succ n ih =>
    intro L hL hP
    refine hgks 𝕜 μ hμ n L hL hP ?_
    have h1 := ih (L.take n) (by simp [hL]) (hP.sublist (List.take_sublist n L))
    have h2 : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L.take n) = NormalisedPrincipalSeries L := by
      refine (hlst n L 0 0 0 0).2.2.2.2.2.2 𝕜 (L.take n) fun i hi => ?_
      simp [List.getD, List.getElem?_take, hi]
    unfold UnipotentIntegralBound at h1 ⊢
    rwa [h2] at h1

end GeneralLinearForms.Proofs₂.UnipotentIntegralEstimate
