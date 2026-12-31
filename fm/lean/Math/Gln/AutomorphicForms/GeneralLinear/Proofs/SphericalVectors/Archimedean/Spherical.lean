import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Archimedean.WhittakerTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors

theorem main : ArchimedeanParameters.WhittakerAtOneNonvanishing → ClassAdmissibility.St_no → AdelicAnalysis.St_cusp → MirabolicExpansion.CoefficientFourierRelation → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → JacquetFunctionals.InducedSpaceStability → CompactWeightProperties → WeightedMeanInInducedSpace → ArchimedeanWeightedMeanProperties → WeightedMeanScalarProduct → PureTensorWhittakerAtPlace → St_spA := by
  intro hnz hno hcusp hco4 hnuk hk1d hbK havI hmnA hspI hfcO
  intro k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 L i φ hSD hCS hM hφ hfx
  have e1 : ((1 : ℤ) : 𝕜) = 1 := Int.cast_one
  have c1 : ((1 : ℤ) : 𝕜) ≠ 0 := by simp
  have c1k : ((1 : ℤ) : k) ≠ 0 := by simp
  choose F hF hFn using fun j => hnz 𝕜 μ hSD f.n ((1 : ℤ) : 𝕜) (L j) c1
  obtain ⟨κ, ⟨y0, hy0, hκ⟩, hm⟩ := hM
  obtain ⟨v, hv𝒰, -, -, hv⟩ := hm F hF
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h := hv y0 1 hy0
    rw [BoundedContinuousFunction.coe_zero, co_zero] at h
    simp only [map_one, Pi.zero_apply] at h
    exact mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun j _ => hFn j) h.symm
  have hCl : InCuspidalClass f v := ((hCS.2 v hv𝒰).1).resolve_left hv0
  obtain ⟨x, hx⟩ := hno k f v φ hCl hφ
  obtain ⟨ν, hν⟩ := hnuk 𝕜 f.n
  obtain ⟨-, -, -, hb⟩ := hbK 𝕜 f.n ν hν
  have hip := hspI k 𝕜 ι A f ν i v φ x hν hCl hφ hfx
  obtain ⟨mc, mb, -, mcu, mco⟩ := hmnA k 𝕜 ι A f.n ν i f.pos hν (fun g => v (g * x)) ‖v‖
    (v.continuous.comp (continuous_mul_const x)) (fun g => v.norm_coe_le_norm _)
  have cuv : IsCuspidalFunction₂ v := (hcusp k f.n v).1 hCl.choose
  let v' : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup _ mc _ mb
  have v'0 : v' ≠ 0 := by
    intro h
    have h2 : mK ν (jA A i) (fun g => v (g * x)) = 0 := by
      funext g; exact DFunLike.congr_fun h g
    rw [h2] at hip
    simp only [ip, Pi.zero_apply, zero_mul, integral_zero] at hip
    exact mul_ne_zero hb hx hip.symm
  have hne := (hco4 k f.n _ v' c1k (mcu (cu_rightTranslate cuv x))).2 v'0
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  obtain ⟨e, he⟩ := hfcO k 𝕜 ι A f.n 1 v κ (fun j => Wf μ ((1 : ℤ) : 𝕜) (L j) (F j)) i
    ⟨⟨y0, hy0, hκ⟩, hv⟩ x g
  have hII := (hk1d 𝕜 f.n (L i) (F i) (F i) (hF i) (hF i)).2.2.2.2 (gA A i x)
  obtain ⟨a1, a2, a3⟩ := havI 𝕜 μ f.n ((1 : ℤ) : 𝕜) (L i) ν hSD c1 hν _ hII
  refine ⟨_, a1, a2, ?_⟩
  intro h0
  apply hg
  change co _ 0 (mK ν (jA A i) (fun g => v (g * x))) g = 0
  rw [mco]
  have hh : ∀ o, bK o * co ((1 : ℤ) : k) 0 (fun g => v (g * x)) (g * jA A i o)
      = e * (bK o * Wf μ ((1 : ℤ) : 𝕜) (L i) (fun y => F i (y * gA A i x)) (gA A i g * o)) := fun o => by
    rw [co_tr, he, wf_tr]; ring
  simp_rw [hh]
  rw [integral_const_mul, ← a3, e1, h0]
  simp

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalVectors
