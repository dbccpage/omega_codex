import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.ModerateGrowth
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CommutingPlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.FormOperationsClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : ArchimedeanRankinSelberg.PrincipalSeriesWeakEquation₂ → ArchimedeanModels.AnnihilatorOfPrincipalSeriesKillsClass → ArchimedeanModels.KernelOperatorStatement → ArchimedeanModels.St_fkG → ArchimedeanWhittakerIntegrals.St_kl → BoundedContinuousModerateGrowth → St_cls := by
  intro hggI hadT hfk hfkG hkl hlgB k _ _ _ _ 𝕜 _ _ _ μ ι _ A c f M 𝒰 L hμ hc hCS hMdl hlen v hv i
  obtain ⟨hcu, _, _⟩ := id hv
  refine ⟨hlgB k 𝕜 ι A f.n i v hcu.cont hcu.bdd, fun i' k₀ hk₀ => ?_⟩
  obtain ⟨_, _, hk⟩ := hkl 𝕜 μ hμ.1
  obtain ⟨kdL, kdR, _⟩ := hk i' k₀ hk₀ (L i)
  obtain ⟨hKM, hiff⟩ := hfk k 𝕜 μ ι A f.n i _ _ hμ kdL kdR
  refine (hiff v hcu.cont hcu.bdd).2 fun a Ψ g => ?_
  refine hadT k 𝕜 μ ι A f M 𝒰 c L i _ hμ hc hCS hMdl hlen (hKM a Ψ) (fun φ hφ g' => ?_) v hv g
  obtain ⟨hLG, hFE⟩ := (hggI 𝕜 μ hμ f.n (L i) (hlen i) φ hφ).1
  exact (hfkG 𝕜 μ f.n _ (MonoidHom.id _) _ _ φ hμ kdL kdR hLG).1 (hFE i' k₀ hk₀) a Ψ g'

end GeneralLinearForms.Proofs₂.FormOperationsClass
