import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation

open Complex RamanujanSelberg Matrix MeasureTheory Filter
open scoped Classical

namespace GeneralLinearForms.Proofs₂.FunctionalEquationKernelsMain
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem gs : IsEntireGaussianDecay fun s : ℂ => exp (s ^ 2) := by
  refine ⟨by fun_prop, fun a b => ⟨Real.exp (max (a ^ 2) (b ^ 2)), fun s h1 h2 => ?_⟩⟩
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h3 : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have h4 : s.re ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    rcases le_total 0 s.re with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  rw [h3]; nlinarith [sq_nonneg s.im]

theorem main : DeepCharacterPlaceSetExists → GeneralLinearForms.ArchimedeanParameters.St_cs → ExistsRadialKernelOfMellin → SchurLemmaAtInfinitePlace → LocalEquationFromGlobalKernels → FunctionalEquationAdelicTranslates → KernelOperatorStatement → KernelAnnihilationTransfer → FunctionalEquationKernelsExist := by
  intro exT cs kin sch pr1 feT fk trf k _ _ _ _ 𝕜 _ _ _ μ ι _ A f hμ i
  by_cases hc : ∃ v, InCuspidalClass f v
  · obtain ⟨v₁, h₁, hs, _⟩ := hc
    have hfin : {u | ¬ ∃ a, Sat u f.φ a}.Finite := by
      refine Set.Finite.subset (Filter.eventually_cofinite.1 hs) fun u hu => ?_
      intro ⟨a, ha, _⟩; exact hu ⟨a, ha⟩
    have hpar : Par f hfin.toFinset (fun u => if h : ∃ a, Sat u f.φ a then h.choose else 0) := by
      intro u hu
      have : ∃ a, Sat u f.φ a := by
        by_contra h; exact hu (hfin.mem_toFinset.2 h)
      simp only [this, dif_pos]; exact this.choose_spec
    obtain ⟨M₀, T, hEx, hST⟩ := exT k hfin.toFinset
    have hparT : Par f T (fun u => if h : ∃ a, Sat u f.φ a then h.choose else 0) := fun u hu => hpar u fun h => hu (hST h)
    obtain ⟨M, 𝒰, hMd, hU, hne, hSat⟩ := cs k f _ _ hparT
    obtain ⟨φ, hφ, hφ0, _, ϰ, hϰ⟩ := sch k 𝕜 μ ι A f M 𝒰 hμ.1 hU hne i
    obtain ⟨kL, kR, hL, hR, nL, nR, hFE⟩ := pr1 k 𝕜 μ ι A f M 𝒰 i φ ϰ M₀ T _ hμ hEx hparT hMd hSat hU hφ hφ0 hϰ
    refine ⟨kL, kR, hL, hR, nL, nR, fun v hv => ?_⟩
    obtain ⟨hKM, hiff⟩ := fk k 𝕜 μ ι A f.n i kL kR hμ hL hR
    have hcl : InCuspidalClass f φ := ((hU.2 φ hφ).1).resolve_left hφ0
    obtain ⟨hcv, _⟩ := hv
    refine (hiff v hcv.cont hcv.bdd).2 fun a Ψ g => ?_
    refine trf k 𝕜 μ ι A f hμ.1 i _ φ (hKM a Ψ) hcl (fun g' g => ?_) v ⟨hcv, ‹_›⟩ g
    have h2 := feT k 𝕜 μ ι A f.n i kL kR φ hμ hFE g'
    exact (hiff (fun y => φ (y * g')) (φ.continuous.comp (continuous_mul_const g')) ⟨‖φ‖, fun y => φ.norm_coe_le_norm _⟩).1 h2 a Ψ g
  · obtain ⟨κ, hκ, _, hm⟩ := kin 𝕜 μ _ hμ.1 gs
    exact ⟨κ, κ, hκ, hκ, ⟨0, by rw [hm]; exact exp_ne_zero _⟩, ⟨0, by rw [hm]; exact exp_ne_zero _⟩, fun v hv => absurd ⟨v, hv⟩ hc⟩

end GeneralLinearForms.Proofs₂.FunctionalEquationKernelsMain
