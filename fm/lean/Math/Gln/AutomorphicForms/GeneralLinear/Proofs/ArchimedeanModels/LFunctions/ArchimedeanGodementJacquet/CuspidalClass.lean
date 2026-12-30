import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.AnnihilatingKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerModel.InducedModel
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ZetaDerivatives

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCuspidalClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays
open Polynomial

theorem root_bd (q : ℂ[X]) (hq : q ≠ 0) : ∃ R : ℝ, ∀ s : ℂ, R < s.re → q.eval s ≠ 0 := by
  obtain ⟨R, hR⟩ := (q.roots.toFinset.image Complex.re).exists_le
  refine ⟨R, fun s hs h0 => ?_⟩
  have : s.re ≤ R := hR _ (Finset.mem_image.2 ⟨s, Multiset.mem_toFinset.2 ((mem_roots hq).2 h0), rfl⟩)
  linarith

theorem main : ArchimedeanParameters.St_nz → KernelOperatorPreservesInvariantSpace → KernelAnnihilationTransfer → WhittakerCoefficientCommutesWithKernel → ClassWhittakerCoefficientNonzero → ArchimedeanWhittaker.St_wf → ArchimedeanParameters.ModelWhittakerSquareIntegrability → ArchimedeanParameters.St_cs → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → PrincipalSeriesModelExists → ArchimedeanModels.St_van → St_quo → WhittakerZetaEntireContinuation → ReducedZetaEntirePrincipalSeries → ZetaDerivativeAsKernelOperator → ModelWhittakerGodementJacquet → ReducedZetaEntireCuspForms := by
  intro hnz hcj htr hU hV hwf hun hcs hnuk hmod hvanS hquo hgjW hgjM hgjK hgjC k _ _ _ _ 𝕜 _ _ _ μ ι _ A f L i q l l' hSD hIsL hq hl hl' hfac _ v hv
  obtain ⟨ν, hν⟩ := hnuk 𝕜 f.n
  have hsame := hv.choose_spec.1
  have hfin : {u | ¬ ∃ a, Sat u f.φ a ∧ Sat u v a}.Finite := hsame
  have hpar : Par f hfin.toFinset (fun u => if h : ∃ a, Sat u f.φ a ∧ Sat u v a then h.choose else 0) := by
    intro u hu
    have h : ∃ a, Sat u f.φ a ∧ Sat u v a := by
      by_contra h; exact hu (hfin.mem_toFinset.2 h)
    simp only [dif_pos h]
    exact h.choose_spec.1
  obtain ⟨M', 𝒰, -, hCS, hU0, -⟩ := hcs k f _ _ hpar
  obtain ⟨L', hIsL', hMdl⟩ := hmod k 𝕜 μ ι A 1 f M' 𝒰 hSD (Or.inl rfl) hCS hU0
  have hGGv : GG μ (jA A i) (L i) v := (hIsL.2 v hv i).1
  obtain ⟨σ, hσ⟩ := hgjW 𝕜 μ f.n (G k f.n) (jA A i) (L i) v hSD hGGv
  obtain ⟨R, hR⟩ := root_bd q hq
  have hqd : Differentiable ℂ fun s : ℂ => q.eval s := q.differentiable
  refine ⟨max σ R, fun Ψ g => ?_⟩
  obtain ⟨E, hE, hEr, -⟩ := hσ Ψ g
  have hvan : ∀ s₀ m, Van (fun s : ℂ => q.eval s) s₀ (m + 1) → iteratedDeriv m E s₀ = 0 := by
    intro s₀ m hVq
    obtain ⟨F, hF, hK⟩ := hgjK 𝕜 μ f.n (L i) Ψ s₀ m hSD
    rw [hK _ (jA A i) v hGGv g E σ hE hEr]
    refine adX hnz hcj htr hU hV k 𝕜 μ ι A f M' 𝒰 1 L' i F hSD (Or.inl rfl) hCS hMdl hIsL'.1 hF ?_ v hv g
    intro φ hφ a b
    have hφb : (fun y => φ (y * b)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L' i) := GeneralLinearForms.Proofs₂.ArchimedeanModelTransfer.iiT (L' i) φ hφ b
    set W := Wf μ ((1 : ℤ) : 𝕜) (L' i) (fun y => φ (y * b)) with hW
    have e : ∀ x, Wf μ ((1 : ℤ) : 𝕜) (L' i) φ (a * x * b) = W (a * x) := by
      intro x
      rw [hW]
      unfold Wf
      congr 1
      funext y
      show φ (y * (a * x * b)) = φ (y * (a * x) * b)
      rw [mul_assoc y (a * x) b]
    have hc1 : ((1 : ℤ) : 𝕜) = 1 := Int.cast_one
    have hWT : IsWhittakerTypeWithGauges 1 W := by
      have this : IsWhittakerTypeWithGauges ((1 : ℤ) : 𝕜) W := (hwf 𝕜 μ f.n ((1 : ℤ) : 𝕜) hSD (by rw [hc1]; exact one_ne_zero) (L' i)).1 _ hφb
      rwa [hc1] at this
    have hGGW : GG μ (MonoidHom.id _) (L i) W := hgjC k 𝕜 μ ι A 1 f M' 𝒰 L L' hSD (Or.inl rfl) hCS hIsL hMdl hIsL'.1 i _ hφb
    have hUn := hun k 𝕜 ι A μ hSD f ν M' 𝒰 L' 1 hν hCS (Or.inl rfl) hMdl i _ hφb
    obtain ⟨σ₂, h2⟩ := hgjM 𝕜 μ f.n ν (L i) q l l' hSD hν (hIsL.1 i) hq hl hl' hfac W hWT hGGW hUn.1 hUn.2
    obtain ⟨E', hE', hE'r⟩ := h2 Ψ a
    have h3 := hK _ (MonoidHom.id _) W hGGW a (fun s => q.eval s * E' s) σ₂ (hqd.mul hE') (fun s hs => by
      rw [(hfac s).1, mul_assoc, hE'r s hs])
    have h4 : iteratedDeriv m (fun s => q.eval s * E' s) s₀ = 0 :=
      (hvanS (fun s : ℂ => q.eval s) E' s₀ (m + 1) 0 hqd hE' hVq (fun a ha => absurd ha (Nat.not_lt_zero a))).1 m (by omega)
    rw [h4] at h3
    simp only [e]
    exact h3.symm
  obtain ⟨E'', hE'', hEq⟩ := hquo E (fun s : ℂ => q.eval s) hE hqd ⟨((R + 1 : ℝ) : ℂ), hR _ (by simp)⟩ hvan
  refine ⟨E'', hE'', fun s hs => ?_⟩
  have h5 := hEr s (lt_of_le_of_lt (le_max_left _ _) hs)
  rw [(hfac s).1, hEq s, mul_assoc] at h5
  exact mul_left_cancel₀ (hR s (lt_of_le_of_lt (le_max_right _ _) hs)) h5

end GeneralLinearForms.Proofs₂.GodementJacquetCuspidalClass
