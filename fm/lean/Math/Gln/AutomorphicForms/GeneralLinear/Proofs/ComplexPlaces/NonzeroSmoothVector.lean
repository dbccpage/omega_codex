import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InfinitesimalCharacter.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.ZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.NonzeroSmoothVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ComplexPlaces GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂ GeneralLinearForms.Proofs₂.InfinitesimalCharacterUniqueness

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)

theorem cJ_conj_conj (F : GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (g : G k n) :
    cJ μ A i (fun x => conj (F x)) (fun y => conj (v y)) g = conj (cJ μ A i F v g) := by
  simp only [cJ]
  rw [← groupIntegral_conj]
  congr 1; funext x; simp
end

theorem vec (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : ArchimedeanParameters.St_cs) (hnz : ArchimedeanParameters.WhittakerAtOneNonvanishing) (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (f : Form k) (hμ : IsSelfDualMeasure μ) (hE : Eigen f) :
    ∃ (v : AdelicBoundedContinuous k f.n) (g₀ : G k f.n), InCuspidalClass f v ∧ IsSmoothAtInfinity₄ A v ∧ v g₀ ≠ 0 := by
  obtain ⟨S, a, hp⟩ := eig_par hE
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S a hp
  obtain ⟨L₁, _, κ₀, ⟨y₀, hy₀, hκ₀⟩, hm⟩ := hmod k 𝕜 μ _ A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : 𝕜)) ≠ 0 := by simp
  choose Ff hF hF1 using fun j => hnz 𝕜 μ hμ f.n (((1 : ℤ) : 𝕜)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm Ff hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : RankinSelbergDefinitions.co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold RankinSelbergDefinitions.co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ₀ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, v g₀ ≠ 0 := by
    by_contra hc; push Not at hc
    exact hv0 (BoundedContinuousFunction.ext hc)
  exact ⟨v, g₀, (hCS.2 v hv𝒰).1.resolve_left hv0, hSmA, hg₀⟩

theorem main : ArchimedeanParameters.St_lvl → ArchimedeanModels.KernelAnnihilationTransfer → ArchimedeanModels.CapelliOperatorTranspose → ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.St_cs → ArchimedeanParameters.WhittakerAtOneNonvanishing → EigenformInfinitesimalCharsOfLists := by
  intro hlvl htrf hW hK hmod hcs hnz k _ _ _ _ 𝕜 _ _ _ ι _ A μ f L i l hμ hE hL
  have hh : μ.IsAddHaarMeasure := hμ.1
  obtain ⟨v, g₀, hCl, hSmA, hg₀⟩ := vec hmod hcs hnz k 𝕜 ι A μ f hμ hE
  obtain ⟨hIv, hIb⟩ := (hL.2 v hCl i).2 hSmA
  obtain ⟨v₀, hv₀, hlv⟩ := hlvl k 𝕜 μ _ A f hh hE
  refine ⟨fun hI => ?_, fun hI => ?_⟩
  · obtain ⟨κ, hκ, hκd, hne0⟩ := bump_ne μ (fun x => v (g₀ * jA A i x)) (continuous_of_smoothGL (sm_of_smoothAt_jA A i hIv.2.1 g₀)) (by simpa using hg₀)
    refine prod_inj _ _ fun u => ?_
    obtain ⟨κ', hκ', _, t⟩ := hW 𝕜 μ f.n κ u hh hκ hκd
    have K0 := kill' μ A i hK u hI.2.1 _ (hI.2.2 u) hκ hκ' t
    have K1 := hlv i _ (admissibleKernel_of_compactSupport_matrix μ (cpt_lin hκ hκ' _)) K0
    have K2 := htrf k 𝕜 μ _ A f hh i _ v₀ (admissibleKernel_of_compactSupport_matrix μ (cpt_lin hκ hκ' _)) hv₀ K1 v hCl g₀
    rw [convolution_sub_eq_eigenvalue_sub_mul μ A i u hIv.2.1 _ (hIv.2.2 u) hκ hκ' t] at K2
    exact (sub_eq_zero.1 ((mul_eq_zero.1 K2).resolve_right hne0)).symm
  · obtain ⟨κ, hκ, hκd, hne0⟩ := bump_ne μ (fun x => conj (v (g₀ * jA A i x))) (continuous_of_smoothGL (sm_of_smoothAt_jA A i hIb.2.1 g₀)) (by simpa using hg₀)
    refine Multiset.map_injective (starRingEnd ℂ).injective (prod_inj _ _ fun u => ?_)
    obtain ⟨κ', hκ', _, t⟩ := hW 𝕜 μ f.n κ u hh hκ hκd
    set q := ((l.map conj).map (u + ·)).prod with hq
    have hc : Cpt fun X => conj (κ' X - q * κ X) := CapelliZetaIntegral.cpt_conj (cpt_lin hκ hκ' q)
    have K0 := kill' μ A i hK u hI.2.1 _ (hI.2.2 u) hκ hκ' t
    have K0' : ∀ g' g, cJ μ A i (fun x => conj (κ' x.val - q * κ x.val)) (fun y => f.φ (y * g')) g = 0 := fun g' g => by
      have := cJ_conj_conj μ A i (fun x => κ' x.val - q * κ x.val) (fun y => conj (f.φ (y * g'))) g
      rw [K0 g' g] at this
      simpa using this
    have K1 := hlv i _ (admissibleKernel_of_compactSupport_matrix μ hc) K0'
    have K2 := htrf k 𝕜 μ _ A f hh i _ v₀ (admissibleKernel_of_compactSupport_matrix μ hc) hv₀ K1 v hCl g₀
    have K3 := cJ_conj_conj μ A i (fun x => conj (κ' x.val - q * κ x.val)) v g₀
    rw [K2] at K3
    simp only [conj_conj, map_zero] at K3
    rw [convolution_sub_eq_eigenvalue_sub_mul μ A i u hIb.2.1 _ (hIb.2.2 u) hκ hκ' t] at K3
    exact (sub_eq_zero.1 ((mul_eq_zero.1 K3).resolve_right hne0)).symm

end GeneralLinearForms.Proofs₂.NonzeroSmoothVector
