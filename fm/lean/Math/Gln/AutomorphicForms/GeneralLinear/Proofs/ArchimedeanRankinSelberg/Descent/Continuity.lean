import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.KernelBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentIntegrandBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (P)

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem side (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx l 𝕜, ℂ)) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k)
    (F : GL (Fin (1 + l)) 𝕜 → ℂ) (hFc : Continuous F) (B : ℝ) (r : ℕ)
    (hFb : ∀ x (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C x → ‖F x‖ ≤ B * C ^ r) (g : GL (Fin (1 + l)) 𝕜)
    (ι : GL (Fin l) 𝕜 → GL (Fin l) 𝕜) (hι : Continuous ι) (hιB : ∀ x C, HasEntriesBoundedBy C x → HasEntriesBoundedBy C (ι x)) (s σ ρ : ℝ)
    (hs : ∀ x, md (dt (ι x)).val = md (dt x).val ^ s) (hσ : s / 2 + s * σ + ρ = ((l + (l + 1) * r : ℕ) : ℝ)) :
    Continuous fun z : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ => GeneralLinearIntegral μ fun x => Ψ x.val * F (bl 1 (ι x) * lo z.1 * g) *
      (mp (dt (ι x)).val (1 / 2) * k (z.2 * dt (ι x)) * ((md (dt x).val ^ ρ : ℝ) : ℂ)) := by
  have h2 : FirstCountableTopology 𝕜ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  have h3 : FirstCountableTopology 𝕜ˣ := Units.isEmbedding_embedProduct.isInducing.firstCountableTopology
  have h4 : FirstCountableTopology ((Fin l → Fin 1 → 𝕜) × 𝕜ˣ) := inferInstance
  refine par (Z := (Fin l → Fin 1 → 𝕜) × 𝕜ˣ) μ Ψ (fun z x => F (bl 1 (ι x) * lo z.1 * g))
    (fun z x => mp (dt (ι x)).val (1 / 2) * k (z.2 * dt (ι x)) * ((md (dt x).val ^ ρ : ℝ) : ℂ)) (fun z => ?_) (fun z => ?_)
    (fun x => ?_) (fun x => ?_) 1 ((l + 1) * r) (fun z₀ => ?_)
  · exact hFc.comp (((continuous_blockDiag_one_left₂.comp hι).mul continuous_const).mul continuous_const)
  · refine (((mp_cont _).comp (continuous_detUnit.comp hι)).mul (hk.1.comp (continuous_const.mul (continuous_detUnit.comp hι)))).mul
      (Complex.continuous_ofReal.comp ?_)
    exact (continuous_modulus₅.comp (Units.continuous_val.comp continuous_detUnit)).rpow_const fun x => Or.inl (m_pos _).ne'
  · exact hFc.comp ((continuous_const.mul (lo_cont.comp continuous_fst)).mul continuous_const)
  · exact (continuous_const.mul (hk.1.comp (continuous_snd.mul continuous_const))).mul continuous_const
  · obtain ⟨B', hB'⟩ := wB F B r hFb g (2 + ‖z₀.1‖) (by linarith [norm_nonneg z₀.1])
    obtain ⟨Cs, hCs⟩ := hk.2 σ
    refine ⟨B', |Cs| * (md z₀.2.val ^ σ + 1), ?_⟩
    have c1 : Continuous fun z : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ => ‖z.1‖ := continuous_fst.norm
    have c2 : Continuous fun z : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ => md z.2.val ^ σ :=
      (continuous_modulus₅.comp (Units.continuous_val.comp continuous_snd)).rpow_const fun z => Or.inl (m_pos _).ne'
    have e1 : ∀ᶠ z in 𝓝 z₀, ‖z.1‖ ≤ ‖z₀.1‖ + 1 := (c1.tendsto z₀).eventually_le_const (by linarith)
    have e2 : ∀ᶠ z in 𝓝 z₀, md z.2.val ^ σ ≤ md z₀.2.val ^ σ + 1 := (c2.tendsto z₀).eventually_le_const (by linarith)
    filter_upwards [e1, e2] with z z1 z2
    exact ⟨fun x => hB' z.1 (by linarith) x (ι x) (hιB x),
      fun x => kB k Cs σ s ρ hCs _ hσ z.2 (dt x) (dt (ι x)) (hs x) _ z2⟩

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.ModerateGrowthTranslateBound → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → DescentSidesContinuous := by
  intro _ _ hfm 𝕜 _ _ _ μ hμ l k F g Θ hk hF
  have := hμ.1
  obtain ⟨r, hr⟩ := hF
  obtain ⟨hc, B, hB⟩ := hr 1
  simp only [one_mul, MonoidHom.id_apply] at hc hB
  obtain ⟨Θ', hΘ', -⟩ := hfm 𝕜 μ hμ l Θ
  constructor
  · have h := side μ Θ k hk F hc B r hB g (fun x => x) continuous_id (fun x C h => h) 1
      ((l : ℝ) / 2 + ((l + 1) * r : ℕ)) (((l : ℝ) - 1) / 2) (fun x => (Real.rpow_one _).symm) (by push_cast; ring)
    refine h.congr fun z => ?_
    unfold sL dF
    congr 1
    funext x
    show _ = Θ x.val * (F (bl 1 x * lo z.1 * g) * mp (dt x).val (1 / 2)) * k (z.2 * dt x) * _
    ring
  · have h := side μ Θ' k hk F hc B r hB g (fun x => x⁻¹) continuous_inv
      (fun x C h a b => ⟨(h a b).2, (h a b).1⟩) (-1)
      (-((l : ℝ) / 2) - ((l + 1) * r : ℕ)) (((l : ℝ) + 1) / 2) (fun x => by
        have : dt x⁻¹ = (dt x)⁻¹ := by unfold dt; exact map_inv _ _
        rw [this, Units.val_inv_eq_inv_val, Real.rpow_neg_one]; unfold md; rw [norm_inv, inv_pow]) (by push_cast; ring)
    refine h.congr fun z => ?_
    unfold sR dF
    congr 1
    funext x
    have e : dt x⁻¹ = (dt x)⁻¹ := by unfold dt; exact map_inv _ _
    show _ = MatrixFourierTransform₂ μ Θ x.val * (F (bl 1 x⁻¹ * lo z.1 * g) * mp (dt x⁻¹).val (1 / 2)) * k (z.2 / dt x) * _
    have e' : Θ' x.val = MatrixFourierTransform₂ μ Θ x.val := hΘ' _
    rw [e', div_eq_mul_inv z.2, e]
    ring

end GeneralLinearForms.Proofs₂.DescentIntegrandBounds
