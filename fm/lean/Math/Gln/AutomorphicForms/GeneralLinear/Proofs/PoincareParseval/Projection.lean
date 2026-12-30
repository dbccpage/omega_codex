import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.DiagonalCharacterKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_prj
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey (chi chi_norm)

theorem main : AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → IwahoriForms.ExistsCharacterAveragingFamily → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.LevelIffLocalLevel → PoincareParseval.St_prj := by
  intro hcmp slz sa2 hrep hsp hlj k _ _ _ m h u t ξ φ hCh hG
  obtain ⟨hφ, hcl, hz⟩ := hG
  have fin : IsFiniteMeasure (mu0 k m) := (slz k m h).1
  obtain ⟨-, -, M, hM, hL⟩ := id hcl
  have hL' : Lev {u} M φ := fun y g hy => hL y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩
  have hM0 : pv u M.val ≠ 0 := (M.isUnit.map (pv u)).ne_zero
  obtain ⟨ι, _, hne, τ, d, hτ, hI⟩ := hrep k u m t ξ φ _ hCh hM0 ((hlj k u m M φ).1 hL')
  have hN : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set φ' : G k m → ℂ := fun g => (Fintype.card ι : ℂ)⁻¹ * ∑ c, conj (chi ξ (d c)) * φ (g * finitePlaceEmbedding u (τ c)) with hφ'
  have hs : φ' ∈ spn {u} φ := by
    have e : φ' = (Fintype.card ι : ℂ)⁻¹ • ∑ c, conj (chi ξ (d c)) • fun g => φ (g * finitePlaceEmbedding u (τ c)) := by
      funext g; simp [hφ', Finset.sum_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton hcmp u _, rfl⟩))
  refine ⟨φ', ?_, fun x hx e he hl y => ?_, fun F hF hFI => ?_⟩
  · by_cases h0 : φ' = 0
    · exact Or.inl h0
    · obtain ⟨h', hS, hM'⟩ := hsp k ⟨m, h, φ, hφ⟩ φ φ' {u} hcl hs h0
      refine Or.inr ⟨h', ⟨h', hS.mono fun v hv => hv.imp fun _ ha => ⟨ha.2, ha.2⟩, hM'⟩, fun x g => ?_⟩
      simp only [hφ', mul_assoc, hz x]
  · have := hI x hx e he hl y
    simp only [hφ', IwahoriRamifiedHeckeIdentityKey.chi]
    beta_reduce at this
    rw [this]; ring
  · obtain ⟨cF, ⟨B, hB⟩, iF, zF⟩ := hF
    obtain ⟨C, hC⟩ := hφ.bdd
    have intF : Integrable F (mu0 k m) := (BoundedContinuousFunction.ofNormedAddCommGroup F cF B hB).integrable _
    have h1 := (sa2 k m F (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.cont C hC) h cF iF zF intF (fun γ g _ => hφ.inv γ g) hz).1
    have h2 : ∀ c, ∫ g, F g * (conj (chi ξ (d c)) * φ (g * finitePlaceEmbedding u (τ c))) ∂mu0 k m = ∫ g, F g * φ g ∂mu0 k m := fun c => by
      refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) (h1 (finitePlaceEmbedding u (τ c)))
      have e1 := hFI (τ c) (hτ c).1 (d c) (fun a => ((hτ c).2.1 a).1) (hτ c).2.2 g
      have e2 := chi_norm hCh (d c) fun a => ((hτ c).2.1 a).2
      have e3 : ((∏ a : Fin m, ξ⁻¹ a (d c a) : ℂˣ) : ℂ) * chi ξ (d c) = 1 := by
        rw [IwahoriRamifiedHeckeIdentityKey.chi, ← Units.val_mul, ← Finset.prod_mul_distrib]; simp
      have e4 : ((∏ a : Fin m, ξ⁻¹ a (d c a) : ℂˣ) : ℂ) = conj (chi ξ (d c)) := by
        linear_combination (conj (chi ξ (d c))) * e3 - ((∏ a : Fin m, ξ⁻¹ a (d c a) : ℂˣ) : ℂ) * e2
      show F g * (_ * _) = F (g * _) * φ (g * _)
      rw [e1, e4]; ring
    have h3 : ∀ c, Integrable (fun g => F g * (conj (chi ξ (d c)) * φ (g * finitePlaceEmbedding u (τ c)))) (mu0 k m) := fun c =>
      intF.mul_bdd (c := ‖conj (chi ξ (d c))‖ * C) (continuous_const.mul (hφ.cont.comp (continuous_mul_const _))).aestronglyMeasurable
        (.of_forall fun g => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    have e : ∀ g, F g * φ' g = (Fintype.card ι : ℂ)⁻¹ * ∑ c, F g * (conj (chi ξ (d c)) * φ (g * finitePlaceEmbedding u (τ c))) := fun g => by
      rw [← Finset.mul_sum, hφ']; ring
    simp only [e]
    rw [integral_const_mul, integral_finset_sum _ fun c _ => h3 c]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hN]

end GeneralLinearForms.Proofs₂.PoincareParseval_prj
