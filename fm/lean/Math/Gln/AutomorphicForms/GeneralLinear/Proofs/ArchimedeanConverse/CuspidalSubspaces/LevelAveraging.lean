import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.CongruenceCorrection
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.CompactOpen

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelAveraging
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.BandVolumeFinite → LocalZetaFunction.ClassClosedUnderSpan → FiniteMeanBandIntegralNonzero := by
  intro hB _ hcl k _ _ _ m h0 D X χ M₀ φ hφ a b hC hD hQ hLI hE hP hbd
  have Bs := hB.bas k
  have C := hB.cmp k m
  have hO := hB.om k m
  obtain ⟨M, hMd, hLev⟩ := hP.2.1
  have hLev' : Lev Set.univ M φ := hLev
  obtain ⟨K, S, hKX, hrel, hK, hS⟩ := lvl Bs C (fun v => GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods.isCompact_maximalCompact₉ hB v) X hC.fin M M₀
  obtain ⟨ι, _, hne, ρ, hρ, htw⟩ := tw X K hrel χ hC.mul hKX (fun y hy => (hC.lev y (hK y hy).2).2)
    (fun x hx h => by have := hC.abs x hx; rw [h, norm_zero] at this; exact zero_ne_one this) φ
    (fun y hy g => hLev' y g (hK y hy).1)
  have hEt : Ety X (fun x => (χ x)⁻¹) (fun g => ∑ i, χ (ρ i) * φ (g * ρ i)) := fun x hx g => htw x hx g
  have hl : ∀ i, lnd (ρ i) = 0 := fun i =>
    GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.logNormDet_eq_zero_of_integral Bs (hB.ln k) (ρ i) (hC.fin _ (hρ i)).1 (hC.fin _ (hρ i)).2
  have hb : bd (fun h => D h * ∑ i, χ (ρ i) * φ (h * ρ i)) a b = (Fintype.card ι : ℂ) * bd (fun h => D h * φ h) a b := by
    unfold bd
    have e : ∀ h, D h * ∑ i, χ (ρ i) * φ (h * ρ i) = ∑ i, χ (ρ i) * (D h * φ (h * ρ i)) := fun h => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => (GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.itg _ D φ (hLI a b) hφ (ρ i)).const_mul (χ (ρ i))]
    have e2 : ∀ i, ∫ h in {h | lnd h ∈ Set.Icc a b}, χ (ρ i) * (D h * φ (h * ρ i)) ∂qm k m m
        = ∫ h in {h | lnd h ∈ Set.Icc a b}, D h * φ h ∂qm k m m := fun i => by
      rw [integral_const_mul]
      exact GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.one hB.right hB.trans hO a b D φ hD hQ hφ (ρ i) (hl i) (χ (ρ i)) (hE (ρ i) (hρ i))
    simp only [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hb0 : bd (fun h => D h * ∑ i, χ (ρ i) * φ (h * ρ i)) a b ≠ 0 := by
    rw [hb]; exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hbd
  refine ⟨fun g => ∑ i, χ (ρ i) * φ (g * ρ i), ?_, fun y g hy => ?_, hEt, hb0⟩
  · refine hcl k ⟨m, h0, φ, hφ⟩ φ _ S ⟨hφ, hP.1.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, M, hMd, hLev⟩ ?_ ?_
    · have e : (fun g => ∑ i, χ (ρ i) * φ (g * ρ i)) = ∑ i, χ (ρ i) • (fun g => φ (g * ρ i)) := by
        funext g; simp [Finset.sum_apply]
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      obtain ⟨z, z1, _, z3⟩ := cut Bs C S M M₀ hS (ρ i) (hC.fin _ (hρ i)).1 (hC.fin _ (hρ i)).2
      exact ⟨ρ i * z, z3, funext fun g => by rw [← mul_assoc, hLev' z _ z1]⟩
    · intro h
      apply hb0
      have : ∀ g, ∑ i, χ (ρ i) * φ (g * ρ i) = 0 := fun g => congrFun h g
      simp [bd, this]
  · have h1 := hC.lev y hy
    have := hEt y h1.1 g
    simpa [h1.2] using this

end GeneralLinearForms.Proofs₂.LevelAveraging
