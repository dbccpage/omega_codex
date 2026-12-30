import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.Hilbert90
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.ComplexPlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

theorem fam_ne {k : Fld} [NumberField k] [IsCMField k] (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {Tw : Tower2 k}
    (i : ArtinGalois.PW.Fam Tw) : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := by
  obtain ⟨e, F, t, ht, rfl⟩ := i
  obtain ⟨f, hf⟩ := ht
  have hn : f.n = Tw.N := hf.1.1
  have hsph : ArtinGalois.Aut.Sph f.φ := hf.1.2.2.1
  refine ⟨t, ⟨⟨f, hf⟩, ?_⟩, f, hf⟩
  refine ⟨f, f, hn, hn, hf, hf, ⟨fun z => (f.cusp.cen z).choose, ?_, ?_⟩, fun w _ => ?_⟩
  · intro z g; exact (f.cusp.cen z).choose_spec g
  · intro z g; exact (f.cusp.cen z).choose_spec g
  · obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
    obtain ⟨σ, hσ, -⟩ := ((hT.compF a ε r hr k f hsph).1 w).1
    exact ⟨σ, σ, hσ, hσ, ⟨LinearEquiv.refl ℂ _, fun g a => by simp⟩⟩

theorem systemCentralCharacter_of_finite_of_archimedean : ArtinGalois.AutomorphicHeckeAnalysis.FinCen → ArtinGalois.AutomorphicHeckeAnalysis.ArchCen → ArtinGalois.BaseChangeLemmaOfInputs.KSysCen := by
  intro hF hA
  unfold ArtinGalois.BaseChangeLemmaOfInputs.KSysCen
  intro hT hN hM hSp
  have hF' := hF hT hN hM hSp
  have hA' := hA hT (ArtinGalois.BaseChangeLemmaOfInputs.nCenInf_holds hT.conductorInfCharCompat₂)
  unfold ForallGlobalChoices ForallTwistData at hF' hA'
  unfold SysCen ForallGlobalChoices ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hTw S i => ?_⟩
  have hFin := hF' k k' L K hS T gc hB g n O hn κ Tw hTw S i
  have hArc := hA' k k' L K hS T gc hB g n O hn κ Tw hTw S i
  obtain ⟨t₀, ht₀, f₀, hf₀⟩ := fam_ne hT i
  obtain ⟨s₀, hs₀, ha₀, hb₀⟩ := exists_ne S i
  let ω₀ : (RamanujanSelberg.Ad k)ˣ → ℂ := fun z => (f₀.cusp.cen z).choose
  have hω₀ : HasCentralCharacter₂ f₀ ω₀ := fun z g => (f₀.cusp.cen z).choose_spec g
  have hfin0 : ∀ z s, g.InAdelicSymmetricSpace s → S.Φf i 0 (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω₀ (zFin z) * S.Φf i 0 s :=
    fun z s hs => hFin t₀ ht₀ f₀ hf₀ ω₀ hω₀ z s hs
  have harc : ∀ z s, g.InAdelicSymmetricSpace s → S.Φa (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω₀ (zInf z) * S.Φa s :=
    fun z s hs => hArc t₀ ht₀ f₀ hf₀ ω₀ hω₀ z s hs
  have hfinμ : ∀ μ, IsSupportedOffS T Tw n gc μ → ∀ z s, g.InAdelicSymmetricSpace s →
      S.Φf i μ (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω₀ (zFin z) * S.Φf i μ s := by
    intro μ hμ z s hs
    obtain ⟨t, -, -, hki⟩ := S.hk
    obtain ⟨J, c, l, -, -, hrep⟩ := (hki i).2 μ hμ
    rw [hrep _ (mem_symmetricSpace_act₃ g hs _), hrep _ hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun : (fun x => S.Φf i 0 (g.act (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) (x * t⁻¹))) =
        fun x => ω₀ (zFin z) * S.Φf i 0 (g.act s (x * t⁻¹)) := by
      funext x
      rw [act_act, scalar_comm_generalLinear, ← act_act]
      exact hfin0 z _ (mem_symmetricSpace_act₃ g hs _)
    rw [hfun, foldr_hecke_mul (l j) (fun x => S.Φf i 0 (g.act s (x * t⁻¹))) (ω₀ (zFin z))]
    ring
  have descentField1 : ∀ μ s z, IsSupportedOffS T Tw n gc μ → g.InAdelicSymmetricSpace s →
      S.Φ i μ (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω₀ z * S.Φ i μ s := by
    intro μ s z hμ hs
    simp only [Sys.Φ, Pi.mul_apply]
    rw [harc z s hs, hfinμ μ hμ z s hs]
    have e := cc_mul hω₀ (zInf z) (zFin z)
    rw [zInf_mul_zFin] at e
    rw [e]
    ring
  refine ⟨⟨ω₀, fun t ht f hf => ?_, descentField1⟩, ?_⟩
  · let ωf : (RamanujanSelberg.Ad k)ˣ → ℂ := fun z => (f.cusp.cen z).choose
    have hωf : HasCentralCharacter₂ f ωf := fun z g => (f.cusp.cen z).choose_spec g
    have e1 : ∀ z, ωf (zInf z) = ω₀ (zInf z) := fun z => by
      have h1 := hArc t ht f hf ωf hωf z s₀ hs₀
      rw [harc z s₀ hs₀] at h1
      exact (mul_right_cancel₀ ha₀ h1).symm
    have e2 : ∀ z, ωf (zFin z) = ω₀ (zFin z) := fun z => by
      have h1 := hFin t ht f hf ωf hωf z s₀ hs₀
      rw [hfin0 z s₀ hs₀] at h1
      exact (mul_right_cancel₀ hb₀ h1).symm
    intro z x
    rw [hωf z x]
    congr 1
    rw [← zInf_mul_zFin z, cc_mul hωf, cc_mul hω₀, e1, e2]
  · intro μ s y hμ hs hy
    obtain ⟨a, ha⟩ := h90 g y hy
    rw [scalarGL_mul_eq_act_scalarGL g s a y ha, descentField1 μ s _ hμ hs, omega_k hω₀ a, one_mul]

end ArtinGaloisProofs.SystemCentralCharacter
