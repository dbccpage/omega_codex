import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.HeckeCharacterTwist
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerFamilies
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
open AutomorphicRepresentationsGL (Cusp RP CP)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open ArchimedeanIntegralMajorant
open DedekindConjecture (Pure)
theorem conv : ArchimedeanConvergence := by
  intro K _ _ n hn hK
  have : IsTotallyComplex K := hK
  refine ⟨fun w gw ε hε N => ?_, fun P => ⟨RankinSelbergTheory.D.FIs P, RankinSelbergTheory.D.coe_schwartzFourierTransform₂ P⟩, fun ν w w' P l hν cw cw' hN gw gw' =>
    ⟨fun t => hol hn hν cw cw' gw gw' P l t, fun s hs => cont_t hn hν cw cw' gw gw' P l hs⟩⟩
  obtain ⟨C, hC⟩ := gw ε hε N
  refine ⟨C, fun g => ?_⟩
  have e : ∀ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N ((ArchimedeanWhittakerTheory.ArchimedeanAntidiagonal K n * ArchimedeanWhittakerTheory.tI g).2 v) = ArchimedeanWhittakerTheory.GodementSections.gg ε N (g.2 v) := fun v => by
    rw [Prod.snd_mul, Pi.mul_apply, ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.JI_snd_eq_Jn_complex, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.archimedeanInvTranspose_snd, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gg_Jn_mul_tr]
  have := hC (ArchimedeanWhittakerTheory.ArchimedeanAntidiagonal K n * ArchimedeanWhittakerTheory.tI g)
  simp only [e] at this
  exact this
theorem arch (hc : ArchimedeanConvergence) (ha : SelfDualEulerProduct) (hf : FinitePlacesStatement) : ArchFunctionalEquation := by
  intro k _ _ n ν σ τ φ φ' w w' W W' P Pd e u l z e' u' l' z' l₀ t hn hν uσ uτ p p' h0 h0' gw gw' hPd Iσ Iτ hz s s0 s1
  have hx : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).mb
  have wc := p.2.2.2.2.1
  have wc' := p'.2.2.2.2.1
  obtain ⟨cg, -, -⟩ := hc k n hn inferInstance
  have tc : ∀ {f : ArchimedeanGL₃ k n → ℂ}, Continuous f → Continuous (archimedeanDualFunction f) := fun c => c.comp (continuous_const.mul ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.continuous_archimedeanInvTranspose)
  let F₁ : (CP k → ℝ) → ℂ := fun t => sg τ * sJ n l₀ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t) (1 - s)
  let F₂ : (CP k → ℝ) → ℂ := fun t => gI l l' z z' l₀ t s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t s
  have c1 : Continuous F₁ := continuous_const.mul ((cont_t hn hν (tc wc) (tc wc') (cg w gw) (cg w' gw') Pd (-l₀)
    (show 0 < (1 - s).re by simp; linarith)).comp continuous_neg)
  have c2 : Continuous F₂ := (continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t : CP k → ℝ => (t, s)) (continuousAt_archimedeanGammaFactor l₀ t hz s0 s1) (by fun_prop)).mul (cont_t hn hν wc wc' gw gw' P l₀ s0)
  have cl : IsClosed {t | F₁ t = F₂ t} := isClosed_eq c1 c2
  have hk : ∀ (t' : CP k → ℝ) (ξ : AutomorphicRepresentationsGL.Hecke k) (e₀ : RP k → ℕ) (u₀ : RP k → ℂ), ArchimedeanWhittakerTheory.UHe ξ → ArchimedeanWhittakerTheory.HasHeckeInfinityType ξ e₀ u₀ l₀ (fun w => t' w * Complex.I) → F₁ t' = F₂ t' := by
    intro t' ξ e₀ u₀ uξ hξ
    have p₁ := pure_tw hξ uξ p'
    have uτ₁ : (τ.tw ξ).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary τ ξ uξ uτ
    have h₀₁ : (fun g => φ' g * cX ξ g) ≠ 0 := fun zz => h0' (funext fun g => by
      have h := congrFun zz g
      have c0 : cX ξ g ≠ 0 := fun c => by
        have := norm_cX_eq_one uξ g
        simp [c] at this
      simpa [c0] using h)
    have gw₁ : Gd fun x => w' x * ArchimedeanDetTwist l₀ t' x := fun ε hε N => (gw' ε hε N).imp fun C h g => by
      rw [norm_mul, norm_Xt_eq_one, mul_one]; exact h g
    have I₁ := RankinSelbergTheory.CuspFormTwists.ind_tw Iτ (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k ξ _ _ _ _ uξ hξ).2
    have key := twistedArchimedeanZetaIntegral_functional_equation hc ha hf hx hn hν uσ uτ₁ p p₁ h0 h₀₁ gw gw₁ hPd Iσ I₁
      (fun v a => ⟨(hz v a).1, by simp [(hz v a).2]⟩) s0 s1
    rw [sg_hecke_twist_eq hn, ZI_tilI_mul_Xt, twistedArchimedeanZetaIntegral_mul_detTwist] at key
    have eg : gI l (fun w i => l' w i + l₀ w) z (fun w i => z' w i + t' w * Complex.I) 0 0 s = gI l l' z z' l₀ t' s := by
      simp [gI, add_assoc]
    rw [eg] at key
    show sg τ * sJ n l₀ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t') (1 - s) = gI l l' z z' l₀ t' s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t' s
    rw [← key]
    ring
  have dn := ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k (fun _ => 0) l₀
  have dn' := (Function.Surjective.denseRange (f := (Prod.snd : (RP k → ℝ) × (CP k → ℝ) → CP k → ℝ))
    fun t => ⟨(0, t), rfl⟩).dense_image continuous_snd dn
  have hfin : t ∈ {t | F₁ t = F₂ t} := cl.closure_subset_iff.2 (by
    rintro _ ⟨x, ⟨ξ, uξ, hξ⟩, rfl⟩
    exact hk _ ξ _ _ uξ hξ) (dn' t)
  exact hfin
end CyclicBaseChange.E.S
