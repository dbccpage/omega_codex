import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.Defs
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTheoremNiceness

theorem hp_move {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)
    (f : RamanujanSelberg.Pl F → ℂ) (g : AutomorphicTensorProduct.Pl k → ℂ) (hfg : ∀ v, f v = g (AutomorphicRepresentationsGL.plE σ v)) (y : ℂ)
    (h : HasProd (fun v : {v : RamanujanSelberg.Pl F // v ∉ (∅ : Finset (RamanujanSelberg.Pl F))} => f v.1) y) : HasProd g y := by
  have e1 : HasProd f y :=
    (Equiv.subtypeUnivEquiv (p := fun v : RamanujanSelberg.Pl F => v ∉ (∅ : Finset (RamanujanSelberg.Pl F)))
      (fun v => Finset.notMem_empty v)).hasProd_iff.1 h
  have e2 : HasProd (g ∘ AutomorphicRepresentationsGL.plE σ) y := by
    have : g ∘ AutomorphicRepresentationsGL.plE σ = f := funext fun v => (hfg v).symm
    rw [this]; exact e1
  exact (AutomorphicRepresentationsGL.plE σ).hasProd_iff.1 e2

theorem fp_move {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)
    (f : RamanujanSelberg.Pl F → ℂ) (g : AutomorphicTensorProduct.Pl k → ℂ) (hfg : ∀ v, f v = g (AutomorphicRepresentationsGL.plE σ v)) : ∏ᶠ v, f v = ∏ᶠ u, g u := by
  rw [show f = fun v => g (AutomorphicRepresentationsGL.plE σ v) from funext hfg]
  exact finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ)

theorem assemble (hT : TwistP) (hF : LocalFactorComparison) (hE : EulerProductExtension) (hP : PhragmenLindelofGrowth₂) : ArtinGalois.ConverseCentralCharacter.TwistedFunctionalEquationModelForm := by
  unfold ArtinGalois.ConverseCentralCharacter.TwistedFunctionalEquationModelForm
  intro L2 Lc Le Bo Mn Op a ε r hL k _ F _ _ σ n hn S t V hTF φ hφn hsm hdet φX φ₀ hPF hyp
  obtain ⟨D, Φ, hD, hΦ, hfac⟩ := hF L2 Lc Le Bo a ε r hL k F σ
  refine ⟨1, one_ne_zero, fun ρ lam hTw => ?_⟩
  obtain ⟨τ, ψ, η, ηX, hτn, hof, hutw, hten, hX, hpar, heb, hebd, hexp⟩ :=
    hT L2 Lc Le Bo Mn Op a ε r hL k F σ n hn S t V hTF φ hφn hsm hdet φX φ₀ hPF ρ lam hTw
  obtain ⟨hnice, hinv⟩ := hyp τ ψ η hτn hof hutw hten
  set η₀ := CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ₀ with hη₀
  obtain ⟨η', hdu⟩ := ((Op.1 a ε r hL F F).1 η η).2.1
  obtain ⟨Λ, Λ', dΛ, dΛ', bΛ, bΛ', ls, ls', fe⟩ := hnice D Φ η' hD hΦ hdu
  obtain ⟨fL, fe1, fI, fe2, fne, fcof, ⟨b, B, b0, B0, hbB⟩, fdu, fram⟩ := hfac η ηX η₀ hX hpar
  obtain ⟨η'X, hX', hpar'⟩ := fdu η' hdu
  obtain ⟨gL, -, gI, -⟩ := hfac η' η'X (CompletedLFunctionTheory.dualF η₀) hX' hpar'
  set E : ℂ → ℂ := fun s => Λ s * CompletedLFunctionTheory.LI η₀ s with hE_
  set Ed : ℂ → ℂ := fun s => Λ' s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) s with hEd_
  have dE : Differentiable ℂ E := dΛ.mul (ArtinGaloisProofs.ConverseTheoremSupercuspidal.differentiable_LI η₀)
  have dEd : Differentiable ℂ Ed := dΛ'.mul (ArtinGaloisProofs.ConverseTheoremSupercuspidal.differentiable_LI _)
  obtain ⟨x₀, hx₀⟩ := ls
  obtain ⟨x₁, hx₁⟩ := ls'
  have pE : ∀ s : ℂ, x₀ < s.re → HasProd (fun u => (CompletedLFunctionTheory.LF η₀ u s)⁻¹) (E s) := fun s hs => by
    refine hp_move σ (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) _ (fun v => by rw [fL v s]) _ ?_
    have := (hx₀ s hs).1
    simpa only [hE_, fI s] using this
  have pEd : ∀ s : ℂ, x₁ < s.re → HasProd (fun u => (CompletedLFunctionTheory.LF (CompletedLFunctionTheory.dualF η₀) u s)⁻¹) (Ed s) := fun s hs => by
    refine hp_move σ (fun v => ((η'.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) _ (fun v => by rw [gL v s]) _ ?_
    have := (hx₁ s hs).1
    simpa only [hEd_, gI s] using this
  obtain ⟨qE, CE, bE⟩ := hE k η₀ E x₀ heb dE pE
  obtain ⟨qEd, CEd, bEd⟩ := hE k (CompletedLFunctionTheory.dualF η₀) Ed x₁ hebd dEd pEd
  have epsEq : ∀ s, (∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s) = ∏ᶠ u, CompletedLFunctionTheory.eF 1 η₀ u s := fun s =>
    fp_move σ _ _ fun v => fe1 v s
  have FE : ∀ s, E s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) (1 - s) =
      1 * CompletedLFunctionTheory.eI 1 η₀ s * CompletedLFunctionTheory.LI η₀ s * (∏ᶠ v, CompletedLFunctionTheory.eF 1 η₀ v s) * Ed (1 - s) := fun s => by
    simp only [hE_, hEd_]
    rw [fe s, epsEq s, fe2 s]
    ring
  have FE2 : ∀ s, E s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) (1 - s) = (epsilonInfinite η * b) * (B : ℂ) ^ s * CompletedLFunctionTheory.LI η₀ s * Ed (1 - s) :=
    fun s => by rw [FE s, hbB s, ← fe2 s]; ring
  obtain ⟨polE, polEd⟩ := hP k η₀ E Ed Λ Λ' (epsilonInfinite η * b) B hexp (mul_ne_zero fne b0) B0 dΛ dΛ' bΛ bΛ'
    (fun s => rfl) (fun s => rfl) FE2 ⟨max CE CEd, fun s hs => ⟨(bE s hs).trans (le_max_left _ _),
      (bEd s hs).trans (le_max_right _ _)⟩⟩
  refine ⟨E, Ed, Λ, dE, dEd, polE, polEd, dΛ, fun s hs => ⟨qE s hs, qEd s hs⟩, ?_, fcof, fun s => rfl, FE⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
  exact fram v (hinv v hv)

end ArtinGaloisProofs.ConverseTheoremNiceness
