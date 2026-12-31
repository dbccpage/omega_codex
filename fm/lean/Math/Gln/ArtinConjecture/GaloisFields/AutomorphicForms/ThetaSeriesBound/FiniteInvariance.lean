import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.InfinitePart
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound (HasTrivialInfiniteComponents)

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem cI_act_eq_of_Fnt (g : GlobalChoices k) {v : RamanujanSelberg.G k N} (hv : HasTrivialInfiniteComponents v) (hvb : HasTrivialInfiniteComponents (g.bar v)) (w : InfinitePlace k) (s : RamanujanSelberg.G k N) :
    cI w (g.act s v) = cI w s := by
  simp only [GlobalChoices.act, complexComponent_mul_eq_mul, cI_eq_one_of_Fnt w (isFiniteAdelic_inv hv), cI_eq_one_of_Fnt w hvb, one_mul, mul_one]

theorem theta_right (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (Φa Φf : RamanujanSelberg.G k N → ℂ)
    (harch : ∃ (x0 : ℂ) (Ψ : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ), ∀ s, Φa s = x0 * ∏ w, Ψ w (cI w s))
    {v : RamanujanSelberg.G k N} (hv : HasTrivialInfiniteComponents v) (hvb : HasTrivialInfiniteComponents (g.bar v)) (hf : ∀ s, g.InAdelicSymmetricSpace s → Φf (g.act s v) = Φf s) (x : RamanujanSelberg.G k N) :
    g.θ (Φa * Φf) (x * v) = g.θ (Φa * Φf) x := by
  obtain ⟨x0, Ψ, hΨ⟩ := harch
  unfold GlobalChoices.θ
  congr 1; funext s
  rw [← act_act]
  have hs := act_mem_symmetricSpace_of_involutive₃ g hcc s.out.1.1 x s.out.2
  simp only [Pi.mul_apply]
  rw [hf _ hs, hΨ, hΨ]
  simp only [cI_act_eq_of_Fnt g hv hvb]

theorem isFiniteAdelic_conj {t u : RamanujanSelberg.G k N} (ht : HasTrivialInfiniteComponents t) (hu : HasTrivialInfiniteComponents u) : HasTrivialInfiniteComponents (t * u * t⁻¹) :=
  isFiniteAdelic_mul (isFiniteAdelic_mul ht hu) (isFiniteAdelic_inv ht)

theorem thetaFiniteInvariance_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity.ThF := by
  intro hSC hCS k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hN S t ht i => ?_⟩
  have hcc : ∀ a, g.c (g.c a) = a := (hCS k g.c g.hc).1
  have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  obtain ⟨C, hC⟩ := S.size
  obtain ⟨Lv, -, hsz⟩ := hC i 0 h0
  obtain ⟨W, hWo, hW1, hW⟩ : ∃ W : Set (RamanujanSelberg.G k (2 * n + 1)), IsOpen W ∧ (1 : RamanujanSelberg.G k (2 * n + 1)) ∈ W ∧
      ∀ u ∈ W, HasTrivialInfiniteComponents u → ∀ F : RamanujanSelberg.G k (2 * n + 1) → ℂ, Lev Lv F → ∀ g, F (g * u) = F g :=
    ⟨ArtinGaloisProofs.ThetaRegularity.CongruenceOpenNeighbourhood Lv, ArtinGaloisProofs.ThetaRegularity.isOpen_congruenceOpenNeighbourhood Lv, ArtinGaloisProofs.ThetaRegularity.one_mem_congruenceOpenNeighbourhood Lv,
      fun u hu hfu F hF y => hF u hfu (ArtinGaloisProofs.ThetaRegularity.congruence_of_mem_congruenceOpenNeighbourhood hsz.pos hu) y⟩
  have htf : HasTrivialInfiniteComponents t := ht.2.1
  refine ⟨(fun u => t * u * t⁻¹) ⁻¹' W, hWo.preimage (by fun_prop), by simpa using hW1, fun u hu hfu y => ?_⟩
  have hv := isFiniteAdelic_conj htf hfu
  show g.θ (S.Φ i 0) (y * u * t⁻¹) = g.θ (S.Φ i 0) (y * t⁻¹)
  rw [show y * u * t⁻¹ = y * t⁻¹ * (t * u * t⁻¹) by group]
  obtain ⟨x0, Ψ, v, hΨ, -⟩ := S.arch
  exact theta_right g hcc S.Φa (S.Φf i 0) ⟨x0, Ψ, hΨ⟩ hv (isFiniteAdelic_bar hCS g hv) (fun s hs => by
    have := hW _ hu hv (fun x => S.Φf i 0 (g.act s x)) (hsz.lev s hs) 1
    simpa [act_one] using this) _

theorem spectralBoundOfCuspidalBound_of_thetaBound (h3 : ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity.ThG) : ArtinGalois.ConditionalImplications.SpectralBoundOfCuspidalBound := fun h1 =>
  spectralBoundOfCompactBound_of_theta h1 thetaFiniteInvariance_holds h3

end ArtinGaloisProofs.ThetaCentralInvariance
