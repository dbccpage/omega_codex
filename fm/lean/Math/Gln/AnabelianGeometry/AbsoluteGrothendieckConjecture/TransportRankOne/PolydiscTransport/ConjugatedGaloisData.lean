import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.JetCoordinates

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inv_smul_inertiaConj_smul (σ0 : padicAbsGaloisGroup p) (σ : padicInertiaSubgroup p) (x : ℂ_[p]) :
    σ0⁻¹ • (inertiaConjEquiv σ0 σ • x) = σ • (σ0⁻¹ • x) := by
  show σ0⁻¹ • ((inertiaConjEquiv σ0 σ : padicAbsGaloisGroup p) • x) = (σ : padicAbsGaloisGroup p) • (σ0⁻¹ • x)
  rw [κ_coe]
  calc σ0⁻¹ • ((σ0 * (σ : padicAbsGaloisGroup p) * σ0⁻¹) • x) = (σ0⁻¹ * (σ0 * (σ : padicAbsGaloisGroup p) * σ0⁻¹)) • x :=
        (mul_smul _ _ _).symm
    _ = ((σ : padicAbsGaloisGroup p) * σ0⁻¹) • x := by congr 1; group
    _ = (σ : padicAbsGaloisGroup p) • (σ0⁻¹ • x) := mul_smul _ _ _

theorem galoisData_comp_inertiaConj {h R : ℕ} (σ0 : padicAbsGaloisGroup p) (act act' : OpenInertiaAction p h) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHG : H ≤ act.G) (hκ : ∀ τ ∈ H, inertiaConjEquiv σ0 τ ∈ act'.G)
    (hmat : ∀ τ ∈ H, openActionMatrixEntry p act' (inertiaConjEquiv σ0 τ) = openActionMatrixEntry p act τ)
    (U'' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (hG : galoisOpenActionCocycleData p h R act' act'.G U'') :
    galoisOpenActionCocycleData p h R act H (fun τ => U'' (inertiaConjEquiv σ0 τ)) := by
  have hsub : ∀ τ ∈ H, openActionSubst p act' (inertiaConjEquiv σ0 τ) = openActionSubst p act τ := fun τ hτ => by
    funext f; unfold openActionSubst; rw [hmat τ hτ]
  refine ⟨⟨hH, hHG⟩, by simp only [map_one]; exact hG.2.1, ?_, ?_, ?_⟩
  · intro σ hσ τ hτ
    simp only [map_mul]
    rw [hG.2.2.1 _ (hκ σ hσ) _ (hκ τ hτ), hsub σ hσ]
  · intro k
    have ht : Tendsto (inertiaConjEquiv σ0) (𝓝 1) (𝓝 1) := by
      have := (continuous_inertiaConjEquiv σ0).tendsto 1; rwa [map_one] at this
    exact (ht.eventually (hG.2.2.2.1 k)).mono fun σ hσ hmem => hσ (hκ σ hmem)
  · intro n z hz k
    have hz' : ∀ i, (1 + σ0 • z i) ^ (p ^ n) = 1 := fun i => by
      have e : 1 + σ0 • z i = σ0 • (1 + z i) := by simp only [smul_eq_toRingHom_apply, map_add, map_one]
      rw [e, smul_eq_toRingHom_apply, ← map_pow, hz i, map_one]
    obtain ⟨Hz, hzo, -, hzc, N, K, c, m, w, hw0, heq, hspan⟩ := hG.2.2.2.2 n (fun i => σ0 • z i) hz' k
    have hz0 : (fun i => σ0⁻¹ • σ0 • z i) = z := funext fun i => inv_smul_smul σ0 (z i)
    refine ⟨Hz.comap (inertiaConjEquiv σ0).toMonoidHom ⊓ H, (isOpen_preimage_inertiaConjEquiv σ0 hzo).inter hH, inf_le_right,
      fun σ hσ => ?_, N, K, fun l q => σ0⁻¹ • c l q, m, w, hw0, fun σ hσ l => ?_, fun v hv => ?_⟩
    · have := hzc _ hσ.1
      simp only [MulEquiv.coe_toMonoidHom] at this
      rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.cyclotomicChar_conj (isCj_kappa σ0), hmat σ hσ.2] at this
      exact this
    · have key := congrArg (galoisJetAction σ0⁻¹) (heq _ hσ.1 l)
      rw [galoisJetAction_sum, galoisJetAction_smul, galoisJetAction_sum] at key
      simp only [MulEquiv.coe_toMonoidHom] at key
      simp only [Φ_jet, hz0, hsub σ hσ.2, inv_smul_inertiaConj_smul, AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.cyclotomicChar_conj (isCj_kappa σ0)] at key
      rw [smul_eq_toRingHom_apply, map_pow, ← smul_eq_toRingHom_apply, AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.iota_fix] at key
      exact key
    · have hv' : ∀ r I, k < multiIndexTotalDegree I → galoisJetAction σ0 v r I = 0 := fun r I hI => by
        simp only [galoisJetAction, hv r I hI, galois_smul_zero_padicComplex]
      have := galoisJetAction_mem_span_image σ0⁻¹ (hspan _ hv')
      rw [galoisJetAction_inv_apply] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l, by rw [galoisJetAction_sum]; simp only [Φ_jet, hz0]⟩
