import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.RelationFixed

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pt_perp_span {R : ℕ} (u d : Fin R → ℂ_[p]) (hu : ∀ W, d ⬝ᵥ W = 0 → u ⬝ᵥ W = 0) : ∃ e : ℂ_[p], u = e • d := by
  by_cases hd : d = 0
  · refine ⟨0, funext fun r => ?_⟩
    have := hu (Pi.single r 1) (by simp [hd])
    simpa [dotProduct_single] using this
  · obtain ⟨r0, hr0⟩ : ∃ r0, d r0 ≠ 0 := by
      by_contra hc; push_neg at hc; exact hd (funext hc)
    refine ⟨u r0 / d r0, funext fun r => ?_⟩
    have := hu (Pi.single r 1 - (d r / d r0) • Pi.single r0 1) (by
      simp [dotProduct_sub, dotProduct_smul, dotProduct_single]; field_simp; ring)
    simp [dotProduct_sub, dotProduct_smul, dotProduct_single] at this
    rw [Pi.smul_apply, smul_eq_mul]
    rw [sub_eq_zero] at this
    rw [this]
    ring

theorem pt_smul_dot {R : ℕ} (g : padicAbsGaloisGroup p) (a u : Fin R → ℂ_[p]) :
    g • (a ⬝ᵥ u) = (fun r => g • a r) ⬝ᵥ fun r => g • u r := by
  simp only [dotProduct]
  show (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g) (∑ i, a i * u i) =
    ∑ x, (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g) (a x) * (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g) (u x)
  rw [map_sum]
  simp only [map_mul]

theorem pt_s0 (g : padicAbsGaloisGroup p) : g • (0 : ℂ_[p]) = 0 := map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g)
theorem pt_s1 (g : padicAbsGaloisGroup p) : g • (1 : ℂ_[p]) = 1 := map_one (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g)

theorem pt_fix (hp : p ≠ 2) (h n : ℕ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H,
    ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) → ∀ f, (σ : padicAbsGaloisGroup p) • ev p ξ f = ev p ξ f := by
  obtain ⟨H, oH, hH⟩ := (DeterminantFactorization.senWeightRules_holds p hp).2.2.2.2.2.2.1 n 0
  refine ⟨H, oH, fun σ hσ ξ hξ f => ?_⟩
  have E := (DeterminantFactorization.w64_EV p h).2.2 n ξ hξ
  have e : ((σ : padicAbsGaloisGroup p) • ev p ξ f) = σ • ev p ξ f := rfl
  rw [e, E.2.2.2.2.1 σ f]
  congr 1
  funext i
  exact (hH σ hσ).2.2 _ (hξ i)

variable (A : ChainFormData p)

theorem pt_I1 (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (v : Fin A.R → ℂ_[p]) :
    A.ρz ζ⁻¹ ⬝ᵥ (A.B.map (ev p ζ) *ᵥ v) = -(A.dz ζ ⬝ᵥ v) := by
  rw [dotProduct_mulVec, ← neg_dotProduct]
  congr 1
  funext r
  have h1 := congrArg (ev p ζ) (hA.2.2.2.1 (Pi.single r 1))
  rw [ap_ev_b A hζ, pt_ev_single hζ, ← torsionEvalHom_apply hζ, map_neg, torsionEvalHom_apply hζ, ap_ev_d A hζ,
    pt_ev_single hζ] at h1
  simp only [ChainFormData.bz, dotProduct_single] at h1
  rw [dotProduct_mulVec, dotProduct_single] at h1
  have e : A.ρz ζ⁻¹ = fun r => ev p ζ⁻¹ (A.ρ r) := rfl
  rw [e]
  simpa using h1

theorem pt_I2 (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    A.B.map (ev p ζ) *ᵥ A.ρz ζ = A.dz ζ⁻¹ := by
  funext r
  have h1 := congrArg (ev p ζ) (hA.2.2.1 (Pi.single r 1))
  rw [ap_ev_b A hζ, ap_ev_inv hζ, ap_ev_d A (ap_tor_inv hζ)] at h1
  have e : (fun s => ev p ζ⁻¹ ((Pi.single r 1 : Fin A.R → padicIntMvPowerSeries p A.h) s)) = Pi.single r 1 :=
    pt_ev_single (ap_tor_inv hζ) r
  rw [e, dotProduct_single] at h1
  simp only [ChainFormData.bz, single_dotProduct, one_mul] at h1
  rw [mul_one] at h1
  exact h1

theorem eq_of_B_map_ev_mulVec_eq (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) {u u' : Fin A.R → ℂ_[p]}
    (e : A.B.map (ev p ζ) *ᵥ u = A.B.map (ev p ζ) *ᵥ u') : u = u' := by
  have hdet : IsUnit (A.B.map (ev p ζ)).det := by
    have := hA.2.1.map (torsionEvalHom hζ)
    rw [RingHom.map_det] at this
    have e2 : (torsionEvalHom hζ).mapMatrix A.B = A.B.map (ev p ζ) := by ext i j; simp [torsionEvalHom_apply]
    rwa [e2] at this
  have := congrArg (fun w => (A.B.map (ev p ζ))⁻¹ *ᵥ w) e
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using this

end
end AbsoluteGrothendieck.WeightTowerSplitting.Pt
