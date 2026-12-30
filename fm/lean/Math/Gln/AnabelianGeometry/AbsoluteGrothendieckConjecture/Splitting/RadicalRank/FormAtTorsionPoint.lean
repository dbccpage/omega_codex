import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Annihilators

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ev_pi_single_one {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {R : ℕ} (r : Fin R) :
    (fun s => ev p ζ ((Pi.single r 1 : Fin R → padicIntMvPowerSeries p h) s)) = Pi.single r 1 := by
  funext s
  by_cases e : s = r
  · subst e; simp [← torsionEvalHom_apply hζ]
  · simp [Pi.single_apply, e, ← torsionEvalHom_apply hζ]

theorem ev_neg₂ {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (x : padicIntMvPowerSeries p h) : ev p ζ (-x) = -ev p ζ x := by
  rw [← torsionEvalHom_apply hζ, map_neg, torsionEvalHom_apply]

variable (A : ChainFormData p)

theorem B_map_ev_mulVec_rhoz (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    A.B.map (ev p ζ) *ᵥ A.ρz ζ = A.dz ζ⁻¹ := by
  funext j
  have e := congrArg (ev p ζ) (hA.2.2.1 (Pi.single j 1))
  rw [ap_ev_b A hζ, ap_ev_inv hζ, ap_ev_d A (ap_tor_inv hζ), ev_pi_single_one (ap_tor_inv hζ)] at e
  rw [ChainFormData.bz, single_dotProduct, one_mul, dotProduct_single, mul_one] at e
  exact e

theorem rhoz_inv_dotProduct_B_mulVec (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (v : Fin A.R → ℂ_[p]) :
    A.ρz ζ⁻¹ ⬝ᵥ (A.B.map (ev p ζ) *ᵥ v) = -(A.dz ζ ⬝ᵥ v) := by
  have hrow : A.ρz ζ⁻¹ ᵥ* A.B.map (ev p ζ) = -A.dz ζ := by
    funext i
    have e := congrArg (ev p ζ) (hA.2.2.2.1 (Pi.single i 1))
    rw [ap_ev_b A hζ, ev_neg₂ hζ, ap_ev_d A hζ, ev_pi_single_one hζ] at e
    rw [ChainFormData.bz, dotProduct_mulVec, dotProduct_single, mul_one, dotProduct_single, mul_one] at e
    rw [Pi.neg_apply]
    exact e
  rw [dotProduct_mulVec, hrow, neg_dotProduct]

theorem isUnit_det_B_map_ev_of_tor (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : IsUnit (A.B.map (ev p ζ)).det := by
  have e : A.B.map (ev p ζ) = (torsionEvalHom hζ).mapMatrix A.B := by ext i j; simp [torsionEvalHom_apply]
  rw [e, ← RingHom.map_det]
  exact hA.2.1.map _

theorem exists_B_map_ev_mulVec_eq (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (x : Fin A.R → ℂ_[p]) :
    ∃ v, A.B.map (ev p ζ) *ᵥ v = x :=
  (Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_B_map_ev_of_tor A hA hζ))) x

theorem dz_dotProduct_eq_zero_of_mem_Jz (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) {w : Fin A.R → ℂ_[p]} (hw : w ∈ A.SpanOfValuesAt ζ) :
    A.dz ζ ⬝ᵥ w = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← ap_ev_d A hζ, hA.2.2.2.2.2.2 z hz, ← torsionEvalHom_apply hζ, map_zero]
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem rhoz_mem_Jz (hA : A.Ok) (ζ : Fin A.h → ℂ_[p]) : A.ρz ζ ∈ A.SpanOfValuesAt ζ :=
  Submodule.subset_span ⟨A.ρ, hA.2.2.2.2.2.1, rfl⟩

theorem dz_dotProduct_rhoz (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : A.dz ζ ⬝ᵥ A.ρz ζ = 0 :=
  dz_dotProduct_eq_zero_of_mem_Jz A hA hζ (rhoz_mem_Jz A hA ζ)

theorem dz_ne_zero_of_ne_one (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (h1 : ζ ≠ 1) : A.dz ζ ≠ 0 := by
  intro h0
  apply h1
  obtain ⟨n, hn⟩ := id hζ
  have E := (DeterminantFactorization.w64_EV p A.h).2.2 n ζ hn
  have hδ : ∀ r, ev p ζ (DeterminantFactorization.grp p (A.δ r)) = 1 := fun r => by
    have := congrFun h0 r
    simp only [ChainFormData.dz, Pi.zero_apply] at this
    rw [← torsionEvalHom_apply hζ, map_sub, map_one, sub_eq_zero, torsionEvalHom_apply] at this
    exact this
  funext i
  obtain ⟨c, hc⟩ := hA.1 (Pi.single i 1)
  have hcv : c ᵥ* (Matrix.of fun r j => A.δ r j) = Pi.single i 1 := by
    rw [hc]; funext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  have h2 := E.2.2.1 A.R (Matrix.of fun r j => A.δ r j) (DeterminantFactorization.grp p c)
  rw [((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 A.R A.h (Matrix.of fun r j => A.δ r j)).2.1 c, hcv] at h2
  have h3 : (fun r => ev p ζ (DeterminantFactorization.grp p ((Matrix.of fun r j => A.δ r j) r))) = (1 : Fin A.R → ℂ_[p]) :=
    funext fun r => hδ r
  rw [h3] at h2
  have h4 : ev p (1 : Fin A.R → ℂ_[p]) (DeterminantFactorization.grp p c) = 1 := by
    rw [((DeterminantFactorization.w64_EV p A.R).2.2 0 1 (fun _ => by simp)).2.1 c]; simp
  rw [h4, (DeterminantFactorization.w64_GR p A.h).2.2.2.1 i, ← torsionEvalHom_apply hζ, map_add, map_one, torsionEvalHom_apply,
    ap_ev_X hζ] at h2
  simp only [Pi.one_apply]
  linear_combination h2

theorem rhoz_ne_zero (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (h1 : ζ ≠ 1) : A.ρz ζ ≠ 0 := by
  intro h0
  apply dz_ne_zero_of_ne_one A hA (ap_tor_inv hζ) (fun e => h1 (inv_eq_one.1 e))
  rw [← B_map_ev_mulVec_rhoz A hA hζ, h0, mulVec_zero]

theorem rhoz_mem_radicalAt (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : A.ρz ζ ∈ A.radicalAt ζ :=
  Submodule.mem_inf.2 ⟨rhoz_mem_Jz A hA ζ, (mem_orthogonalComplementAt A).2 fun w hw => by
    rw [ChainFormData.bz, B_map_ev_mulVec_rhoz A hA hζ, dotProduct_comm]; exact dz_dotProduct_eq_zero_of_mem_Jz A hA (ap_tor_inv hζ) hw⟩

theorem rad_line (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (h1 : ζ ≠ 1)
    (hr : Module.finrank ℂ_[p] (A.radicalAt ζ) = 1) {v : Fin A.R → ℂ_[p]} (hv : v ∈ A.radicalAt ζ) :
    ∃ t : ℂ_[p], v = t • A.ρz ζ := by
  have hne : (⟨A.ρz ζ, rhoz_mem_radicalAt A hA hζ⟩ : A.radicalAt ζ) ≠ 0 := fun e =>
    rhoz_ne_zero A hA hζ h1 (congrArg Subtype.val e)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hr ⟨v, hv⟩
  exact ⟨t, (congrArg Subtype.val ht).symm⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det2
