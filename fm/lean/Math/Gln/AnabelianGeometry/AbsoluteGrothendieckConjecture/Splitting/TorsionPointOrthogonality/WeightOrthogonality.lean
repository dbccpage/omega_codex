import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.OrthogonalSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : ChainFormData p) {act : OpenInertiaAction p A.h} {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)}
  {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]} {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)}

theorem pt_row_d (hA0 : A.Act0 act U N T) {ξ : Fin A.h → ℂ_[p]} (hξ : Tor p ξ) {n : ℕ} (hn : ∀ i, ξ i ^ p ^ n = 1)
    {σ : padicInertiaSubgroup p} (hσG : σ ∈ act.G) (hσ : σ ∈ AbsoluteGrothendieck.SenSplittingMarkedGroup.O.inertiaCongruenceLevelSet p act (n + 1)) :
    A.dz ξ ᵥ* (U σ).map (ev p ξ) = A.dz ξ := by
  funext r
  have hd := hA0.2.1 σ hσG (Pi.single r 1)
  rw [omv_single_eq_mulVec_single, pt_d_single] at hd
  have h1 := congrArg (ev p ξ) hd
  rw [pt_ev_sub hn hσ, ap_ev_d A hξ, pt_ev_mulVec hξ, pt_ev_single hξ, dotProduct_mulVec, dotProduct_single, mul_one] at h1
  exact h1

theorem pt_U_inv (hA0 : A.Act0 act U N T) {ξ : Fin A.h → ℂ_[p]} (hξ : Tor p ξ) {n : ℕ} (hn : ∀ i, ξ i ^ p ^ n = 1)
    {σ : padicInertiaSubgroup p} (hσG : σ ∈ act.G) (hσG' : σ⁻¹ ∈ act.G) (hσ : σ ∈ AbsoluteGrothendieck.SenSplittingMarkedGroup.O.inertiaCongruenceLevelSet p act (n + 1)) :
    (U σ).map (ev p ξ) * (U σ⁻¹).map (ev p ξ) = 1 := by
  have hc := hA0.1.2.1.2.1 σ hσG σ⁻¹ hσG'
  rw [mul_inv_cancel, hA0.1.2.1.1] at hc
  have h2 := congrArg (fun M => M.map (ev p ξ)) hc
  rw [pt_ev_map_one hξ, pt_ev_map_mul hξ, Matrix.map_map] at h2
  have e : (ev p ξ ∘ openActionSubst p act σ) = ev p ξ := funext (pt_ev_sub hn hσ)
  rw [e] at h2
  exact h2.symm

theorem pt_c1 (hA : A.Ok) (hA0 : A.Act0 act U N T) :
    ∀ ζ, Tor p ζ → ∀ (k k' : ℤ) (x x' v : Fin A.R → ℂ_[p]), A.EigR act U ζ k x → A.EigR act U ζ⁻¹ k' x' →
      k + k' ≠ 1 → A.B.map (ev p ζ) *ᵥ v = x' → x ⬝ᵥ v = 0 := by
  intro ζ hζ k k' x x' v hx hx' hkk hv
  have hp : p ≠ 2 := by have := hA0.1.1.1; omega
  obtain ⟨n, hn⟩ := id hζ
  have hn' : ∀ i, (ζ⁻¹) i ^ p ^ n = 1 := fun i => by rw [Pi.inv_apply, inv_pow, hn i, inv_one]
  have hζ' := ap_tor_inv hζ
  have hdv : A.dz ζ ⬝ᵥ v = 0 := by
    have h1 := pt_I1 A hA hζ v
    rw [hv, dotProduct_comm, hx'.1] at h1
    exact neg_eq_zero.1 h1.symm
  obtain ⟨H1, o1, -, e1⟩ := hx.2
  obtain ⟨H2, o2, -, e2⟩ := hx'.2
  obtain ⟨H3, o3, -, e3⟩ := hA0.2.2.2.2.1 ζ hζ
  obtain ⟨K, oK, lK, hK⟩ := AbsoluteGrothendieck.OpenSubgroupModule.Sen.exists_open_subgroup_congruenceLevel hA0.1.1 (n + 1)
  obtain ⟨H4, o4, f4⟩ := pt_fix hp A.h n
  refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp (H1 ⊓ H2 ⊓ H3 ⊓ K ⊓ H4) (k + k' - 1) (x ⬝ᵥ v)
    ((((o1.inter o2).inter o3).inter oK).inter o4) (by omega) fun σ hσ => ?_
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hk⟩, h4⟩ := hσ
  rw [AbsoluteGrothendieck.W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  have hc : chi p (σ : padicAbsGaloisGroup p) ≠ 0 := AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.chi_inertia_ne_zero₂ p σ
  set c := chi p (σ : padicAbsGaloisGroup p) with hcdef
  set g := (σ : padicAbsGaloisGroup p) with hg
  have fζ : ∀ f, g • ev p ζ f = ev p ζ f := f4 σ h4 ζ hn
  set sv : Fin A.R → ℂ_[p] := fun r => g • v r with hsv
  set sx' : Fin A.R → ℂ_[p] := fun r => g • x' r with hsx'
  have F1 : A.B.map (ev p ζ) *ᵥ sv = sx' := by
    funext r
    simp only [hsx', ← hv]
    show (fun j => ev p ζ (A.B r j)) ⬝ᵥ sv = g • ((fun j => ev p ζ (A.B r j)) ⬝ᵥ v)
    rw [pt_smul_dot]
    simp only [fζ]
    rfl
  have F2 : A.dz ζ ⬝ᵥ sv = 0 := by
    have := pt_smul_dot g (A.dz ζ) v
    rw [hdv, pt_s0] at this
    have e : (fun r => g • A.dz ζ r) = A.dz ζ := funext fun r => fζ _
    rw [e] at this
    exact this.symm
  set M := (U σ).map (ev p ζ) with hM
  have key : ∀ W, A.dz ζ⁻¹ ⬝ᵥ W = 0 →
      (c ^ k' • (A.B.map (ev p ζ) *ᵥ (M *ᵥ sv)) - c • (A.B.map (ev p ζ) *ᵥ v)) ⬝ᵥ W = 0 := by
    intro W hW
    have hinv := pt_U_inv A hA0 hζ' hn' (lK hk) (lK (K.inv_mem hk)) (hK σ hk)
    set w := (U σ⁻¹).map (ev p ζ⁻¹) *ᵥ W with hwdef
    have hMw : (U σ).map (ev p ζ⁻¹) *ᵥ w = W := by rw [hwdef, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hw : A.dz ζ⁻¹ ⬝ᵥ w = 0 := by
      rw [hwdef, dotProduct_mulVec, pt_row_d A hA0 hζ' hn' (lK (K.inv_mem hk)) (hK σ⁻¹ (K.inv_mem hk))]
      exact hW
    have E3 := e3 σ h3 sv w F2 hw
    have E2 := e2 σ h2 w hw
    simp only [ChainFormData.bz] at E3
    rw [hMw, F1] at E3
    rw [← dotProduct_mulVec, hMw] at E2
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm, E3, hv,
      dotProduct_comm _ W, dotProduct_comm W x', E2, dotProduct_comm w sx']
    ring
  obtain ⟨e, he⟩ := pt_perp_span _ _ key
  rw [← pt_I2 A hA hζ] at he
  have he2 : c ^ k' • (M *ᵥ sv) - c • v = e • A.ρz ζ := eq_of_B_map_ev_mulVec_eq A hA hζ (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact he)
  have hxv := congrArg (fun u => x ⬝ᵥ u) he2
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hx.1, mul_zero] at hxv
  have E1 := e1 σ h1 sv F2
  rw [← dotProduct_mulVec] at E1
  have hsxv : (fun r => g • x r) ⬝ᵥ sv = g • (x ⬝ᵥ v) := (pt_smul_dot g x v).symm
  rw [hsxv] at E1
  show c ^ (k + k' - 1) * (g • (x ⬝ᵥ v)) = x ⬝ᵥ v
  have h5 : c ^ k' * (c ^ k * g • (x ⬝ᵥ v)) = c * (x ⬝ᵥ v) := by rw [← E1]; linear_combination hxv
  have e6 : c ^ (k + k' - 1) = c ^ k' * c ^ k * c⁻¹ := by
    rw [zpow_sub₀ hc, zpow_add₀ hc, zpow_one, div_eq_mul_inv, mul_comm (c ^ k)]
  rw [e6]
  calc c ^ k' * c ^ k * c⁻¹ * (g • (x ⬝ᵥ v)) = c⁻¹ * (c ^ k' * (c ^ k * g • (x ⬝ᵥ v))) := by ring
    _ = c⁻¹ * (c * (x ⬝ᵥ v)) := by rw [h5]
    _ = x ⬝ᵥ v := by field_simp

end
end AbsoluteGrothendieck.WeightTowerSplitting.Pt
