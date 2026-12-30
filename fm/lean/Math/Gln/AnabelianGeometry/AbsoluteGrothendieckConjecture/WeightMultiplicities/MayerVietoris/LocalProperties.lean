import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.EdgeGroup
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def mv_Loc (ρ : H0 →* MulAut F) (D : Subgroup F) {n : ℕ} (y : Fin n → D) (fe : H0 → F) : Prop :=
  (∀ (g : F) (W : Subgroup F), IsOpen (W : Set F) →
    ∀ᶠ σ : H0 in 𝓝 (1 : H0), g * fe σ * (ρ σ g)⁻¹ ∈ W) ∧
  (∀ d ∈ D, ∀ W : Subgroup F, IsOpen (W : Set F) → ∀ᶠ σ : H0 in 𝓝 (1 : H0),
    d * (fe σ * ρ σ d * (fe σ)⁻¹)⁻¹ ∈ D ∧ d * (fe σ * ρ σ d * (fe σ)⁻¹)⁻¹ ∈ W) ∧
  ∀ c, Bdry D y c → ∀ W : Subgroup F, IsOpen (W : Set F) → ∀ᶠ σ : H0 in 𝓝 (1 : H0),
    ∃ u ∈ D, u ∈ W ∧ ∀ d, d ∈ Cyc c ↔ u⁻¹ * (fe σ * ρ σ d * (fe σ)⁻¹) * u ∈ Cyc c

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem mv_loc_of (hp : p ≠ 2) (hA : isJointlyContinuousAction p H0 F ρ) (D : Subgroup F)
    (hD : IsClosed (D : Set F)) {g n : ℕ}
    (α β : Fin g → D) (y : Fin n → D) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F)
    (ρ1 : H1 →* MulAut D) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hT : TwistOn p ρ D H1 h f ρ1)
    (hP : ProP p D) (hM : MarkSys p α β y) (hA1 : isJointlyContinuousAction p H1 D ρ1) (hMk : Marked p ρ1 y) :
    ∃ fe : H0 → F, mv_Loc p ρ D y fe ∧ ∀ σ : H1, fe ⟨σ, h σ.2⟩ = f σ := by
  classical
  obtain ⟨fe, hfe⟩ : ∃ fe : H0 → F, ∀ σ : H1, fe ⟨σ, h σ.2⟩ = f σ :=
    ⟨fun σ => if h' : (σ : padicInertiaSubgroup p) ∈ H1 then f ⟨σ, h'⟩ else 1, fun σ => dif_pos σ.2⟩
  have hρc : ∀ g : F, Continuous fun σ : H1 => ρ ⟨σ, h σ.2⟩ g := fun g =>
    hA.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)
  have hf1 : f 1 = 1 := by
    have h1 := hT.2.1 1 1
    have h2 : (⟨((1 : H1) : padicInertiaSubgroup p), h (1 : H1).2⟩ : H0) = 1 := rfl
    rw [h2, map_one, MulAut.one_apply, mul_one] at h1
    exact (mul_eq_left.1 h1.symm)
  have hρ1 : ∀ g : F, ρ ⟨((1 : H1) : padicInertiaSubgroup p), h (1 : H1).2⟩ g = g := fun g => by
    have h2 : (⟨((1 : H1) : padicInertiaSubgroup p), h (1 : H1).2⟩ : H0) = 1 := rfl
    rw [h2, map_one, MulAut.one_apply]
  refine ⟨fe, ⟨fun g W hW => ?_, fun d hd W hW => ?_, fun c hc W hW => ?_⟩, hfe⟩
  · apply mv_up p hH1 h
    have hc : Continuous fun σ : H1 => g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹ :=
      (continuous_const.mul hT.1).mul (hρc g).inv
    have hm : (1 : H1) ∈ (fun σ : H1 => g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹) ⁻¹' (W : Set F) := by
      show g * f 1 * (ρ ⟨((1 : H1) : padicInertiaSubgroup p), h (1 : H1).2⟩ g)⁻¹ ∈ W
      rw [hf1, hρ1, mul_one, mul_inv_cancel]
      exact W.one_mem
    filter_upwards [(hW.preimage hc).mem_nhds hm] with σ hσ
    rw [hfe]
    exact hσ
  · apply mv_up p hH1 h
    have hc : Continuous fun σ : H1 => d * (f σ * ρ ⟨σ, h σ.2⟩ d * (f σ)⁻¹)⁻¹ :=
      continuous_const.mul ((hT.1.mul (hρc d)).mul hT.1.inv).inv
    have hm : (1 : H1) ∈ (fun σ : H1 => d * (f σ * ρ ⟨σ, h σ.2⟩ d * (f σ)⁻¹)⁻¹) ⁻¹' (W : Set F) := by
      show d * (f 1 * ρ ⟨((1 : H1) : padicInertiaSubgroup p), h (1 : H1).2⟩ d * (f 1)⁻¹)⁻¹ ∈ W
      rw [hf1, hρ1, one_mul, inv_one, mul_one, mul_inv_cancel]
      exact W.one_mem
    filter_upwards [(hW.preimage hc).mem_nhds hm] with σ hσ
    rw [hfe]
    refine ⟨?_, hσ⟩
    have h3 := hT.2.2 σ ⟨d, hd⟩
    rw [← h3]
    exact D.mul_mem hd (D.inv_mem (ρ1 σ ⟨d, hd⟩).2)
  · apply mv_up p hH1 h
    filter_upwards [mv_loc_edge p ρ hp D hD α β y H1 h f ρ1 hH1 hT hP hM hA1 hMk c hc W hW] with σ hσ
    rw [hfe]
    exact hσ
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
