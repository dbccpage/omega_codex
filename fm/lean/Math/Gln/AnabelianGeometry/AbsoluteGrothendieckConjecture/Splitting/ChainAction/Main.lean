import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.LiftMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def re_stab {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F) (W : Subgroup F) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | ∃ hσ : σ ∈ H0, ∀ u, ρ ⟨σ, hσ⟩ u ∈ W ↔ u ∈ W}
  one_mem' := ⟨H0.one_mem, fun u => by rw [show (⟨1, H0.one_mem⟩ : H0) = 1 from rfl, map_one]; rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, h1⟩ ⟨hτ, h2⟩
    refine ⟨H0.mul_mem hσ hτ, fun u => ?_⟩
    rw [show (⟨σ * τ, H0.mul_mem hσ hτ⟩ : H0) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ from rfl, map_mul, MulAut.mul_apply, h1, h2]
  inv_mem' := by
    rintro σ ⟨hσ, h1⟩
    refine ⟨H0.inv_mem hσ, fun u => ?_⟩
    rw [show (⟨σ⁻¹, H0.inv_mem hσ⟩ : H0) = (⟨σ, hσ⟩ : H0)⁻¹ from rfl, ← h1, map_inv, MulAut.apply_inv_self]

theorem re_Real : UniformWeightSurfaceGroups.SubAuxiliaryStatement p → Real_Cut p := by
  intro hSub H0 F _ _ _ _ _ _ ρ g a b s hyp W hW
  have : CompactSpace W := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen W hW).isCompact
  obtain ⟨⟨g', a', b', hS'⟩, ⟨H2, ρ2, ho2, h20, hres2⟩, h3⟩ := hSub H0 F ρ g a b s hyp W hW
  have h10 : re_stab ρ W ≤ H0 := fun σ hσ => hσ.1
  have hK : actionPreservesSubgroup p ρ (re_stab ρ W) W := fun σ hσ => hσ.2
  have ho1 : IsOpen (re_stab ρ W : Set (padicInertiaSubgroup p)) := by
    refine Subgroup.isOpen_mono (H₁ := H2) (fun σ hσ => ⟨h20 hσ, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩) ho2
    · have e := hres2 (⟨σ, hσ⟩ : H2)⁻¹ ⟨_, hu⟩
      rw [show (⟨((⟨σ, hσ⟩ : H2)⁻¹ : H2), h20 (⟨σ, hσ⟩ : H2)⁻¹.2⟩ : H0) = (⟨σ, h20 hσ⟩ : H0)⁻¹ from rfl, map_inv ρ,
        MulAut.inv_apply_self] at e
      rw [← e]; exact Subtype.coe_prop _
    · rw [← hres2 ⟨σ, hσ⟩ ⟨u, hu⟩]; exact Subtype.coe_prop _
  let ρ1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p W ρ (re_stab ρ W) h10 hK
  have hres : ∀ (σ : re_stab ρ W) (v : W), ((ρ1 σ v : W) : F) = ρ ⟨σ, h10 σ.2⟩ v := fun _ _ => rfl
  have h4 := (h3 _ ρ1 ho1 ⟨h10, hres⟩).1
  obtain ⟨hG, hT, hχ, -⟩ := (h4 g' a' b' hS').2
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hL⟩ :=
    InertiaProjectiveLifting.special_lift_exists p _ W ρ1 g' _ _ ho1 hG.2.2.1 hT hG.2.2.2.2.1 hχ
  have hS : Sys p W g' fun j => pr (gen (generatorEquivProdFinTwo g' j)) := re_surf hL.2.2.2.2.1
  obtain ⟨-, hT2, hχ2, -⟩ := (h4 g' _ _ hS).2
  have hB := ProPSurfaceGroupDuality.markedSurfaceSystemsArePresentations_holds p _ W ρ1 hG.2.2.2.2.1
  have hO := (hB.2.2 g' _ _ (fun j => pr (gen (generatorEquivProdFinTwo g' j))) (by
    funext j
    rcases j with i | i | c
    · rfl
    · rfl
    · exact c.elim0) hT2).2 hχ2
  refine ⟨g', _, hS, fun N h act Nm ab ψ _ hLat hP hC _ hN => ?_⟩
  have hle : act.G ≤ re_stab ρ W := fun σ hσ => ⟨hP.1 hσ, hP.2.1 ⟨σ, hP.1 hσ⟩ hσ⟩
  obtain ⟨U, hU, hρ, hKK⟩ := re_lift h10 hres hL hle hP hC
  have hE : re_E ρ (fun j => pr (gen (generatorEquivProdFinTwo g' j))) ψ act U := fun σ hσ =>
    ⟨ρ1 ⟨σ, hle hσ⟩, (hB.1 _).1, hres ⟨σ, hle hσ⟩, hKK ⟨σ, hle hσ⟩ hσ, hO ⟨σ, hle hσ⟩⟩
  have hA := hyp.1.2.2.2.2.1
  obtain ⟨T, hT⟩ := re_act hyp.1.2.2.1 hW hS hA hP hC hE hN hLat hU hρ
  exact ⟨U, T, hT, fun σ hσ y y' k hy hk => isChainOf_galois_action hA hP hC hE σ hσ y y' k hy hk⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
