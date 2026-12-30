import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConstantsActionLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem exists_tower_of_level_with_action : TowerLevels₃.ForAllLevelExtensions fun p _ k _ _ E _ _ _ _ _ _ _ _ _ j π κ => ∀ P 𝓘 (l : ProPLevel p (⋃₀ 𝓘)) (α : E →* MulAut l.Y.Q), p ∈ P → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π → IsStableUnderAction κ l.O → (∀ e, l.In (κ e) (α e)) →
    ∃ T : BranchedGaloisCover k l.Y.Q, T.IsFreeOnPlacesWithGenus l.Y.g ∧ ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (α e) ∅ := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex P 𝓘 l α hP gm ko ha
  obtain ⟨-, ij, -, -, kπ, hκ⟩ := id ex
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  obtain ⟨kp, cm⟩ := MarkedSurfaceGroups.keeps_inertia_and_curve_action_of_model ij hκ gm
  obtain ⟨T, on⟩ := la_of_f0_l2 curveTower_F0 curveTower_L2 p k Q hp hk F E j π κ sp ex P 𝓘 F k ∅ (fun s σ => σ = s) hP sp (by
      rintro Y E _ _ _ _ _ j π κ ex - ⟨L, fL, cu⟩
      obtain ⟨T, B, t1, t2, C, t3⟩ := OpenSubgroupCriterionThirdCase.exists_full_tower_lifts_fixing_finset Y hk.some L (fun s c => ∃ e, s = π e ∧ c = κ e) cu
      refine MarkedSurfaceGroups.exists_branchedGaloisCover_small_lifts Y sp ex ⟨T, B, C, t1, t2, ?_⟩
      rintro s _ ⟨e, a, rfl⟩ b
      rw [a] at b ⊢
      exact t3 _ b _ ⟨e, rfl, rfl⟩) (fun _ => False.elim) kp
    ⟨⊥, inferInstance, NodalFibres.nodalFibres_cb_holds p P Q _ k _ k 𝓘 (algebraMap _ _) (.refl k) (fun s a => ∃ g, ⇑s = π g ∧ a = κ g) _
      (fun _ => rfl) (fun σ σ' a b h => by rwa [show ⇑σ = σ' from funext b]) (cm _ (by
        rintro e _ ⟨g, a, rfl⟩
        exact MarkedSurfaceGroups.exists_action_eq_conj_of_proj_eq ij hκ kπ (DFunLike.coe_injective a)))⟩ l ko
  obtain ⟨Φ, θ, h⟩ := xt_of_hm hm_holds p k Q hp hk F E j π κ sp ex _ (fun _ => l) (fun _ => T) kp fun _ => ⟨ko, le_rfl, on⟩
  obtain ⟨s, a, -⟩ := h 0
  refine ⟨T, on.1, fun e => ⟨Φ 0 e, s.1 e, l.sur.forall.2 fun u z => ?_, by simp⟩⟩
  rw [← ha e u ⟨_, ko e _ u.2⟩ rfl, ← a.2.2, ← a.2.2]
  show (Φ 0 e * Φ 0 (j u)) z = (Φ 0 (j (κ e u)) * Φ 0 e) z
  rw [← map_mul, ← map_mul, hκ, inv_mul_cancel_right]
end ProPGrothendieck.IR
