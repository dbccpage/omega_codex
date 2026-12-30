import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements

noncomputable section

namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up)

theorem level_proP_quotients_property_atEveryPrime : aLVAtEveryPrime := by
  intro p _ P Q _ _ _ _ _ _ F _ _ _ _ _ _ g a b ⟨hp2, hp, hS, hP⟩ V q hV hN hq
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, -, hπ, -, h0, -⟩ := (ProfiniteSurfaceLocalTheorem.instances_section_condition_atEveryPrime p hp2).2 g hS.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  obtain ⟨r, rc, rs, rfl, rfl, rk⟩ := exists_map_from_profinite_surface_group (profiniteSurface_of_preAll hS.1 h0) hS hP
  have hU : IsOpen (V.comap r : Set π.ker) := hV.preimage rc
  have hq' := proP_quotient_comap hp r rc rs rk V hV (hP ⟨⟨V, hV⟩, hN⟩) q hq
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := rs s
    exact ProfiniteSurfaceLocalTheorem.faithfulActionStatement_holds₂ p _ g α β _ F _ hS.1 h0 hU inferInstance hq' s fun u u' e => hs _ _ (by
      show r u' = r s * r u * (r s)⁻¹
      rw [e, map_mul, map_mul, map_inv])
  have H := ProfiniteSurfaceLocalTheorem.openSubgroupIsSurfaceGroup_holds _ g α β _ (le_of_lt hS.1) h0 hU
  rw [V.index_comap_of_surjective rs] at H
  obtain ⟨α1, β1, h1, ho⟩ := H
  have := Subgroup.quotient_finite_of_isOpen _ hV
  have hi : V.index ≠ 0 := V.index_ne_zero_of_finite
  have hg : 2 ≤ V.index * (g - 1) + 1 := Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero hi) (by have := hS.1; omega))
  have s1 := surfaceSystem_top_of_isProPSurfaceGroup (isProPSurfaceGroup_comp_proP_quotient hU hq' (sf_of_sfS (Set.mem_univ p) (profiniteSurface_of_preAll hg h1)))
  refine ⟨_, _, ⟨hp2, ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV).2 F q hq).1, s1⟩, fun ψ κ u hψ hκ => ?_⟩
  obtain ⟨z, hz⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p s1 κ
  have hr : ∀ l, IsHom p ⊤ l → IsHom p ⊤ fun x => l (r x) := fun l hl =>
    ⟨((continuousOn_univ.1 hl.1).comp rc).continuousOn, fun x _ y _ => (congrArg l (map_mul r x y)).trans (hl.2 _ trivial _ trivial)⟩
  have hψ' : ∀ l, IsHom p ⊤ l → IsHom p ⊤ fun x => l (ψ x) := fun l hl =>
    ⟨((continuousOn_univ.1 hl.1).comp hψ).continuousOn, fun x _ y _ => (congrArg l (map_mul ψ x y)).trans (hl.2 _ trivial _ trivial)⟩
  have hz' : ActsOnSecondHomologyBy p (tp (r ∘ α)) (tp (r ∘ β)) ψ z := fun l l' hl hl' => by
    obtain ⟨m, hm, em⟩ := exists_isHom_factor_proP_quotient hV hq hl
    obtain ⟨m', hm', em'⟩ := exists_isHom_factor_proP_quotient hV hq hl'
    have k : ∀ v, m (κ (q v)) = l (ψ v) ∧ m' (κ (q v)) = l' (ψ v) := fun v => by
      obtain ⟨v', e1, e2⟩ := hκ v
      rw [← e1, ← e2, em, em']
      exact ⟨rfl, rfl⟩
    have e := hz m m' hm hm'
    have e1 := ho p _ _ (hr _ hl) (hr _ hl')
    have e2 := ho p _ _ (hr _ (hψ' _ hl)) (hr _ (hψ' _ hl'))
    simp only [SecondMomentModules.om, Function.comp_apply, MonoidHom.comp_apply, em, em', (k _).1, (k _).2] at e e1 e2 ⊢
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hi : (V.index : ℤ_[p]) ≠ 0) ?_
    rw [← e2, mul_left_comm, ← e1]
    exact e
  exact ⟨fun h => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p (surfaceSystem_top_of_isProPSurfaceGroup (sf_of_sfS hp hS)) hz' h ▸ hz, fun h => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p s1 hz h ▸ hz'⟩

end ProPGrothendieck.ProSigmaSurfaceGroups
