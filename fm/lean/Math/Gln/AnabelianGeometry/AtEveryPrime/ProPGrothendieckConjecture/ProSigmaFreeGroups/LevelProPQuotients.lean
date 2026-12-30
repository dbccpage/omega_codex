import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section

namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (FreeAll Up)

theorem aLV_holds_proSigmaFree_atEveryPrime : aLVAtEveryPrime := by
  intro p _ P Q _ _ _ _ _ _ F _ _ _ _ _ _ r ⟨hp2, hp, ⟨a, hr, hS⟩, hP⟩ V q hV hN hq
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, x, -, hπ, -, h0, -⟩ := CurveGroupType.existsGraphMovingExtension_holds_atEveryPrime p hp2 0 (m + 2) (by omega) (by omega)
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have H := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr _ 0 (m + 2) α β x (by omega) h0
  rw [show 2 * 0 + (m + 2) - 1 = m + 1 by omega] at H
  obtain ⟨e, he⟩ := H
  obtain ⟨c, rc, rs, -, ck⟩ := exists_map_from_free_profinite_group (freeProP_univ_of_freeAll he) hS hP
  have hU : IsOpen (V.comap c : Set π.ker) := hV.preimage rc
  have hq' := ProSigmaSurfaceGroups.proP_quotient_comap hp c rc rs ck V hV (hP ⟨⟨V, hV⟩, hN⟩) q hq
  have := Subgroup.quotient_finite_of_isOpen _ hV
  have hi : V.index ≠ 0 := V.index_ne_zero_of_finite
  have H := (ProfiniteSurfaceGroupLocal.rankStatement_holds p _ m e _ F _ he hU hq').1
  rw [V.index_comap_of_surjective rs] at H
  refine ⟨⟨hp2, ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV).2 F q hq).1, Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero hi) (by omega)), H⟩, fun s hs => ?_⟩
  obtain ⟨s, rfl⟩ := rs s
  exact ProfiniteSurfaceGroupLocal.faithfulActionStatement_holds p _ 0 (m + 2) α β x _ F _ (by omega) (by omega) h0 hU inferInstance hq' s fun u u' e => hs _ _ (by
    show c u' = c s * c u * (c s)⁻¹
    rw [e, map_mul, map_mul, map_inv])

end ProPGrothendieck.ProSigmaFreeGroups
