import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.OpenImageReduction

noncomputable section

namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck Subgroup ProPGrothendieck.ProSigmaFreeGroups
variable {P : Set ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

theorem sfAtEveryPrime : ProSigmaFreeSchreierAtEveryPrime := by
  intro p _ P Q _ _ _ _ _ _ ⟨hp2, hp, hP⟩ V hV
  refine ⟨⟨hp2, hp, fun U q hq hd => (finiteIndex_normalCore_primes_mem hP (V := U.toSubgroup.map V.subtype) (hV.isOpenMap_subtype_val _ U.isOpen)).2 q hq
    ((hd.trans (by rw [index_map_subtype]; exact dvd_mul_right ..)).trans (index_dvd_of_le (normalCore_le _)))⟩, fun r a ⟨hr, hS⟩ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, x, -, hπ, -, h0, -⟩ := CurveGroupType.existsGraphMovingExtension_holds_atEveryPrime p hp2 0 (m + 2) (by omega) (by omega)
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have H := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr _ 0 (m + 2) α β x (by omega) h0
  rw [show 2 * 0 + (m + 2) - 1 = m + 1 by omega] at H
  obtain ⟨e, he⟩ := H
  obtain ⟨c, rc, rs, ca, -⟩ := exists_map_from_free_profinite_group (freeProP_univ_of_freeAll he) hS hP
  have hU : IsOpen (V.comap c : Set π.ker) := hV.preimage rc
  obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p _ _ hU).1
  have H := (ProfiniteSurfaceGroupLocal.rankStatement_holds p _ m e _ F _ he hU hq).2
  have X := existsUnique_extension_from_freeGroup_comap (freeProP_univ_of_freeAll he) (fun _ _ _ _ => trivial) hU (Multiplicative (ZMod p)) fun _ _ _ => trivial
  rw [V.index_comap_of_surjective rs, Nat.card_eq_of_bijective (fun χ => χ.1.comp ((FreeGroup.lift e).subgroupComap _))
    ((Function.bijective_iff_existsUnique _).2 fun τ => by
      obtain ⟨t, k, u⟩ := X τ
      exact ⟨⟨t, k.1⟩, k.2, fun y l => Subtype.ext (u _ ⟨y.2, l⟩)⟩), comap_comap,
    show c.comp (FreeGroup.lift e) = FreeGroup.lift a from FreeGroup.ext_hom _ _ fun i => by simp [← ca]] at H
  obtain ⟨ι, ⟨B⟩⟩ := IsFreeGroup.nonempty_basis (G := V.comap (FreeGroup.lift a))
  rw [← Nat.card_congr B.lift] at H
  have h1 := (Fact.out : p.Prime).one_lt
  have : Finite (ι → Multiplicative (ZMod p)) := Nat.finite_of_card_ne_zero (H ▸ pow_ne_zero _ (by omega))
  have : Finite ι := by
    classical
    exact .of_injective (fun i : ι => (Pi.mulSingle i (.ofAdd 1) : ι → Multiplicative (ZMod p))) fun i j k => by
      by_contra n
      simpa [n] using congrFun k i
  rw [Nat.card_fun, show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p] at H
  let B' := B.reindex (Finite.equivFinOfCardEq (Nat.pow_right_injective h1 H))
  refine ⟨fun i => (FreeGroup.lift a).subgroupComap V (B' i), Nat.succ_le_succ (Nat.mul_pos
    (Nat.pos_of_ne_zero (finiteIndex_normalCore_primes_mem hP hV).1.index_ne_zero) (by omega)), fun G _ _ hG γ => ?_⟩
  exact (existsUnique_congr fun t => and_congr_right' B'.lift.symm_apply_eq.symm).1 (existsUnique_extension_from_freeGroup_comap hS hP hV G hG (B'.lift γ))

end ProPGrothendieck.OpenImageReduction
