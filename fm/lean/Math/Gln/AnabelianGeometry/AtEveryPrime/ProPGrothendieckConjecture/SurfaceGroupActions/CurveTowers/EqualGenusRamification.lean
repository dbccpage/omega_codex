import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section

namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res MulAction
variable {k L Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q] [CompactSpace Q]

theorem curveTower_CM_atEveryPrime : FX → CyclicStabilizersFixedPointCount → EqualGenusEqualRamificationAtEveryPrime := by
  intro hF hG p _ k Q _ _ _ _ _ _ _ _ _ _ _ k₀ L _ _ _ _ _ T af h hi hg
  let := placeAction₂ af h.1
  let := placeAction₂ T.af T.lin.1
  have hP : equalStabiliserCountsAllLevels Q (Place k L) (Place k₀ T.KK) := fun O => by
    have ho : ∀ U : Subgroup (Q ⧸ O.toSubgroup), IsOpen (U.comap (QuotientGroup.mk' O.toSubgroup) : Set Q) := fun U =>
      Subgroup.isOpen_mono (QuotientGroup.le_comap_mk' _ U) O.isOpen
    choose g e using fun U => ((towerGaloisCorrespondence_holds k₀ Q T).2.1 _ (ho U)).1
    obtain ⟨Y, _, r, a1, a2, a3, a4⟩ := stabiliser_counts_of_level_genus hF af h hi _ O.isOpen g fun U => hg ⟨_, ho U⟩ _ (e U)
    obtain ⟨Y', _, r', b1, b2, b3, b4⟩ := stabiliser_counts_of_level_genus hF T.af T.lin T.inj _ O.isOpen g e
    exact ⟨Y, Y', _, _, r, r', a1, b1, a3, b3, hG _ _ _ _ _ a2 b2 a3 b3 fun U => Nat.add_left_cancel ((a4 U).symm.trans (b4 U))⟩
  have h1 : ∀ S₀, IsRamifiedOnlyOver (k := k₀) T.af S₀ → ∃ S, S.card = S₀.card ∧ IsRamifiedOnlyOver (k := k) af S := fun S₀ hS => by
    simpa only [rm_iff_place_action af h.1] using exists_meetsNonfreeOrbits_card_eq hP S₀ ((rm_iff_place_action _ T.lin.1 _).1 hS)
  obtain ⟨S₀, hS₀⟩ := T.ram
  obtain ⟨S, -, hS⟩ := h1 S₀ hS₀
  have c1 := fun x => setOf_mv_eq_stabilizer af h.1 x ▸ isClosed_setOf_mv af h x
  have c2 := fun x => setOf_mv_eq_stabilizer T.af T.lin.1 x ▸ isClosed_setOf_mv T.af T.lin x
  refine ⟨h1, Set.ext fun H => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, e⟩ := exists_stabilizer_eq_of_meetsNonfreeOrbits hP c1 c2 S₀ ((rm_iff_place_action _ T.lin.1 _).1 hS₀) x
    exact ⟨y, by rw [setOf_mv_eq_stabilizer af h.1, setOf_mv_eq_stabilizer T.af T.lin.1, e]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, e⟩ := exists_stabilizer_eq_of_meetsNonfreeOrbits (equalStabiliserCountsAllLevels_symm hP) c2 c1 S ((rm_iff_place_action _ h.1 _).1 hS) x
    exact ⟨y, by rw [setOf_mv_eq_stabilizer af h.1, setOf_mv_eq_stabilizer T.af T.lin.1, e]⟩

end ProPGrothendieck.TowerLevels₃
