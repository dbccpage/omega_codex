import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.AdditiveMaps.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.FunctionFieldOfCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.NormalCore

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts
private theorem gaussValuation_lev {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} (hp : p ≠ 2) {N : ℕ} {χ : X.Au → ZMod N} (hχ : A.IsHomExtendedByZero (pure 0) χ) {o} (om : o ∈ A.J) (o1 : χ o = 1) (d : ℕ) (hd : d ∣ N) :
    ∃ B, A.IsCoveringWithSameCusps B ∧ B.J.relIndex A.J = d ∧ ∀ s, s ∈ B.J ↔ s ∈ A.J ∧ ZMod.castHom hd (ZMod d) (χ s) = 0 := by
  have hc := s5_cm (ZMod.castHom hd (ZMod d)).toAddMonoidHom hχ
  obtain ⟨-, -, c1, c2⟩ := additiveMap_pure_zero_iff.1 hc
  obtain ⟨B, lB, eB⟩ := exists_level_group_eq_of_op (A := A) (H := (monoidHomOfAdditiveMap hc.1).ker.map A.J.subtype) hp ⟨Subgroup.map_subtype_le _, s5_gm (s5_gi (curveGroup_mem_near_one A) c1) fun s k => ⟨⟨s, k.1⟩, k.2, rfl⟩, fun V v n s m e => ⟨⟨s, m⟩, c2 V v n s m e, rfl⟩⟩
  refine ⟨B, lB, ?_, fun s => ?_⟩
  · have su : Function.Surjective (monoidHomOfAdditiveMap hc.1) := fun z => by
      obtain ⟨c, e⟩ := ZMod.intCast_surjective z.toAdd
      exact ⟨⟨o, om⟩ ^ c, (additiveMap_zpow hc om c).trans (.trans (by simp [o1, ZMod.cast_one hd]) e)⟩
    rw [eB, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective A.J.subtype_injective, Subgroup.index_ker, MonoidHom.range_eq_top.2 su, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rw [eB]
    refine ⟨?_, fun a => ⟨⟨s, a.1⟩, a.2, rfl⟩⟩
    rintro ⟨t, a, rfl⟩
    exact ⟨t.2, a⟩
theorem exists_covering_of_character_ker : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (W : CurveWithCusps X) m (χ : X.Au → ZMod (p ^ m * p)) o, p ≠ 2 → W.IsHomExtendedByZero (pure 0) χ → o ∈ W.J → χ o = 1 → ∃ (B : CurveWithCusps X) (C : IntermediateField (Qb p) X.Ω), (restrictScalarsToAutOnGe C).range = B.J ∧ B.J = X.PointwiseFixingSubgroup C ∧ Cv C ∅ ∧
    (∀ s, s ∈ B.J ↔ s ∈ W.J ∧ χ s = 0) ∧ ∀ u, restrictScalarsToAutOnGe C u ∈ CurvesOverTowers.K.ProPQuotientKernel₂ W → u ∈ MaxProPUnramifiedKernel C ∅ p := by
  intro p _ X W m χ o hp hm om o1
  obtain ⟨B, l, i, e⟩ := gaussValuation_lev hp hm om o1 _ dvd_rfl
  obtain ⟨C, a, b, c, -, d⟩ := CurvesOverTowers.K.exists_functionField_maxProPUnramifiedKernel hp B
  simp only [ZMod.castHom_self, RingHom.id_apply] at e
  refine ⟨B, C, a, b, ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, Set.finite_empty⟩, e, fun u k => (show MaxProPUnramifiedKernel C (diC C B) p ≤ MaxProPUnramifiedKernel C ∅ p from sInf_le_sInf fun U w => ⟨w.1, w.2.1, w.2.2.1, fun V v _ => w.2.2.2 V v id⟩) ((d u).1 ((CurvesOverTowers.K.Kp_eq_of_relIndex_eq_pow hp l ⟨fun s t g => (e _).2 ⟨(g * s * g⁻¹).2, ?_⟩⟩ (a := m + 1) i).ge k))⟩
  have := hm.1 _ (g * s * g⁻¹).2 _ g.2
  rw [show (g * s * g⁻¹).1 * g = g * s by simp, hm.1 _ g.2 _ s.2, show χ s = 0 from ((e _).1 t).2] at this
  simpa using this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
