import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestSurfaceQuotient
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaSurfaceGroups

noncomputable section

namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)

theorem b1_of_atEveryPrime (r : ProSigmaQuotientTowers) : B1AtEveryPrime := by
  intro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hm hC hS hc hs hk _
  have H : CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧
      ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P :=
    have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
    (r K Ω L C hC P Q h hc hs hk).1
  refine ⟨H.1, H.2.1, ⟨hp, hm, hS, H.2.2⟩, fun {_ _} => ⟨(r K Ω L C hC P Q h hc hs hk).2.1, fun hι T e hT => ?_⟩⟩
  obtain ⟨⟨n, hn⟩, -⟩ := geometricGroup_comparison p K Ω L C hC
  obtain ⟨hf, hu⟩ := (r K Ω L C hC P Q h hc hs hk).2.2 T e hT
  have hg : ∀ m, IsFunctionFieldOfGenus (algebraicClosure K Ω) (fx (algebraicClosure K Ω) T.af ⊤) m ↔ m = n := by
    let φ := ((IntermediateField.equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (IntermediateField.equivOfEq hf)).symm
    exact (genusBasicProperties_holds _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes
  have key := b1_gen hC hm hι hn (show proPSurfacePresentation P a b from hS.2) hc hs
  exact ⟨fun H => le_antisymm ((key (hu.1 H.2)).1 ((hg g).1 H.1)) (hu.1 H.2),
    fun H => ⟨(hg g).2 ((key H.ge).2 H.le), hu.2 H.ge⟩⟩

end ProPGrothendieck.ProSigmaSurfaceGroups
