import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.PeriodicPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.GroupProperties
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.OnePointLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ConjugationAutomorphism

noncomputable section
namespace PadicSections
namespace G
namespace TowerRestrictionLift
open B FrattiniFrame MultiplicityOne₂

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem alpha {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph) :
    ∃ α : MulAut (towerGaloisGroup₂ k L A l S), Continuous α ∧ ∀ g g', twIsConj ph g g' ↔ g' = α g := by
  obtain ⟨α, hc, -, hs⟩ := twistedFrobeniusConjBicontinuous_holds k L A l S Q ph hph
  refine ⟨α, hc, fun g g' => ⟨fun h => ?_, fun h => h ▸ hs g⟩⟩
  apply AlgEquiv.ext
  intro x
  rw [h x, hs g x]

theorem lift {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (ph' : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ a : L, ph' (algebraMap L _ a) = ph (algebraMap L _ a)) :
    ∃ δ : towerGaloisGroup₂ k L A l S, ph' = ph.trans δ.toRingEquiv := by
  refine ⟨AlgEquiv.ofRingEquiv (f := ph.symm.trans ph') fun a => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hph.2.2.1 a
    show ph' (ph.symm (algebraMap L _ a)) = algebraMap L _ a
    rw [hb, h b, ← hb, RingEquiv.apply_symm_apply]
  · refine RingEquiv.ext fun x => ?_
    show ph' x = ph' (ph.symm (ph x))
    rw [RingEquiv.symm_apply_apply]

theorem resT (hR : TowerRestriction.TowerRestrictionHypotheses k L A l) (S₁ : Set (HPlace k L)) (hsub : S ⊆ S₁) :
    ∃ r : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S, Continuous r ∧ Function.Surjective r ∧
      ∀ σ₁ σ, IsRes l σ₁ σ ↔ σ = r σ₁ := by
  obtain ⟨f, hf, hc, hs⟩ := RestrictionExistence₂.resEx_holds k L A l S S₁ hR hsub
  refine ⟨f, hc, hs, fun σ₁ σ => ⟨fun h => OnePointDatumRestriction.res_unique (RestrictionExistence₂.unramifiedTower_le_of_subset l hsub) h (hf σ₁),
    fun h => h ▸ hf σ₁⟩⟩

end TowerRestrictionLift

theorem TowerRestrictionLift.twB : MultiplicityOne₂.TowerBasicProperties := by
  intro l hl C S hS
  refine ⟨TowerGroupProL.fg hl C hS, TowerGroupProL.isOpen_frattini_tower hl C hS, TowerGroupProL.inf hl C S,
    fun S₁ hsub => TowerRestrictionLift.resT ⟨C.hyp.1, C.hyp.2.2.2.2.1, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2, hl,
      C.hyp.2.2.2.1⟩ S₁ hsub,
    fun Q ph hph => ⟨TowerRestrictionLift.alpha hph, TowerPeriodicPlaces.per C.hyp.1 C.hyp.2.2.2.2.1 hph,
      fun ph' h => TowerRestrictionLift.lift hph ph' h⟩⟩

end G
end PadicSections
