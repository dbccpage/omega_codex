import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.ContinuousSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.UniformOpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.GenusZeroConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
noncomputable section

theorem localRestrictionTheorem_holds (l : ℕ) [Fact l.Prime] : LocalRestrictionTheorem l := by
  intro hl E _ _ _ _ _ _ pr α β x ι hP hS hM hG
  have : CompactSpace pr.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hM.1 : IsClosed (pr.ker : Set E)).isCompact
  obtain ⟨s, hsc, hs⟩ := exists_continuous_section_localRestriction l pr ι hl hP hS hM
  let ρ1 : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut pr.ker := MulAut.conjNormal.comp s
  let j : (⊤ : Subgroup (padicInertiaSubgroup l)) →* (⊤ : Subgroup (padicAbsGaloisGroup l)) :=
    ((padicInertiaSubgroup l).subtype.comp (⊤ : Subgroup (padicInertiaSubgroup l)).subtype).codRestrict ⊤ fun _ => Subgroup.mem_top _
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let ρ0 : (⊤ : Subgroup (padicInertiaSubgroup l)) →* MulAut pr.ker := ρ1.comp j
  have hc : Continuous fun q : (⊤ : Subgroup (padicAbsGaloisGroup l)) × pr.ker => ρ1 q.1 q.2 :=
    continuous_induced_rng.2 (((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
      (hsc.comp continuous_fst).inv)
  have hA1 : AbsoluteGrothendieck.PuncturedLineInertia.Act1 l ρ1 ρ0 := ⟨isOpen_univ, hc, fun τ => ⟨fun _ => trivial, fun _ => trivial⟩,
    fun τ σ h => congrArg ρ1 (Subtype.ext h)⟩
  have hA : isJointlyContinuousAction l ⊤ pr.ker ρ0 := hc.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  have hmk : ∀ c : Fin 3, ∃ e : Multiplicative ℤ_[l] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ t : pr.ker, ρ1 σ (x c) =
        t * e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup l) : ℤ_[l]ˣ) : ℤ_[l])) * t⁻¹ := fun c => by
    obtain ⟨u, hu, hu1, h⟩ := conj_marking_eq_padicCyclotomicChar_pow l hM ι c
    exact ⟨u, hu, hu1, fun σ => h _ _ (hs σ)⟩
  have hE : AbsoluteGrothendieck.L0.Ext l ρ1 ρ0 x := ⟨hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2, hmk⟩
  have hFr : IsFreeProP l (⊤ : Subgroup pr.ker) := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.sys_freeP l (m := 2) le_rfl x α β hS
  let s0 : (⊤ : Subgroup (padicInertiaSubgroup l)) →* Gam pr l ι :=
    (((s.prod (⊤ : Subgroup (padicAbsGaloisGroup l)).subtype)).codRestrict _ hs).comp j
  have hs0 : Continuous s0 := ((hsc.prodMk continuous_subtype_val).subtype_mk _).comp hj
  have hG1 : openSubgroupHomologyHodgeTate l ⊤ pr.ker ρ0 := hodgeTate_action_of_extension l hP hFr isOpen_univ ρ0 hA s0 hs0 (fun _ => rfl) (fun _ _ => rfl) hG
  have hH : MarkedGaloisHypotheses l ⊤ pr.ker ρ0 α β x := ⟨⟨hl, isOpen_univ, hP, hFr, hA, hG1⟩, hS, fun c => by
    obtain ⟨u, hu, hu1, h⟩ := hmk c
    exact ⟨u, hu, hu1, fun σ => h (j σ)⟩⟩
  have hN : NoStableNoncuspidalClass l ρ0 x := AbsoluteGrothendieck.PuncturedLineInertia.stableProcyclicClassMem_holds l ⊤ pr.ker ρ0 3 x isOpen_univ hP hA
    (cuspSupportTripod_holds l ⊤ pr.ker ρ0 0 3 α β x hH rfl rfl)
  exact ⟨ρ1, AbsoluteGrothendieck.PuncturedLineInertia.localTheoremGenusZeroSplit_holds l ⊤ ⊤ pr.ker ρ1 ρ0 3 α β x hH hE le_rfl (AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters.ns1_of_noStableNoncuspidalClass l hA1 hN),
    fun σ => ⟨s σ, hs σ, rfl⟩⟩

end
end AbsoluteGrothendieck.ThricePuncturedLine
