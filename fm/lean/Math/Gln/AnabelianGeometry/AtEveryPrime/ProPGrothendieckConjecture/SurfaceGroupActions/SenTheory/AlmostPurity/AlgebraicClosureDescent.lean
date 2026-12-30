import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.AlgebraicClosureDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

open AbsoluteGrothendieck.SenOperatorRankOne.Arch in
theorem gba_holds_atEveryPrime : CyclotomicTowerTraceAlmostSurjectiveAtEveryPrime := by
  intro p hp h2 J N U M hJ hN hM
  have h3 : 2 ≤ p := by have := hp.out.two_le; omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  let i := (padicInertiaSubgroup p).subtype
  have hn : (W.1.1.comap i).Normal := W.2.comap i
  obtain ⟨α, a1, a2, Q, q1, q2, q3⟩ := AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p h3 (Real.logb p M) (Real.logb_pos hp1 hM) (W.1.1.comap i) (J.comap i ⊔ W.1.1.comap i)
    (W.isOpen.preimage continuous_subtype_val) le_sup_right fun g _ h hh => hn.conj_mem h hh g
  rw [Real.rpow_logb (by linarith) hp1.ne' (by linarith)] at a2
  have f1 : ∀ s ∈ ((J.comap i ⊔ W.1.1.comap i) ⊓ cyclotomicCharKer p) ⊓ W.1.1.comap i, s • α = α := fun s hs => a1 s ⟨hs.2, hs.1.2⟩
  have t1 : T1 ((J.comap i ⊔ W.1.1.comap i) ⊓ cyclotomicCharKer p) (W.1.1.comap i) α := ⟨f1, (relativeGroupTrace_eq_finset_sum Q q1 q2 f1).trans q3⟩
  have t2 : T1 (J.comap i) (W.1.1.comap i) α := traceOne_restrict (le_inf le_sup_left fun s hs => (hJ hs).2) (fun s hs => by
    have : s ∈ ((J.comap i ⊔ W.1.1.comap i : Subgroup _) : Set _) := hs.1
    rw [Subgroup.mul_normal] at this
    obtain ⟨j, hj, w, hw, rfl⟩ := this
    exact ⟨j, hj, by simpa using hw⟩) t1
  have f3 : ∀ s ∈ J ⊓ W.1.1, s • α = α := fun s hs => t2.1 ⟨s, (hJ hs.1).1⟩ hs
  have t3 : T1 J W.1.1 α := ⟨f3, (relativeGroupTrace_map i (fun _ h => h) (fun _ _ => Iff.rfl) (fun s hs => ⟨⟨s, (hJ hs).1⟩, hs, by simp [i]⟩) (AddMonoidHom.id _)
    Function.injective_id (fun _ _ => rfl) f3).trans t2.2⟩
  have := finiteIndex_of_traceOne t3
  obtain ⟨x, hx, hx'⟩ := exists_algebraic_T1_norm_le (traceOne_relativeGroupTrace (K := N) (fun s hs => hN ⟨hs.1, hW hs.2⟩) t3)
  exact ⟨x, hx, hx'.trans ((norm_relativeGroupTrace_le α).trans a2)⟩

end ProPGrothendieck.SenTheoryCharts
