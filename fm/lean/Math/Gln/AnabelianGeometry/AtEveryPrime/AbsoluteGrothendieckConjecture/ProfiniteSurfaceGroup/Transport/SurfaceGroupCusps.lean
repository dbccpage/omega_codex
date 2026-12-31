import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.SurfaceGroupCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem mal_bot_of_markSys_atEveryPrime (hp : 2 ≤ p) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F) (hM : MarkSys p α β x) :
    Mal (⊥ : Subgroup F) x := by
  have hne : ∀ c : Fin n, x c ≠ 1 := fun c => by
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hM c 0
    simpa using this
  refine ⟨fun c hc => hne c ((Subgroup.mem_bot).1 hc), fun c c' f hf => ?_⟩
  have hd : f * x c * f⁻¹ ≠ 1 := fun h => hne c (by
    have : x c = f⁻¹ * (f * x c * f⁻¹) * f := by group
    rw [this, h]; group)
  have h2 : f * x c * f⁻¹ ∈ Cyc (1 * x c' * 1⁻¹) := by
    have := hf (x c) (tr_self _)
    rw [sup_bot_eq] at this
    simpa using this
  obtain ⟨e, he⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p hp hP hM c c' f 1 _ hd (tr_self _) h2
  refine ⟨e, ?_⟩
  rw [sup_bot_eq]
  have := (Cyc (x c)).inv_mem he
  simpa using this

end

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
