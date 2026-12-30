import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem tr_self (a : F) : a ∈ Cyc a := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem mal_bot_of_markSys (hp : p ≠ 2) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F) (hM : MarkSys p α β x) :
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
  obtain ⟨e, he⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM c c' f 1 _ hd (tr_self _) h2
  refine ⟨e, ?_⟩
  rw [sup_bot_eq]
  have := (Cyc (x c)).inv_mem he
  simpa using this

theorem tr_one (f : F) (h : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → f ∈ N) : f = 1 := by
  by_contra h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := f)) (fun h => h1 (Set.mem_singleton_iff.1 h).symm)
  exact hN (h N.toSubgroup N.isOpen inferInstance) rfl

theorem tr_key {a a' b b' : F} {φ : F ≃* F} {t t1 t2 : F} (h1 : Cyc a' = Cyc (t1 * a * t1⁻¹))
    (h2 : Cyc b' = Cyc (t2 * b * t2⁻¹)) (h : ∀ v : F, v ∈ Cyc a' ↔ φ v ∈ Cyc (t * b' * t⁻¹)) :
    ∃ T : F, ∀ v : F, v ∈ Cyc a ↔ φ v ∈ Cyc (T * b * T⁻¹) := by
  refine ⟨(φ t1)⁻¹ * t * t2, fun v => ?_⟩
  have e1 : v ∈ Cyc a ↔ t1 * v * t1⁻¹ ∈ Cyc a' := by
    rw [h1, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, show t1⁻¹ * (t1 * v * t1⁻¹) * t1 = v by group]
  rw [e1, h, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, h2, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, map_mul, map_mul,
    map_inv]
  constructor <;> intro k <;> convert k using 1 <;> group

theorem tr_keep {n : ℕ} {y x x' : Fin n → F} {φ : F ≃* F} (h : ProPCurveIsomorphisms.PreservesCuspClasses y y φ)
    (h1 : ∀ c : Fin n, ∃ t : F, Cyc (y c) = Cyc (t * x c * t⁻¹))
    (h2 : ∀ c : Fin n, ∃ t : F, Cyc (y c) = Cyc (t * x' c * t⁻¹)) : ProPCurveIsomorphisms.PreservesCuspClasses x x' φ := by
  refine ⟨fun c => ?_, fun c' => ?_⟩
  · obtain ⟨c', t, ht⟩ := h.1 c
    obtain ⟨t1, e1⟩ := h1 c
    obtain ⟨t2, e2⟩ := h2 c'
    exact ⟨c', tr_key e1 e2 ht⟩
  · obtain ⟨c, t, ht⟩ := h.2 c'
    obtain ⟨t1, e1⟩ := h1 c
    obtain ⟨t2, e2⟩ := h2 c'
    exact ⟨c, tr_key e1 e2 ht⟩

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
