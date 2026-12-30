import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section

theorem cm_ker (p : ℕ) [Fact p.Prime] (hFa : FaithfulActionStatement p) {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} {U : Subgroup F} {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1]
    [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1} {KK : Type} [Field KK]
    {ac : F →* RingAut KK} {af : F1 →* RingAut KK} (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n) (hPA : PreAll α β x)
    (hU : IsOpen (U : Set F)) (hUn : U.Normal) (hUp : Up p U q) (hac : ∀ u : U, ac u = af (q u))
    (hinj : ∀ f : F1, af f = 1 → f = 1) (f : F) : ac f = 1 ↔ f ∈ QuotientKernel q := by
  constructor
  · intro hf
    have hs : f ∈ U := hFa F g n α β x U F1 q h1 h3 hPA hU hUn hUp f fun u u' hu => by
      have e : af (q u') = af (q u) := by
        rw [← hac, ← hac, hu, map_mul, map_mul, map_inv, hf, inv_one, one_mul, mul_one]
      have e2 : af (q u' * (q u)⁻¹) = 1 := by rw [map_mul, e, map_inv, mul_inv_cancel]
      exact mul_inv_eq_one.1 (hinj _ e2)
    exact (coe_mem_quotientKernel_iff ⟨f, hs⟩).2 (hinj _ (by rw [← hac]; exact hf))
  · rintro ⟨v, hv, rfl⟩
    show ac (v : F) = 1
    rw [hac, MonoidHom.mem_ker.1 hv, map_one]

structure TowerActionHypotheses (p : ℕ) [Fact p.Prime] (k : Type) [Field k] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {n : ℕ} (x : Fin n → F) (U : Subgroup F) {F1 : Type} [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] (q : U →* F1) {g1 n1 : ℕ} (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1)
    (cb : Fin n1 → Fin n) (tb : Fin n1 → F) {KK : Type} [Field KK] [Algebra k KK] (ac : F →* RingAut KK)
    (af : F1 →* RingAut KK) (O1 : Fin n1 → Place k KK) : Prop where
  hp : p ≠ 2
  hPP : ProP p F1
  hMk : MarkSys p α1 β1 y
  hP1 : HasCuspStabilisers af ⊥ y O1
  hk : ∀ (f : F) (c : k), ac f (algebraMap k KK c) = algebraMap k KK c
  hk1 : ∀ (f : F1) (c : k), af f (algebraMap k KK c) = algebraMap k KK c
  hac : ∀ u : U, ac u = af (q u)
  hq : Function.Surjective q
  hN : ∀ f : F, ac f = 1 ↔ f ∈ QuotientKernel q
  hUn : U.Normal
  hM2 : ∀ (b : Fin n1) (u : U), q u ∈ Cyc (y b) ↔ (u : F) ∈ Cyc (tb b * x (cb b) * (tb b)⁻¹) ⊔ QuotientKernel q
  malnormal_quotientKernel : Mal (QuotientKernel q) x
  hL : ListsCuspDoubleCosets x U cb tb

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {n : ℕ} {x : Fin n → F}
  {U : Subgroup F} {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1} {g1 n1 : ℕ} {α1 β1 : Fin g1 → F1} {y : Fin n1 → F1}
  {cb : Fin n1 → Fin n} {tb : Fin n1 → F} {KK : Type} [Field KK] [Algebra k KK] {ac : F →* RingAut KK}
  {af : F1 →* RingAut KK} {O1 : Fin n1 → Place k KK} (H : TowerActionHypotheses p k x U q α1 β1 y cb tb ac af O1)
include H

theorem normal_Nq : (QuotientKernel q).Normal :=
  ⟨fun a ha g => (H.hN _).1 (by rw [map_mul, map_mul, (H.hN a).2 ha, mul_one, map_inv, mul_inv_cancel])⟩

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [CompactSpace F1] [T2Space F1]
  [TotallyDisconnectedSpace F1] in
theorem movesPlace_subgroup_iff_quotient (u : U) (P P' : Place k KK) : MapsPlaceTo ac (u : F) P P' ↔ MapsPlaceTo af (q u) P P' := by
  unfold MapsPlaceTo; rw [H.hac]

theorem fixes_quotientCuspPlace_iff_mem_procyclic (b : Fin n1) (f : F1) : MapsPlaceTo af f (O1 b) (O1 b) ↔ f ∈ Cyc (y b) :=
  (H.hP1.1 b f).trans (by rw [sup_bot_eq])

theorem quotient_cuspElement_ne_one (b : Fin n1) : y b ≠ 1 := by
  simpa using AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p H.hMk b 0

theorem eq_and_mem_procyclic_of_cuspElement_fixes_translate (b b' : Fin n1) (f1 : F1) (P : Place k KK) (hP : P = cm_mv H.hk1 f1 (O1 b'))
    (hy : MapsPlaceTo af (y b) P P) : b = b' ∧ f1 ∈ Cyc (y b) := by
  subst hP
  rw [cm_conj H.hk1, fixes_quotientCuspPlace_iff_mem_procyclic H] at hy
  have h2 : y b ∈ Cyc (f1 * y b' * f1⁻¹) := (mem_cyc_conj_iff_conj_mem_cyc f1 (y b') (y b)).2 hy
  have h1 : y b ∈ Cyc (1 * y b * 1⁻¹) := by simpa using self_mem_procyclic (y b)
  obtain ⟨hbb, hf⟩ := cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p H.hp H.hPP H.hMk b b' 1 f1 (y b) (quotient_cuspElement_ne_one H b) h1 h2
  exact ⟨hbb, by simpa using hf⟩

theorem eq_and_mem_procyclic_of_moves_quotientCuspPlace {b b' : Fin n1} {f1 : F1} (h : MapsPlaceTo af f1 (O1 b) (O1 b')) : b' = b ∧ f1 ∈ Cyc (y b') :=
  eq_and_mem_procyclic_of_cuspElement_fixes_translate H b' b f1 (O1 b') ((cm_Mv_iff H.hk1 _ _ _).1 h) ((fixes_quotientCuspPlace_iff_mem_procyclic H _ _).2 (self_mem_procyclic _))

theorem eq_quotientCuspPlace_of_stabiliser_procyclic (P : Place k KK) (b : Fin n1) (hS : ∀ f1 : F1, MapsPlaceTo af f1 P P ↔ f1 ∈ Cyc (y b)) : P = O1 b := by
  rcases H.hP1.2 P with ⟨b', f1, h⟩ | h
  · rw [cm_Mv_iff H.hk1] at h
    obtain ⟨rfl, hf⟩ := eq_and_mem_procyclic_of_cuspElement_fixes_translate H b b' f1 P h ((hS _).2 (self_mem_procyclic _))
    rw [h]; exact (cm_st H.hk1 _ _).1 ((fixes_quotientCuspPlace_iff_mem_procyclic H _ _).2 hf)
  · exact absurd (Subgroup.mem_bot.1 (h _ ((hS _).2 (self_mem_procyclic _)))) (quotient_cuspElement_ne_one H b)

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
