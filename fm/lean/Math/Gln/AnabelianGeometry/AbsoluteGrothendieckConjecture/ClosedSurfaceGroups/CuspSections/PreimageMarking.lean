import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} {x : Fin n → F}

theorem rad_normal₂ (x : Fin n → F) : (Rad x).Normal := Subgroup.is_normal_topologicalClosure _

theorem isClosed_rad₂ (x : Fin n → F) : IsClosed (Rad x : Set F) := Subgroup.isClosed_topologicalClosure _

theorem conj_cusp_mem_rad (x : Fin n → F) (c : Fin n) (t : F) : t * x c * t⁻¹ ∈ Rad x :=
  (rad_normal₂ x).conj_mem _ (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨c, rfl⟩)) t

theorem cyc_le_of_isClosed {S : Subgroup F} (hS : IsClosed (S : Set F)) {y : F} (hy : y ∈ S) : Cyc y ≤ S :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hy) hS

theorem y_rad {W : Subgroup F} {m : ℕ} {y : Fin m → W} (hC : CuspsOf x W y) (f : Fin m) :
    (y f : F) ∈ Rad x := by
  obtain ⟨c, t, h⟩ := hC.1 f
  have h1 : (y f : F) ∈ Cyc (t * x c * t⁻¹) ⊓ W := h ▸ CuspGroups₂.grp_self (y f : F)
  exact cyc_le_of_isClosed (isClosed_rad₂ x) (conj_cusp_mem_rad x c t) h1.1

theorem rad_le_of_conj_cusps_mem {W : Subgroup F} {m : ℕ} {y : Fin m → W} (hC : CuspsOf x W y) (hW : Rad x ≤ W)
    {S : Subgroup F} (hS : IsClosed (S : Set F)) (hy : ∀ v ∈ W, ∀ f, v * y f * v⁻¹ ∈ S) : Rad x ≤ S := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le S).2 fun z hz => ?_) hS
  obtain ⟨_, ⟨c, rfl⟩, hz⟩ := Group.mem_conjugatesOfSet_iff.1 hz
  obtain ⟨t, rfl⟩ := isConj_iff.1 hz
  obtain ⟨e, v, hv, h⟩ := hC.2 c t
  have h1 : t * x c * t⁻¹ ∈ Cyc (v * y e * v⁻¹) := h ▸ ⟨CuspGroups₂.grp_self _, hW (conj_cusp_mem_rad x c t)⟩
  exact cyc_le_of_isClosed hS (hy v hv e) h1
end

section
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group E] [TopologicalSpace E] [T2Space E]

theorem surfSys_image_of_markSys {V : Subgroup E} (q : G →* V) (hq : Continuous q) (hs : Function.Surjective q) {g n : ℕ}
    {α β : Fin g → G} {y : Fin n → G} (hM : MarkSys p α β y) (hy : ∀ f, q (y f) = 1)
    (hk : ∀ z, q z = 1 → z ∈ Rad y) (hg : 2 ≤ g) : SurfSys p V g (fun i => q (α i)) (fun i => q (β i)) := by
  have hone : ∀ (P : Type) [Group P] (a b : Fin g → P), rel a b (fun _ : Fin n => (1 : P)) =
      (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod := by
    intro P _ a b
    simp [rel]
  refine ⟨hg, ?_, fun P _ _ hP a b hab => ?_⟩
  · have h := EquivariantQuotient.quo_rel_map q α β y
    rw [hM.2.2.1, map_one, funext hy, hone] at h
    exact h.symm
  · obtain ⟨t, ⟨ht, ha, hb, hx⟩, hu⟩ := hM.2.2.2 P hP a b (fun _ => 1) ((hone P a b).trans hab)
    have hker : Rad y ≤ t.ker := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
        (ht.isClosed_fiber 1)
      rintro _ ⟨c, rfl⟩
      exact hx c
    let t' : V →* P := q.liftOfSurjective hs ⟨t, fun z hz => hker (hk z hz)⟩
    have ht' : ∀ z, t' (q z) = t z := fun z => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
    refine ⟨t', ⟨fun s => ?_, fun i => (ht' _).trans (ha i), fun i => (ht' _).trans (hb i)⟩, ?_⟩
    · refine (hq.isClosedMap.isQuotientMap hq hs).isOpen_preimage.1 ?_
      have : q ⁻¹' (t' ⁻¹' s) = t ⁻¹' s := by
        ext z
        simp [ht']
      rw [this]
      exact ht s
    · rintro t1 ⟨h1, h2, h3⟩
      have h4 := hu (t1.comp q) ⟨h1.comp_continuous hq, h2, h3, fun c => by simp [hy]⟩
      ext z
      obtain ⟨z, rfl⟩ := hs z
      rw [ht', ← h4]
      rfl
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem freeSys_of_freeSys_top {V : Subgroup F} {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} (hb : FreeSys p ⊤ R b) :
    FreeSys p V R fun i => (b i : V) := by
  intro P _ _ hP a
  obtain ⟨t, ⟨h1, h2⟩, hu⟩ := hb P hP a
  have hc : Continuous (Subgroup.topEquiv (G := V)).symm := continuous_id.subtype_mk _
  refine ⟨t.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom, ⟨h1.comp_continuous hc, h2⟩, ?_⟩
  rintro t1 ⟨h3, h4⟩
  rw [← hu (t1.comp (⊤ : Subgroup V).subtype) ⟨h3.comp_continuous continuous_subtype_val, h4⟩]
  rfl

theorem finrank_HC_add_one_of_markSys {V : Subgroup F} (hV : IsOpen (V : Set F)) {g n : ℕ} {α β : Fin g → V} {y : Fin n → V}
    (hM : MarkSys p α β y) : Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) + 1 = 2 * g + n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  rw [RankFormulas.finrank_hc_eq_of_freeSys p V hV _ (freeSys_of_freeSys_top (WeightOneMultiplicity₂.iso0_free p hM))]
  omega

theorem card_cusps_eq_index_mul (hp : p ≠ 2) (hP : ProP p F) {g0 n0 : ℕ} {α0 β0 : Fin g0 → F} {x : Fin n0 → F}
    (hM0 : MarkSys p α0 β0 x) {W : Subgroup F} (hW : IsOpen (W : Set F)) (hR : Rad x ≤ W) {g n : ℕ}
    {α β : Fin g → W} {y : Fin n → W} (hM : MarkSys p α β y) (hC : CuspsOf x W y) : n = W.index * n0 := by
  obtain ⟨o, mal⟩ := CappedGroupWeights.cusps_malnormal_openSubgroup p hp hP W hW α β y hM
  obtain ⟨h1, -, h3⟩ := cuspDifferenceLowersWeight_holds₂ p hp F g0 n0 α0 β0 x hP hM0
  have hinf : ∀ c t, Cyc (t * x c * t⁻¹) ⊓ W = Cyc (t * x c * t⁻¹) := fun c t =>
    inf_eq_left.2 ((cyc_le_of_isClosed (isClosed_rad₂ x) (conj_cusp_mem_rad x c t)).trans hR)
  rw [← Subgroup.relIndex_top_right]
  refine CappedGroupWeights.card_cusp_classes_eq_relIndex_mul x (fun e => (y e : F)) ?_ ?_ o (fun c => (h1 c).1) ?_ le_top
    (fun e e' s z _ => h3 e e' s z) (fun e e' s z hs hz h1 h2 => (mal e e' s z hs hz h1 h2).1)
  · intro e
    obtain ⟨c, t, ht⟩ := hC.1 e
    exact ⟨c, t, trivial, by rw [ht, hinf]⟩
  · intro c t _
    obtain ⟨e, u, hu, he⟩ := hC.2 c t
    exact ⟨e, u, hu, by rw [← he, hinf]⟩
  · intro e
    exact cyc_le_of_isClosed (W.isClosed_of_isOpen hW) (y e).2
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
