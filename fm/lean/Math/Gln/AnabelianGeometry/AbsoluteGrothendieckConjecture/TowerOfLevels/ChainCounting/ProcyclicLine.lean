import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreenessCriterion

namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]

theorem self_Cyc (c : F) : c ∈ Cyc c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)

theorem chainCount_Cyc_ne {n c : F} (hn : n ≠ 1) (h : n ∈ Cyc c) : c ≠ 1 := by
  rintro rfl
  have h1 : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  exact hn (Subgroup.mem_bot.mp (h1 h))

theorem chainCount_norm [TotallyDisconnectedSpace F] (hgi : DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hS : DeterminantFactorization.IsProPSurfaceGroup₂ p F) (N : Subgroup F) (c : F)
    (hN : N ≤ Cyc c) (h1 : N ≠ ⊥) :
    ∃ c0 : F, N ≤ Cyc c0 ∧ ∀ v : F, (∀ n ∈ N, v * n * v⁻¹ ∈ N ∧ v⁻¹ * n * v ∈ N) → v ∈ Cyc c0 := by
  obtain ⟨n, hnN, hn⟩ : ∃ n ∈ N, n ≠ 1 := by
    by_contra h
    exact h1 ((Subgroup.eq_bot_iff_forall N).mpr fun x hx => by_contra fun hx1 => h ⟨x, hx, hx1⟩)
  obtain ⟨-, c0, hC, -, hmax⟩ := hgi F hS n hn
  have hN0 : N ≤ Cyc c0 := hN.trans (hmax c (hN hnN))
  refine ⟨c0, hN0, fun v hv => ?_⟩
  have key : ∀ u : F, u * n * u⁻¹ ∈ N → ∀ w ∈ Cyc c0, u⁻¹ * w * u ∈ Cyc c0 := by
    intro u hu w hw
    have hne : u * n * u⁻¹ ≠ 1 := fun h => hn (by
      have : n = u⁻¹ * (u * n * u⁻¹) * u := by group
      rw [this, h]; group)
    obtain ⟨-, c1, hC1, -, hmax1⟩ := hgi F hS _ hne
    have h2 : w ∈ Subgroup.centralizer {u * n * u⁻¹} := by rw [hC1]; exact hmax1 c0 (hN0 hu) hw
    rw [← hC]
    rw [Subgroup.mem_centralizer_iff] at h2 ⊢
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    have h3 := h2 _ rfl
    calc n * (u⁻¹ * w * u) = u⁻¹ * (u * n * u⁻¹ * w) * u := by group
      _ = u⁻¹ * (w * (u * n * u⁻¹)) * u := by rw [h3]
      _ = u⁻¹ * w * u * n := by group
  have hc0 : c0 ≠ 1 := chainCount_Cyc_ne hn (hN0 hnN)
  obtain ⟨-, c2, -, hNo, hmax2⟩ := hgi F hS c0 hc0
  have hv2 : v ∈ Cyc c2 := by
    rw [← hNo, Subgroup.mem_normalizer_iff]
    intro w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have := key v⁻¹ (by simpa using (hv n hnN).2) w hw
      simpa using this
    · have := key v (hv n hnN).1 _ hw
      have e : v⁻¹ * (v * w * v⁻¹) * v = w := by group
      rwa [e] at this
  have hle : Cyc c0 ≤ Cyc c2 := by rw [← hNo]; exact Subgroup.le_normalizer
  exact hmax c2 (hle (hN0 hnN)) hv2

theorem chainCount_line {h : ℕ} (V : Subgroup F) (hV : IsOpen (V : Set F)) (ab : F → Fin h → ℤ_[p])
    (hab : ∀ i, IsHom p V fun y => ab y i) (c : F) :
    ∃ β : Fin h → ℤ_[p], ∀ u ∈ V, u ∈ Cyc c → ∃ t : ℤ_[p], ab u = t • β := by
  let H : AddSubgroup ℤ :=
    { carrier := {k | c ^ k ∈ V}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa [_root_.zpow_add] using V.mul_mem ha hb
      neg_mem' := fun {a} ha => by simpa using V.inv_mem ha }
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  have hdV : c ^ d ∈ V := by
    have : d ∈ H := by rw [hd]; exact AddSubgroup.subset_closure rfl
    exact this
  let f : V →* Multiplicative (Fin h → ℤ_[p]) := MonoidHom.mk' (fun v => Multiplicative.ofAdd (ab v))
    fun a b => by
      rw [← ofAdd_add]; congr 1; funext i
      exact (hab i).2 _ a.2 _ b.2
  refine ⟨ab (c ^ d), fun u hu huc => ?_⟩
  let R : Set (Fin h → ℤ_[p]) := Set.range fun t : ℤ_[p] => t • ab (c ^ d)
  have hR : IsClosed R := (isCompact_range (by fun_prop)).isClosed
  have hcont : ContinuousOn ab V := continuousOn_pi.mpr fun i => (hab i).1
  have hcl : IsClosed ((V : Set F) ∩ ab ⁻¹' R) :=
    hcont.preimage_isClosed_of_isClosed (Subgroup.isClosed_of_isOpen _ hV) hR
  have hsub : (V : Set F) ∩ (Subgroup.zpowers c : Set F) ⊆ (V : Set F) ∩ ab ⁻¹' R := by
    rintro w ⟨hw, k, rfl⟩
    refine ⟨hw, ?_⟩
    have hk : k ∈ H := hw
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨j, rfl⟩ := hk
    have e := map_zpow f ⟨c ^ d, hdV⟩ j
    refine ⟨(j : ℤ_[p]), ?_⟩
    have e2 : ab ((c ^ d) ^ j) = j • ab (c ^ d) := congrArg Multiplicative.toAdd e
    simp only [smul_eq_mul]
    rw [mul_comm, _root_.zpow_mul, e2, Int.cast_smul_eq_zsmul]
  have hu2 : u ∈ closure ((V : Set F) ∩ (Subgroup.zpowers c : Set F)) := hV.inter_closure ⟨hu, huc⟩
  obtain ⟨-, t, ht⟩ := hcl.closure_subset_iff.mpr hsub hu2
  exact ⟨t, ht.symm⟩
end

end
end AbsoluteGrothendieck.W77.ChainCounting
