import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

theorem commute_of_mem_cyc_of_commute {x y b : G} (hxy : x * y = y * x) (hb : b ∈ Cyc x) : b * y = y * b := by
  have hC : IsClosed ((Subgroup.centralizer ({y} : Set G) : Subgroup G) : Set G) := by
    have : ((Subgroup.centralizer ({y} : Set G) : Subgroup G) : Set G) = {g | y * g = g * y} := by
      ext g; simp [Subgroup.mem_centralizer_iff]
    rw [this]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hx : x ∈ Subgroup.centralizer ({y} : Set G) := by
    simp [Subgroup.mem_centralizer_iff, hxy]
  have h := cyc_le_of_isClosed₂ hC hx hb
  exact (Subgroup.mem_centralizer_iff.1 h y rfl).symm

theorem isClosed_setOf_mem_cyc (z : G) : IsClosed {y : G | z ∈ Cyc y} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨N, hNo, -, hN⟩ := exists_open_normal_not_mem_closure (x := y) (y := z) hy
  have ho := isOpen_closure_singleton_union N hNo y
  refine ⟨_, fun y' hy' hz => hN ?_, ho, Subgroup.subset_closure (Or.inl rfl)⟩
  exact cyc_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ ho) hy' hz

theorem isProcyclicSubgroup_of_cyc_chain (B : Subgroup G) (hB : IsClosed (B : Set G))
    (h : ∀ x ∈ B, ∀ y ∈ B, x ∈ Cyc y ∨ y ∈ Cyc x) : IsProcyclicSubgroup B := by
  have : Nonempty B := ⟨1⟩
  have hcl : ∀ z : B, IsClosed ((B : Set G) ∩ {y : G | (z : G) ∈ Cyc y}) :=
    fun z => hB.inter (isClosed_setOf_mem_cyc _)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun z : B => (B : Set G) ∩ {y : G | (z : G) ∈ Cyc y})
    (fun x z => by
      rcases h x x.2 z z.2 with h' | h'
      · exact ⟨z, fun w hw => ⟨hw.1, cyc_le_cyc_iff_mem₂.2 hw.2 h'⟩, fun w hw => hw⟩
      · exact ⟨x, fun w hw => hw, fun w hw => ⟨hw.1, cyc_le_cyc_iff_mem₂.2 hw.2 h'⟩⟩)
    (fun z => ⟨z, z.2, mem_cyc_self₃ _⟩) (fun z => (hcl z).isCompact) hcl
  rw [Set.mem_iInter] at hy
  exact ⟨y, le_antisymm (fun z hz => (hy ⟨z, hz⟩).2) (cyc_le_of_isClosed₂ hB (hy 1).1)⟩

theorem der_normal : (Der G).Normal := Subgroup.is_normal_topologicalClosure _

theorem nonProcyclicMeetsCommutator_holds : NonProcyclicMeetsCommutator l := by
  intro G _ _ _ _ _ _ hP hS B hB hnc hc
  obtain ⟨g, a, b, hS⟩ := hS
  obtain ⟨z, hz⟩ := hc
  have hz' : B ⊓ Der G = Cyc z := hz
  apply hnc
  refine isProcyclicSubgroup_of_cyc_chain B hB fun x hx y hy => mem_cyc_or_mem_cyc_of_comm l hP hS ?_
  by_cases h1 : z = 1
  · have hm : x * y * x⁻¹ * y⁻¹ ∈ B ⊓ Der G :=
      ⟨B.mul_mem (B.mul_mem (B.mul_mem hx hy) (B.inv_mem hx)) (B.inv_mem hy),
        Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩
    rw [hz', h1] at hm
    have h2 := eq_one_of_mem_cyc_one₂ hm
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [h2, one_mul]
  · have hzm : z ∈ B ⊓ Der G := by rw [hz']; exact mem_cyc_self₃ z
    have hcom : ∀ w ∈ B, w * z = z * w := fun w hw => by
      refine comm_of_conjFixesPrimitiveHoms l hP hS (conjFixesPrimitiveHoms_of_conj_mem_cyc l hP hS ?_)
      rw [← hz']
      exact ⟨B.mul_mem (B.mul_mem hw hzm.1) (B.inv_mem hw), der_normal.conj_mem z hzm.2 w⟩
    rcases mem_cyc_or_mem_cyc_of_comm l hP hS (hcom x hx) with hx1 | hx1
    · exact commute_of_mem_cyc_of_commute (hcom y hy).symm hx1
    rcases mem_cyc_or_mem_cyc_of_comm l hP hS (hcom y hy) with hy1 | hy1
    · exact (commute_of_mem_cyc_of_commute (hcom x hx).symm hy1).symm
    exact comm_of_conjFixesPrimitiveHoms l hP hS (conjFixesPrimitiveHoms_of_common_power l hP hS h1 hy1 hx1)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
