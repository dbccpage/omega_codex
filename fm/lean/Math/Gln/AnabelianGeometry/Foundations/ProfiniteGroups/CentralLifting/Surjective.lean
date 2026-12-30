import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.NilpotentNongenerators

open scoped commutatorElement

namespace PadicSections
namespace G

theorem t2Space_of_totallyDisconnected_group {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [TotallyDisconnectedSpace E] : T2Space E := by
  rw [IsTopologicalGroup.t2Space_iff_one_closed]
  have h := isClosed_connectedComponent (x := (1 : E))
  rwa [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance] at h

theorem range_map_mk_sup_commutator_eq_top {E E' ι : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    (P : QuotientLiftingProblem E E' ι) (F : E →* E') (hF : IsFullLift P F) (N : Subgroup E') [N.Normal]
    (hN : IsOpen (N : Set E')) :
    F.range.map (QuotientGroup.mk' N) ⊔ commutator (E' ⧸ N) = ⊤ := by
  set π := QuotientGroup.mk' N
  set Kb := F.range.map π ⊔ commutator (E' ⧸ N) with hKb
  have hKbn : Kb.Normal := by
    constructor
    intro x hx g
    have : g * x * g⁻¹ = ⁅g, x⁆ * x := by simp [commutatorElement_def, mul_assoc]
    rw [this]
    exact Kb.mul_mem (Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top g) (Subgroup.mem_top x))) hx
  set K := Kb.comap π with hK
  have hKn : K.Normal := Subgroup.Normal.comap hKbn π
  have hNK : N ≤ K := by
    intro x hx
    show π x ∈ Kb
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Kb.one_mem
  have hKo : IsOpen (K : Set E') := Subgroup.isOpen_mono hNK hN
  have hKc : IsClosed (K : Set E') := Subgroup.isClosed_of_isOpen K hKo
  have hRK : ∀ x, F x ∈ K := fun x =>
    Subgroup.mem_sup_left (Subgroup.mem_map_of_mem π (MonoidHom.mem_range.mpr ⟨x, rfl⟩))
  have hcomm : ∀ a b : E', ⁅a, b⁆ ∈ K := by
    intro a b
    show π ⁅a, b⁆ ∈ Kb
    rw [map_commutatorElement]
    exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hga : ClosedLowerCentralSeries P.de' 1 ≤ K := by
    show (⁅ClosedLowerCentralSeries P.de' 0, LfJ P.de'⁆).topologicalClosure ≤ K
    apply Subgroup.topologicalClosure_minimal _ _ hKc
    rw [Subgroup.commutator_le]
    intro a _ b _
    exact hcomm a b
  have hde : P.de' ∈ K := by
    set K1 := K.map (QuotientGroup.mk' (ClosedLowerCentralSeries P.de' 1))
    have hK1o : IsOpen (K1 : Set (E' ⧸ ClosedLowerCentralSeries P.de' 1)) := by
      have := QuotientGroup.isOpenMap_coe (N := ClosedLowerCentralSeries P.de' 1) _ hKo
      simpa [K1] using this
    have hK1c : IsClosed (K1 : Set (E' ⧸ ClosedLowerCentralSeries P.de' 1)) := Subgroup.isClosed_of_isOpen K1 hK1o
    have h2 := hF.2.2.2.2
    simp only [LfZ, MonoidHom.comp_apply] at h2
    have hsub : closure (Subgroup.zpowers (QuotientGroup.mk' (ClosedLowerCentralSeries P.de' 1) (F P.de)) :
        Set (E' ⧸ ClosedLowerCentralSeries P.de' 1)) ⊆ K1 := by
      apply closure_minimal _ hK1c
      intro z hz
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      exact Subgroup.mem_map_of_mem _ (K.zpow_mem (hRK P.de) n)
    obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.mp (hsub h2)
    have : k⁻¹ * P.de' ∈ ClosedLowerCentralSeries P.de' 1 := QuotientGroup.eq.mp hk'
    have := K.mul_mem hk (hga this)
    simpa using this
  have hJ : LfJ P.de' ≤ K := by
    apply Subgroup.topologicalClosure_minimal _ _ hKc
    apply Subgroup.normalClosure_le_normal
    simpa using hde
  have hall : ∀ y, y ∈ K := by
    intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (P.al.symm (QuotientGroup.mk y))
    have h1 := hF.2.1 x
    rw [hx, ContinuousMulEquiv.apply_symm_apply] at h1
    have h3 : (F x)⁻¹ * y ∈ LfJ P.de' := QuotientGroup.eq.mp h1
    have := K.mul_mem (hRK x) (hJ h3)
    simpa using this
  rw [eq_top_iff]
  intro q _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  exact hall y

theorem surjective_of_isFullLift {l : ℕ} (hl : l.Prime) {E E' ι : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [TotallyDisconnectedSpace E']
    (proL : ∀ N : Subgroup E', N.Normal → IsOpen (N : Set E') → ∃ a : ℕ, N.index = l ^ a)
    (P : QuotientLiftingProblem E E' ι) (F : E →* E') (hF : IsFullLift P F) : Function.Surjective F := by
  have := t2Space_of_totallyDisconnected_group (E := E')
  have hclosed : IsClosed (Set.range F) := (isCompact_range hF.1).isClosed
  intro y
  by_contra hy
  set U : Set E' := (fun u => y * u) ⁻¹' (Set.range F)ᶜ with hU
  have hUo : IsOpen U := hclosed.isOpen_compl.preimage (continuous_const_mul y)
  have h1U : (1 : E') ∈ U := by simpa [hU] using hy
  obtain ⟨N, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  have hNn : (N.toSubgroup).Normal := N.isNormal'
  have hNo : IsOpen (N.toSubgroup : Set E') := N.isOpen'
  obtain ⟨a, ha⟩ := proL N.toSubgroup hNn hNo
  have : Fact l.Prime := ⟨hl⟩
  have : N.toSubgroup.FiniteIndex := ⟨by rw [ha]; exact pow_ne_zero _ hl.ne_zero⟩
  have hpg : IsPGroup l (E' ⧸ N.toSubgroup) := IsPGroup.of_card (n := a) ha
  have : Group.IsNilpotent (E' ⧸ N.toSubgroup) := hpg.isNilpotent
  have htop := eq_top_of_sup_commutator_eq_top (range_map_mk_sup_commutator_eq_top P F hF N.toSubgroup hNo)
  have hmem : (QuotientGroup.mk' N.toSubgroup) y ∈ F.range.map (QuotientGroup.mk' N.toSubgroup) := by
    rw [htop]; exact Subgroup.mem_top _
  obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.mp hmem
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hz
  have h2 : (F x)⁻¹ * y ∈ N.toSubgroup := QuotientGroup.eq.mp hzy
  have h3 : y⁻¹ * F x ∈ N.toSubgroup := by simpa using N.toSubgroup.inv_mem h2
  have h4 := hNU h3
  simp only [hU, Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, not_exists] at h4
  exact h4 x (by group)

end G
end PadicSections
