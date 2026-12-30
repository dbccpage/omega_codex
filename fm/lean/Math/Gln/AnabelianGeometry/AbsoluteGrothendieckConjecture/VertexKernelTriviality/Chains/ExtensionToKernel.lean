import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.Triviality.Part05
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.OpenSubgroupRestriction.Subgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwoLevelGraphComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.ThreeLevels.Main

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mem_of_vertexKernel (hF : GraphSystemTheoremWithoutLegs p) (hA : OperatorActionAndEdges p) (hR : ReturnPathsExist p) (hL : PrimeOrderCountFormula p) {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}
    {α β : Fin g → F} {T : SubgroupTreeData F} (a : T.Ax p (nil F) g) {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E}
    {σ : E} {u : ℤ_[p]} (b : SubgroupGraphAllLevels p T g κ ι σ u) (hg : 2 ≤ g) (hP : ProfiniteSurfaceGroupLocal.PreAll α β (nil F)) (N : OpenSubgroup F)
    (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N) (k : F) (hk : CentralisesModProPResidual p N V k) : k ∈ N := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA F g T a E κ ι σ u b
  have h := hF F g α β (sysOf a) (actOf a b) σ hg hP ⟨fun N => levelGraphOf_singleLevel_properties N.isOpen (a.1 N),
    fun N2 N1 h => TwoLevelGraphComparison.levelGraphOf_pair (a.1 N2) (a.1 N1) (a.2 N2 N1 h) h, Bd.bd_trans a, Bd.bd_edge a⟩
    ⟨a1, a2, a3, a4, a5, hR F g T a E κ ι σ u b a1, hL F g T a E κ ι σ u b a1⟩ N (T.mv N V hV)
  have h2 : k ∈ ((sysOf a).X N).K (T.mv N V hV) :=
    (mem_levelGraphOf_vertexKernel_iff (a.1 N) V hV k).2 ⟨1, N.toSubgroup.one_mem, by rwa [one_mul]⟩
  rwa [h] at h2

theorem ch0_F (hF : GraphSystemTheoremWithoutLegs p) (hA : OperatorActionAndEdges p) (hR : ReturnPathsExist p) (hL : PrimeOrderCountFormula p) (hS : Res_Cut p)
    (h1 : OneAndTwoLevelProperties p) (h2 : LevelTreeOperatorExists p) (hC : LeglessGraphSystems.Chr_Cut) (hT : ProfiniteSurfaceLocalTheorem.OpenSubgroupIsSurfaceGroup) (h : In p) : ClosedGroupLevels.AuxiliaryLevelStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH hcof N hNd hN V hV s _ hs
  obtain rfl : n = 0 := hH.2.2.2.1
  obtain rfl : x = nil π.ker := funext fun i => i.elim0
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage hH.2.1))
  have hg : 2 ≤ g := by have := hH.2.2.2.2.1; omega
  have hP := hH.2.2.2.2.2.1
  let N0 : OpenSubgroup π.ker := ⟨N, hN⟩
  have : CompactSpace N := isCompact_iff_compactSpace.1 N0.isClosed.isCompact
  have nd : ∀ U : OpenSubgroup π.ker, U ≤ N0 → ClosedGroupLevels.HasFiniteProcyclicOrbit π (U : Subgroup π.ker) := fun U hU =>
    h.below hp Γ E π g 0 α β _ hH hcof N U U.isOpen hU hNd.out
  obtain ⟨b1, b2⟩ := h1 h hp Γ E π g α β hH
  obtain ⟨σ, u, c1, c2, c3⟩ := h2 h hp Γ E π g α β N0 hH
  obtain ⟨α1, β1, hP1, -⟩ := hT π.ker g α β N (by omega) hP hN
  have hI : 0 < N.index := Nat.pos_of_ne_zero (CommonVertexKernel.openSubgroup_finiteIndex N0).index_ne_zero
  have hopr : OperatorSystem E (MulAut.conjNormal : E →* MulAut π.ker) π.ker.subtype :=
    ⟨fun e => Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _,
      fun f y => Subtype.ext (by simp), fun e f => by simp⟩
  obtain ⟨a0, E0, _, κ0, ι0, σ0, b0⟩ := hS π.ker g (N.index * (g - 1) + 1) (td0 p π (nil π.ker)) N0 E _ _ σ u hp hopr
    c1 c2 (by
      show _ = N.index * _
      rw [show 2 * g - 2 = 2 * (g - 1) by omega, Nat.mul_left_comm]
      omega) (fun U hU => ⟨b1 U (nd U hU), c3 U (nd U hU)⟩)
    fun U' U hU hle => b2 U' U (nd U' (le_trans hle.1 hU)) (nd U hU) hle
  have ax := b1 N0 (nd N0 le_rfl)
  refine ax.kN V hV s (by_contra fun hsN => ?_) hs
  obtain ⟨m, m1, m2⟩ := ax.kp V hV s hs
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at m1
    exact (Fact.out : p.Prime).one_lt.ne' m1
  obtain ⟨l, hl, -, j, hsj, hsl⟩ := ch0_prime N s hsN m hm m2
  have hs' : CentralisesModProPResidual p N V (s ^ j) := mem_Ks_iff_Kc.1 (Subgroup.pow_mem _ (mem_Ks_iff_Kc.2 hs) j)
  generalize s ^ j = t at hsj hsl hs'
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨M, hM, hMs⟩ := hC l π.ker g α β N0 N0 N0 t l hg hP le_rfl ⟨le_rfl, le_normaliser_self _⟩ hs'.1 hsj hsl hl.pos
  have hfi := CommonVertexKernel.openSubgroup_finiteIndex M
  let L : OpenSubgroup π.ker := ⟨(M : Subgroup π.ker).normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ M.isClosed)⟩
  have hLn : ∀ y : π.ker, y ∈ SubgroupNormaliser (L : Subgroup π.ker) := fun y =>
    le_normaliser_of_conj_mem₂ (H := ⊤) (fun g _ u hu => (M : Subgroup π.ker).normalCore_normal.conj_mem u hu g) (Subgroup.mem_top y)
  have hLM : L ≤ M := (M : Subgroup π.ker).normalCore_le
  have hL0 : L ≤ N0 := le_trans hLM hM.2.1
  have ax2 := (b2 L N0 (nd L hL0) (nd N0 le_rfl) ⟨hL0, fun y _ => hLn y⟩).1
  obtain ⟨V', hV', rfl⟩ := ax2.ex V hV
  obtain ⟨o, ho, hk⟩ := ax2.kernel_lifts V' hV' hV t (hLn t) hs'
  have hkN : (o * t) ^ l ∈ N := by
    refine pow_mem_of_mul_pow_mem (N.inv_mem ho |> fun _ => (SubgroupNormaliser N).mul_mem (le_normaliser_self N ho) hs'.1) (N.inv_mem ho) l ?_
    rwa [inv_mul_cancel_left]
  have hk2 : CentralisesModProPResidual p L V' ((o * t) ^ l) := mem_Ks_iff_Kc.1 (Subgroup.pow_mem _ (mem_Ks_iff_Kc.2 hk) l)
  have hVN : V' ≤ N := le_trans ((b1 L (nd L hL0)).sub V' (Or.inl hV')).2.1 hL0
  let L0 : OpenSubgroup N := ⟨(L : Subgroup π.ker).subgroupOf N, L.isOpen.preimage continuous_subtype_val⟩
  have e1 : (L0 : Subgroup N).map N.subtype = L := Subgroup.map_subgroupOf_eq_of_le hL0
  have e2 : (V'.subgroupOf N).map N.subtype = V' := Subgroup.map_subgroupOf_eq_of_le hVN
  refine hMs o ho (hLM ?_)
  exact mem_of_vertexKernel p hF hA hR hL a0 b0 (by have := Nat.mul_pos hI (show 0 < g - 1 by omega); omega) hP1 L0
    (V'.subgroupOf N) (by
      show _ ∈ (td0 p π (nil π.ker)).VertexSubgroups _
      rw [e1, e2]
      exact hV') ⟨_, hkN⟩ ((OpenSubgroupRestriction.kc_up_iff N0 _ _ _).1 (by
        rw [show OpenSubgroupRestriction.up N0 L0 = L from e1, show OpenSubgroupRestriction.up N0 (V'.subgroupOf N) = V' from e2]
        exact hk2))

end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
