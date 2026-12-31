import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.ConjugateChains

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.MarkedExtensionTwoLevels AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ nz HasCharacterRank)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Chain)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem extension_trees_two_levels (h1 : ClosedGroupLevels.LevelTrees p) (h2 : ClosedGroupLevels.OneCaseStatement p) (h3 : ClosedGroupLevels.LevelKernelGroupsStatement p)
    (h4 : ClosedGroupLevels.TreeComparison p) (h5 : ClosedGroupLevels.RiemannHurwitzFormula p) (h6 : ClosedGroupLevels.LevelExtensionStatement p) (hp : p ≠ 2) (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker) (x : Fin 0 → π.ker) (hA : ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β x) (M2 M1 : OpenSubgroup π.ker)
    [f2 : Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π (M2 : Subgroup π.ker))] [f1 : Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π (M1 : Subgroup π.ker))] (hle : Nle M2 M1) :
    (td0 p π x).Ax2 p x M2 M1 := by
  have ax1 := extension_trees_one_level h1 h2 h3 hp π g α β x hA M1
  have o2 : IsOpen ((M2 : Subgroup π.ker) : Set π.ker) := M2.isOpen
  have o1 : IsOpen ((M1 : Subgroup π.ker) : Set π.ker) := M1.isOpen
  obtain ⟨l1, l2⟩ := hle
  generalize (M2 : Subgroup π.ker) = N2 at *
  generalize (M1 : Subgroup π.ker) = N1 at *
  have eqv : ∀ (N : Subgroup π.ker) [Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → ch0_Eq π x N :=
    fun N _ hN h hh X => by
    have := (h1 hp Γ E π g 0 α β x hA N hN).2.2.2 (h : E) X
    rwa [cE_coe_ker_eq_cj, cE_coe_ker_eq_cj, mem_nz_iff_cj_eq.1 hh] at this
  have e1 := eqv N1 o1
  have e2 := eqv N2 o2
  have rk : ∀ (N : Subgroup π.ker) [Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → ∀ W ∈ LevelVertices₂ π x N, ∃ d : ℕ, HasCharacterRank p (LevelTreeComparison.Op p N) W (d + 1) := by
    intro N _ hN W hW
    obtain ⟨r, V, de, a, b, -⟩ := (h2 hp Γ E π g 0 α β x hA N hN).2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := b W hW
    exact ⟨de i, Rk_Op_cj_of_mem_nz p (le_normaliser_self N hu) (a i).2.2⟩
  obtain ⟨-, -, dj, -⟩ := h2 hp Γ E π g 0 α β x hA N1 o1
  have k2 := (h3 hp Γ E π g 0 α β x hA N2 o2).2
  obtain ⟨-, -, -, -, c5⟩ := h4 hp Γ E π g 0 α β x hA N1 N2 o2 l1 l2
  have uq : ∀ V ∈ LevelVertices₂ π x N1, ∀ X ∈ LevelFlags₂ π x N1, X ≤ V → chainsUniqueUpToConj π x N1 N2 V X := fun V hV X hX hl => by
    obtain ⟨m, A, B, X', -, u⟩ := (c5 V hV).2.2 X hX hl
    exact ⟨m, A, B, X', fun m2 A2 B2 X2 c => (u m2 A2 B2 X2 c).imp fun _ q => q.2.1⟩
  refine ⟨fun V hV => (c5 V hV).1, fun V' hV' V'' hV'' hI q => ((c5 _ hI).2.1 V' hV' rfl).1 V'' hV'' q,
    fun V' hV' hI => ((c5 _ hI).2.1 V' hV' rfl).2.1, fun V' hV' hI s hs hk => ?_, fun H => ?_,
    fun C V1 V2 hE => ?_, fun j => j.elim0⟩
  · obtain ⟨o, ho, q⟩ := ((c5 _ hI).2.1 V' hV' rfl).2.2 s hs hk
    exact ⟨o, Op_le_self p N1 ho, q⟩
  · have H' : ∀ V' ∈ LevelVertices₂ π x N2, Im p N1 V' ∈ LevelVertices₂ π x N1 → ∀ s ∈ N1, CentralisesModProPResidual p N2 V' s → s ∈ LevelTreeComparison.Op p N2 :=
      fun V' hV' hI s hs hk => (k2 V' hV').1 s (H V' hV' hI s hs hk) hk
    obtain ⟨u1, u2⟩ := h6 hp Γ E π g 0 α β x hA N1 N2 o2 l1 l2 H'
    refine ⟨fun V' hV' => ?_, fun C U U' hE => ⟨u1 C U U' hE, fun h hh hC hU => ?_⟩⟩
    · obtain ⟨hI, q⟩ := u2 V' hV'
      obtain ⟨de, hde⟩ := rk N1 o1 _ hI
      obtain ⟨de', hde'⟩ := rk N2 o2 _ hV'
      have hK : CentraliserModProPResidual₂ p N2 V' ⊓ N1 ≤ LevelTreeComparison.Op p N2 := fun s hs => H' V' hV' hI s hs.2 (((k2 V' hV').2.1 s).1 hs.1)
      have hg := ((h5 hp Γ E π g 0 α β x hA N1 N2 V' o2 l1 l2 hV' hI de de' hde hde').2 (by
        rw [q de de' hde hde', Subgroup.relIndex_eq_one.2 hK, one_mul])).2.1
      refine ⟨hI, ?_⟩
      rw [vertexDegree_eq_of_rank π x hde]
      exact exists_closure_range_sup_eq_of_GenBy o2 (hK.trans (Op_le_self p N2)) hg
    · have hE1 := u1 C U U' hE
      exact ch0_mv e1 e2 (uq _ hE1.2.1 _ (Or.inl hE1.1) hE1.2.2.2.2.1) hh.1 hh.2 hU hC (ch0_chain_one dj hE hE1) 0
  · obtain ⟨m, A, B, X', c, -⟩ := (c5 V1 hE.2.1).2.2 C (Or.inl hE.1) hE.2.2.2.2.1
    obtain ⟨a1, -, a3, a4, a5⟩ := c.lastE hE.1
    refine ⟨?_, A 0, c.vt _, A (Fin.last m), c.vt _, c.fst, (ax1.two C V1 V2 hE _ a3 a5).resolve_left a4,
      ch0_path e1 e2 (uq _ hE.2.1 _ (Or.inl hE.1) hE.2.2.2.2.1) c _
        (fun h hh => ⟨hh.1.1, hh.1.2, hh.2.2, hh.2.1⟩) _⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := c.ed ⟨0, Nat.pos_of_ne_zero a1⟩
    exact ⟨_, _, _, ⟨b1, c.vt _, c.vt _, b4, b2, b3⟩, b5, c.fst⟩

theorem extension_trees_subgroupGraphTransition (h : In p) (hp : p ≠ 2) (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker) (x : Fin 0 → π.ker) (hA : ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β x) (N' N : Subgroup π.ker)
    [Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π N')] [Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π N)] (o : IsOpen (N' : Set π.ker)) (l1 : N' ≤ N) (l2 : N ≤ nz N') :
    SubgroupGraphTransition p (td0 p π x) g N' N := by
  have oN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono l1 o
  have fg : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → LevelFlags₂ π x U = LevelEdges₂ π x U := fun U hU => by
    unfold LevelFlags₂
    rw [(h.nde hp Γ E π g 0 α β x hA U hU).2.2.1, Set.union_empty]
  have al : ∀ V : Subgroup π.ker, HasNontrivialEdgeStabiliser p (td0 p π x) N N' V ↔ ClosedGroupLevels.HasNontrivialFlagStabiliser π x N N' V := fun V => by
    unfold ClosedGroupLevels.HasNontrivialFlagStabiliser
    rw [fg N' o]
    rfl
  obtain ⟨i1, -, -, -, i5⟩ := h.id hp Γ E π g 0 α β x hA N N' o l1 l2
  obtain ⟨d1, d2, -⟩ := h.dead hp Γ E π g 0 α β x hA N N' o l1 l2
  obtain ⟨q1, q2, -⟩ := h.eq hp Γ E π g 0 α β x hA N N' o l1 l2
  rw [fg N oN] at i1 i5
  rw [fg N' o] at i5 d2
  refine ⟨i1, d1, d2, fun V hV hn => q1 V hV fun c => hn ((al V).2 c),
    fun f a b V1 V2 c1 c2 => q2 N f oN (Op_le_self p N) le_rfl a b V1 V2 ((al _).1 c1) ((al _).1 c2),
    fun V hV hI => ?_, fun a b V C r1 r2 => ?_, fun a b V C k r1 r2 r3 => ?_⟩
  · obtain ⟨X1, -, X2, -, -, -, -, -, -, hY⟩ := i5 V hV hI
    refine ⟨X1, X2, fun Y a b c => ?_⟩
    obtain ⟨s, hs, e⟩ := hY Y a b c
    exact ⟨s, ⟨Op_le_self p N hs.1, hs.2⟩, e⟩
  · classical
    have := h.cnt hp Γ E π g 0 α β x hA N N' o l1 l2 a b V C r1 r2
    refine Eq.trans this (congrArg Finset.card ?_)
    ext i
    simp only [Finset.mem_filter, al]
  · exact h.eqa hp Γ E π g 0 α β x hA N N' o l1 l2 a b V C k r1 r2 r3

theorem oneAndTwoLevelProperties_holds (p : ℕ) [Fact p.Prime] : OneAndTwoLevelProperties p := by
  intro h hp Γ E _ _ _ _ _ _ π g α β hA
  refine ⟨fun N hN => ?_, fun N' N hN' hN hle => ?_⟩
  · have := Fact.mk hN
    exact extension_trees_one_level h.lvl h.one h.k hp π g α β _ hA N
  · have := Fact.mk hN
    have := Fact.mk hN'
    exact ⟨extension_trees_two_levels h.lvl h.one h.k h.cmp h.rh h.un hp π g α β _ hA N' N hle,
      extension_trees_subgroupGraphTransition h hp π g α β _ hA N' N N'.isOpen hle.1 hle.2⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
