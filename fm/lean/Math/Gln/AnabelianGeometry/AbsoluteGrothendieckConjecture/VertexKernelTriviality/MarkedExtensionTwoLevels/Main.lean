import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionTwoLevels.ConjugateChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.ChainStatements

namespace AbsoluteGrothendieck.VertexKernelTriviality.MarkedExtensionTwoLevels
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ nz HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Chain)
noncomputable section

theorem markedExtension_twoLevels_of_singleLevel (p : ℕ) [Fact p.Prime] (h1 : LevelTreeComparison.LevelTrees p) (h2 : LevelTreeComparison.OneCaseStatement p) (h3 : LevelTreeComparison.LevelKernelGroupsProperty p)
    (h4 : LevelTreeComparison.TreeComparison p) (h5 : LevelTreeComparison.RiemannHurwitzFormula p) (h6 : LevelTreeComparison.LevelExtensionStatement p) (ha : OneLevelProperties p) : TwoLevelProperties p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA M2 M1 hle
  have ax1 := ha hp Γ E π g n α β x hA M1
  have o2 : IsOpen ((M2 : Subgroup π.ker) : Set π.ker) := M2.isOpen
  have o1 : IsOpen ((M1 : Subgroup π.ker) : Set π.ker) := M1.isOpen
  obtain ⟨l1, l2⟩ := hle
  generalize (M2 : Subgroup π.ker) = N2 at *
  generalize (M1 : Subgroup π.ker) = N1 at *
  have eqv : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → normaliserPermutesVerticesEdgesCusps π x N := fun N hN h hh X => by
    have := (h1 hp Γ E π g n α β x hA N hN).2.2.2 (h : E) X
    rwa [cE_coe_ker_eq_cj, cE_coe_ker_eq_cj, mem_nz_iff_cj_eq.1 hh] at this
  have e1 := eqv N1 o1
  have e2 := eqv N2 o2
  have rk : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∀ W ∈ LevelVertices π x N, ∃ d : ℕ, HasCharacterRank p (LevelTreeComparison.Op p N) W (d + 1) := by
    intro N hN W hW
    obtain ⟨r, V, de, a, b, -⟩ := (h2 hp Γ E π g n α β x hA N hN).2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := b W hW
    exact ⟨de i, Rk_Op_cj_of_mem_nz p (le_normaliser_self N hu) (a i).2.2⟩
  obtain ⟨s1, -, dj, mt, -, -, cs1, -⟩ := h2 hp Γ E π g n α β x hA N1 o1
  have cs2 := (h2 hp Γ E π g n α β x hA N2 o2).2.2.2.2.2.2.1
  have k2 := (h3 hp Γ E π g n α β x hA N2 o2).2
  obtain ⟨-, -, c3, c4, c5⟩ := h4 hp Γ E π g n α β x hA N1 N2 o2 l1 l2
  have uq : ∀ V ∈ LevelVertices π x N1, ∀ X ∈ LevelFlags π x N1, X ≤ V → chainsConjugateLinkwise π x N1 N2 V X := fun V hV X hX hl => by
    obtain ⟨m, A, B, X', -, u⟩ := (c5 V hV).2.2 X hX hl
    exact ⟨m, A, B, X', fun m2 A2 B2 X2 c => (u m2 A2 B2 X2 c).imp fun _ q => q.2.1⟩
  refine ⟨fun V hV => (c5 V hV).1, fun V' hV' V'' hV'' hI q => ((c5 _ hI).2.1 V' hV' rfl).1 V'' hV'' q,
    fun V' hV' hI => ((c5 _ hI).2.1 V' hV' rfl).2.1, fun V' hV' hI s hs hk => ?_, fun H => ?_,
    fun C V1 V2 hE => ?_, fun j f V hV hl => ?_⟩
  · obtain ⟨o, ho, q⟩ := ((c5 _ hI).2.1 V' hV' rfl).2.2 s hs hk
    exact ⟨o, Op_le_self p N1 ho, q⟩
  · have H' : ∀ V' ∈ LevelVertices π x N2, Im p N1 V' ∈ LevelVertices π x N1 → ∀ s ∈ N1, CentralisesModProPResidual p N2 V' s → s ∈ LevelTreeComparison.Op p N2 :=
      fun V' hV' hI s hs hk => (k2 V' hV').1 s (H V' hV' hI s hs hk) hk
    obtain ⟨u1, u2⟩ := h6 hp Γ E π g n α β x hA N1 N2 o2 l1 l2 H'
    refine ⟨fun V' hV' => ?_, fun C U U' hE => ⟨u1 C U U' hE, fun h hh hC hU => ?_⟩⟩
    · obtain ⟨hI, q⟩ := u2 V' hV'
      obtain ⟨de, hde⟩ := rk N1 o1 _ hI
      obtain ⟨de', hde'⟩ := rk N2 o2 _ hV'
      have hK : CentraliserModProPResidual₂ p N2 V' ⊓ N1 ≤ LevelTreeComparison.Op p N2 := fun s hs => H' V' hV' hI s hs.2 (((k2 V' hV').2.1 s).1 hs.1)
      have hg := ((h5 hp Γ E π g n α β x hA N1 N2 V' o2 l1 l2 hV' hI de de' hde hde').2 (by
        rw [q de de' hde hde', Subgroup.relIndex_eq_one.2 hK, one_mul])).2.1
      refine ⟨hI, ?_⟩
      rw [dg_eq_of_Rk_succ hde]
      exact exists_closure_range_sup_eq_of_GenBy o2 (hK.trans (Op_le_self p N2)) hg
    · have hE1 := u1 C U U' hE
      exact Mv3_of_chain e1 e2 (uq _ hE1.2.1 _ (Or.inl hE1.1) hE1.2.2.2.2.1) hh.1 hh.2 hU hC (chain_length_one_of_ends dj hE hE1) 0
  · obtain ⟨m, A, B, X', c, -⟩ := (c5 V1 hE.2.1).2.2 C (Or.inl hE.1) hE.2.2.2.2.1
    obtain ⟨a1, -, a3, a4, a5⟩ := c.lastE hE.1
    refine ⟨?_, A 0, c.vt _, A (Fin.last m), c.vt _, c.fst, (ax1.two C V1 V2 hE _ a3 a5).resolve_left a4,
      path_of_chain e1 e2 (uq _ hE.2.1 _ (Or.inl hE.1) hE.2.2.2.2.1) c _
        (fun h hh => ⟨hh.1.1, hh.1.2, hh.2.2, hh.2.1⟩) _⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := c.ed ⟨0, Nat.pos_of_ne_zero a1⟩
    exact ⟨_, _, _, ⟨b1, c.vt _, c.vt _, b4, b2, b3⟩, b5, c.fst⟩
  · have hX : CuspGroupAtLevel p N1 (x j) f ∈ LevelCusps π x N1 := (cs1 j f).1
    have hX2 : CuspGroupAtLevel p N2 (x j) f ∈ LevelCusps π x N2 := (cs2 j f).1
    have hlt := (s1 _ (Or.inr (Or.inr hX))).2.1
    obtain ⟨m, A, B, X', c, -⟩ := (c5 V hV).2.2 _ (Or.inr hX) hl
    obtain ⟨-, a2, a3, a4⟩ := c.lastC hX
    have hI : Im p N1 (CuspGroupAtLevel p N2 (x j) f) = CuspGroupAtLevel p N1 (x j) f := by
      by_contra q
      have hm := mt _ (Or.inr (c3 _ hX2)) _ (Or.inr hX) q
      have hs : CuspGroupAtLevel p N1 (x j) f ≤ Im p N1 (CuspGroupAtLevel p N2 (x j) f) := by
        refine sup_le_sup_right (fun s hs => ⟨hs.2, ?_⟩) _
        have : s ∈ nz N2 ⊓ nz (CuspGroupAtLevel p N2 (x j) f) := by
          unfold CuspGroupAtLevel
          rw [(cs2 j f).2]
          exact Subgroup.mem_sup_left ⟨hs.1, l2 hs.2⟩
        exact this.2
      rw [inf_eq_right.2 hs] at hm
      exact hlt.ne hm.symm
    obtain ⟨o, ho, q⟩ := c4 X' a2 _ hX2 (a4.trans hI.symm)
    have hoN := Op_le_self p N1 ho
    have c' := chain_cj_of_fixed e1 e2 (l2 hoN) (le_normaliser_self N1 hoN) (mem_nz_iff_cj_eq.1 (le_normaliser_self V (hl (hlt.le ho))))
      (mem_nz_iff_cj_eq.1 (le_normaliser_self _ (hlt.le ho))) c
    refine ⟨_, c'.vt 0, _, c'.vt (Fin.last m), c'.fst, q ▸ subgroup_cj_mono o a3,
      path_of_chain e1 e2 (uq _ hV _ (Or.inr hX) hl) c' _ (fun h hh => ?_) _⟩
    have hx : cj h (CuspGroupAtLevel p N1 (x j) f) = CuspGroupAtLevel p N1 (x j) f := by
      have : h ∈ nz N1 ⊓ nz (CuspGroupAtLevel p N1 (x j) f) := by
        unfold CuspGroupAtLevel
        rw [(cs1 j f).2]
        exact Subgroup.mem_sup_left ⟨mem_Cyc_conj_of_InC hh.2, hh.1.2⟩
      exact mem_nz_iff_cj_eq.1 this.2
    refine ⟨hh.1.1, hh.1.2, ?_, hx⟩
    exact (ax1.leg j f).unique ⟨(e1 h hh.1.2 V).1 hV, hx ▸ subgroup_cj_mono h hl⟩ ⟨hV, hl⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.MarkedExtensionTwoLevels
