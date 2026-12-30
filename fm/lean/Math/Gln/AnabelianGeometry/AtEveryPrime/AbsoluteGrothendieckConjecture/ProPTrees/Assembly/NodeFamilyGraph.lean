import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.PairedFlagStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem z1p_of_atEveryPrime (hS : StabilityStepAtEveryPrime p) (hG : GraphOfGroupsFromNodesAtEveryPrime p) (hU : EdgeGroupsCyclotomicActionAtEveryPrime p) (hW : CyclotomicActionWeightOne₂AtEveryPrime p)
    (hA : GaloisActionStepAtEveryPrime p) (hL : FiniteRankClosedSubgroupRetract p) : GraphOfGroupsPairedFlagsAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM
  obtain ⟨k0, c0, -, hc0, hZ⟩ := supportFinitelyManyProcyclic_holds_atEveryPrime p H0 F ρ g n α β x hM
  obtain ⟨m, κ, hnc, hpw, hall⟩ := exists_noncuspidal_nonconjugate_subfamily x c0
  obtain ⟨hX, -, -⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hM.1.1 F g n α β x hM.1.2.2.1 hM.2.1
  have hxχ : ∀ b, OpenActsByCyclotomicOnClass p ρ (x b) := fun b => by
    obtain ⟨e, he, he1, h⟩ := hM.2.2 b
    exact ⟨e, he, he1, H0, hM.1.2.1, le_rfl, fun σ _ => h σ⟩
  have hχ : ∀ j, OpenActsByCyclotomicOnClass p ρ (c0 (κ j)) := by
    intro j
    obtain ⟨hm, H, hHo, hH, hk⟩ := hc0 (κ j)
    obtain ⟨w, hw⟩ := (WeightOfLifts.sc_main_atEveryPrime p H0 F ρ hM.1).1 _ (hS H0 F ρ g n α β x hM _ H hHo hH hk) hm.1 _
      (self_mem_cyc₃ _)
    obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, -, hz, hz', hD⟩ :=
      hG H0 F ρ g n α β x hM 1 (fun _ => c0 (κ j)) (fun _ => w)
        (fun _ => ⟨hm, hnc j, hw, H, hHo, hH, hk⟩) (fun a b h => absurd (Subsingleton.elim a b) h)
        (fun _ _ => by omega)
    obtain ⟨s, hs⟩ := hz' 0
    rw [← hs]
    refine hU H0 F ρ g n α β x hM k r z D o t a a' gv nv α' β' y hGr (fun s => ?_) hD s
    rcases hz s with ⟨b, hb⟩ | ⟨_, hb⟩ <;> rw [hb]
    · exact ⟨hX b, openKeepsCyclicClass_of_openActsByCyclotomicOnClass p (hxχ b)⟩
    · exact ⟨hm, H, hHo, hH, hk⟩
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, hP, hz, hz', hD⟩ :=
    hG H0 F ρ g n α β x hM m (fun j => c0 (κ j)) (fun _ => 1)
      (fun j => ⟨(hc0 _).1, hnc j, hW H0 F ρ g n α β x hM _ (hc0 _).1 (hχ j), (hc0 _).2⟩) hpw
      (fun _ _ => by omega)
  have hzz : ∀ s, MaxCyc (z s) ∧ OpenActsByCyclotomicOnClass p ρ (z s) := fun s => by
    rcases hz s with ⟨b, hb⟩ | ⟨j, hb⟩ <;> rw [hb]
    · exact ⟨hX b, hxχ b⟩
    · exact ⟨(hc0 _).1, hχ j⟩
  have hxz : Cusp x ⊆ Cusp z := by
    rintro d ⟨b, s, hd⟩
    obtain ⟨j, hj⟩ := hGr.2.1 b
    exact ⟨j, s, by rwa [hj]⟩
  have hZz : GaloisEigenclassElements p ρ ⊆ Cusp z := by
    intro d hd
    rcases hZ hd with ⟨i, s, h⟩ | h
    · rcases hall i with h1 | ⟨j, h1⟩
      · exact hxz (mem_cusp_of_mem_cyc_conj h1 h)
      · obtain ⟨s', hs'⟩ := hz' j
        exact mem_cusp_of_conjCyc s' (by rwa [hs']) h
    · rw [Set.mem_singleton_iff.1 h]
      exact hxz ⟨⟨0, hM.2.1.1⟩, 1, (Cyc _).one_mem⟩
  refine ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, hP, hZz,
    fun s => ⟨(hzz s).1, hW H0 F ρ g n α β x hM _ (hzz s).1 (hzz s).2, (hzz s).2⟩, fun v => ?_⟩
  exact hA hL H0 F ρ g n α β x hM k z (D v) _ _ (α' v) (β' v) (y v) (hGr.1 v).1 (hGr.1 v).2 hzz
    (hGr.2.2.2.1 v) (hD v).1 (hD v).2 hZz

theorem z1v_of_atEveryPrime (h : GraphOfGroupsPairedFlagsAtEveryPrime p) : GraphOfGroupsVertexTheoremAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, h1, -, h2, h3, h4⟩ := h H0 F ρ g n α β x hM
  exact ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, h1, h2, fun s => ⟨(h3 s).1, (h3 s).2.1⟩, h4⟩

end

end AbsoluteGrothendieck.ProPTreeDecomposition.Top
