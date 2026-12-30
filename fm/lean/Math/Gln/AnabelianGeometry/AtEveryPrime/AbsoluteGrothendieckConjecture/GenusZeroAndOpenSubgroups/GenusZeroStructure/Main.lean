import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.NodeSetsLaminar


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem z0_of_atEveryPrime (hNC : NoncuspidalNotConjIntoMirror p) (hMIR : MirrorSideAtEveryPrime p) (hGR : FlowsByCuspEdges p) (hUN : TreeCrossingHom p)
    (hTR : GenusZeroTreeStatement p) (hG1Q : G1Q_Cut_atEveryPrime p) (hQUO : CuspFillingAtEveryPrime p) : GenusZeroSupportStructureAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hg b0
  subst hg
  have hC : z0_Cuts_atEveryPrime p := ⟨hNC, hMIR, hGR, hUN, hTR, hG1Q, hQUO⟩
  have hPF : ProP p F := hM.1.2.2.1
  let Fam : ℕ → Prop := fun k => ∃ f : Fin k → F, (∀ j, isNoncuspidalMaxProcyclic p ρ x (f j)) ∧
    ∀ j l, j ≠ l → ¬ ConjCyc (f j) (f l)
  have h0 : Fam 0 := ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hK : Fam (Nat.findGreatest Fam n) := Nat.findGreatest_spec (P := Fam) (Nat.zero_le _) h0
  obtain ⟨f, hf, hnc⟩ := hK
  choose I u hI using fun j => (z0_node_atEveryPrime p hC hM b0 (hf j)).2
  refine ⟨_, f, I, u, z0_count_atEveryPrime p hC hM f hf hnc, fun d hd => ?_, fun j => ⟨(hf j).1, (hf j).2.1,
    (z0_node_atEveryPrime p hC hM b0 (hf j)).1, (hI j).1, (hI j).2.1, (hI j).2.2.1, (hI j).2.2.2⟩,
    fun j j' h => ?_, fun j j' => z0_lam_atEveryPrime p hC hM (hf j) (hf j') (hI j).2.2.2 (hI j').2.2.2
      (hI j).1 (hI j').1⟩
  · by_cases hdc : d ∈ Cusp x
    · exact Or.inl hdc
    refine Or.inr ?_
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hdc ⟨b0, 1, (Cyc _).one_mem⟩
    obtain ⟨c, hdc', hcmax⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hPF hd1
    have hc : isNoncuspidalMaxProcyclic p ρ x c :=
      ⟨hcmax, fun ⟨a, t, ht⟩ => hdc ⟨a, t, cyc_le_cyc_of_mem ht hdc'⟩, d, hd, hd1, hdc'⟩
    by_contra hno
    have hno' : ∀ j, ¬ ConjCyc (f j) c := fun j ⟨t, ht⟩ => hno ⟨j, t, ht ▸ hdc'⟩
    have hK1 : Fam (Nat.findGreatest Fam n + 1) := by
      refine ⟨Fin.cons c f, fun j => ?_, fun j l hjl => ?_⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simp only [Fin.cons_zero]; exact hc
        · simp only [Fin.cons_succ]; exact hf j
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
        · exact absurd rfl hjl
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h => hno' l (conjCyc_symm₂ h)
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact hno' j
        · simp only [Fin.cons_succ]
          exact hnc j l (fun h => hjl (by rw [h]))
    obtain ⟨f', hf', hnc'⟩ := id hK1
    have hle := z0_count_atEveryPrime p hC hM f' hf' hnc'
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega) hK1
  · by_contra hne
    have h2 := (hI j').2.2.2
    rw [← h] at h2
    exact z0_dist_atEveryPrime p hC hM (hf j) (hf j') (hnc j j' hne) (hI j).2.2.2 h2

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
