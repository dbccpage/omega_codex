import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.OrthogonalFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}

theorem z0_fam_atEveryPrime (hNC : NoncuspidalNotConjIntoMirror p) (hMIR : MirrorSideAtEveryPrime p) (hM : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x)
    (hD : Dbl p x A B i i' r t c0) (h2 : 2 ≤ n) (Q : ℤ → Prop)
    (hQ : ∀ w w', Q w → Q w' → w + w' ≠ 1) {k : ℕ} (f : Fin k → F) (sf : Fin k → Bool)
    (hmax : ∀ j, MaxCyc (f j)) (hnc : ∀ j, f j ∉ Cusp x) (hwt : ∀ j, ∃ w, Q w ∧ WtC p ρ (f j) w)
    (hpw : ∀ j l, j ≠ l → sf j = sf l → ¬ ConjCyc (f j) (f l)) :
    orthogonalProcyclicHypotheses p G A B (z0_cs x i i' f sf) := by
  have hPF : ProP p F := hM.1.2.2.1
  have hp2 : 2 ≤ p := hM.1.1
  have hORW := OrthogonalWeightsDouble.weights_orthogonal_in_double_atEveryPrime p (CuspGroups₂.grp_main p) (ActionOnDouble.phi_main_of_atEveryPrime p (vanishingOfLocalVanishing_holds₂_atEveryPrime p)) H0 F ρ g n α β x hM
    D G A B i i' r t c0 hD (fun h => by omega)
  obtain ⟨hG1, hG2, -⟩ := CuspGroups₂.grp_main p F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD
  obtain ⟨hC1, hC2, -⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp2 F g n α β x hPF hM.2.1
  have hOC := ORC.cusp_lifts_orthogonal p F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD h2
  obtain ⟨hM1, hM2, hM3, hM4⟩ := hMIR H0 F ρ g n α β x hM D G A B i i' r t c0 hD h2
  have hN := hNC F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD
  have hi'c : Continuous i' := hD.2.2.2.1
  have hX : ∀ c c', ConjCyc (i c) (i' c') → c ∈ Cusp x := by
    rintro c c' ⟨s, hs⟩
    have h1 : s * i c * s⁻¹ ∈ Cyc (i' c') := hs ▸ self_mem_cyc₃ _
    have hle : Cyc (i' c') ≤ i'.range :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr ⟨c', rfl⟩) (by
        rw [MonoidHom.coe_range]; exact (isCompact_range hi'c).isClosed)
    obtain ⟨c'', hc''⟩ := hle h1
    exact hN c c'' s hc''.symm
  set nd : Fin k → D := fun j => if sf j then i (f j) else i' (f j) with hnd
  have e1 : ∀ j, sf j = true → nd j = i (f j) := fun j h => if_pos h
  have e2 : ∀ j, sf j = false → nd j = i' (f j) := fun j h => if_neg (by simp [h])
  have hcn : ∀ b j, ¬ ConjCyc (i (x b)) (nd j) := by
    intro b j hcc
    cases h : sf j
    · rw [e2 j h] at hcc
      have h3 : ConjCyc (i' (x b)) (i (x b)) := ⟨t b, by rw [hD.2.2.2.2.2.2.2.2.1 b]⟩
      exact hnc j (OrthogonalWeightsDouble.cusp_of_cc x (self_mem_cyc₃ _) b (hM2 _ _ (conjCyc_trans h3 hcc)))
    · rw [e1 j h] at hcc
      exact hnc j (OrthogonalWeightsDouble.cusp_of_cc x (self_mem_cyc₃ _) b (hG2 _ _ hcc))
  have hnn : ∀ j l, j ≠ l → ¬ ConjCyc (nd j) (nd l) := by
    intro j l hjl hcc
    cases h : sf j <;> cases h' : sf l
    · rw [e2 j h, e2 l h'] at hcc
      exact hpw j l hjl (h.trans h'.symm) (hM2 _ _ hcc)
    · rw [e2 j h, e1 l h'] at hcc
      exact hnc l (hX _ _ (conjCyc_symm₂ hcc))
    · rw [e1 j h, e2 l h'] at hcc
      exact hnc j (hX _ _ hcc)
    · rw [e1 j h, e1 l h'] at hcc
      exact hpw j l hjl (h.trans h'.symm) (hG2 _ _ hcc)
  have hall : ∀ s s', OrthAll p (z0_cs x i i' f sf s) (z0_cs x i i' f sf s') := by
    intro s s'
    induction s using Fin.addCases with
    | left b =>
      induction s' using Fin.addCases with
      | left b' => simp only [z0_cs, Fin.append_left]; exact (hOC b' (x b)).1
      | right j =>
        simp only [z0_cs, Fin.append_left, Fin.append_right]
        cases h : sf j
        · rw [if_neg (by simp)]; exact (hM3 b (f j)).2
        · rw [if_pos rfl]; exact (hOC b (f j)).2
    | right j =>
      induction s' using Fin.addCases with
      | left b =>
        simp only [z0_cs, Fin.append_left, Fin.append_right]
        cases h : sf j
        · rw [if_neg (by simp)]; exact (hM3 b (f j)).1
        · rw [if_pos rfl]; exact (hOC b (f j)).1
      | right l =>
        simp only [z0_cs, Fin.append_right]
        obtain ⟨w, hQw, hw⟩ := hwt j
        obtain ⟨w', hQw', hw'⟩ := hwt l
        have h4 := hM4 _ _ w w' hw hw' (hQ w w' hQw hQw')
        cases h : sf j <;> cases h' : sf l
        · rw [if_neg (by simp), if_neg (by simp)]; exact h4.2.2
        · rw [if_neg (by simp), if_pos rfl]; exact h4.2.1
        · rw [if_pos rfl, if_neg (by simp)]; exact h4.1
        · rw [if_pos rfl, if_pos rfl]; exact hORW _ _ w w' hw hw' (hQ w w' hQw hQw')
  refine ⟨hD.1, hD.2.1, fun s => ?_, fun s s' hss => ?_, fun W hWn hWo g' a' b' hS s s' y y' hy hy' =>
    hall s s' W hWn hWo g' a' b' hS y y' hy hy'⟩
  · induction s using Fin.addCases with
    | left b => simp only [z0_cs, Fin.append_left]; exact hG1 _ (hC1 b)
    | right j =>
      simp only [z0_cs, Fin.append_right]
      cases h : sf j
      · rw [if_neg (by simp)]; exact hM1 _ (hmax j)
      · rw [if_pos rfl]; exact hG1 _ (hmax j)
  · induction s using Fin.addCases with
    | left b =>
      induction s' using Fin.addCases with
      | left b' =>
        simp only [z0_cs, Fin.append_left]
        exact fun hcc => hC2 b b' (fun h => hss (by rw [h])) (hG2 _ _ hcc)
      | right j => simp only [z0_cs, Fin.append_left, Fin.append_right]; exact hcn b j
    | right j =>
      induction s' using Fin.addCases with
      | left b =>
        simp only [z0_cs, Fin.append_left, Fin.append_right]
        exact fun hcc => hcn b j (conjCyc_symm₂ hcc)
      | right l =>
        simp only [z0_cs, Fin.append_right]
        exact hnn j l (fun h => hss (by rw [h]))

end

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
