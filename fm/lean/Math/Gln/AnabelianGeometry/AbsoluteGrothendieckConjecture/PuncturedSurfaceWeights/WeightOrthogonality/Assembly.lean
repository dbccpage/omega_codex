import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cusp_of_cc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}
    (x : Fin n → F) {c d : F} (hd : d ∈ Cyc c) (j : Fin n) (h : ConjCyc (x j) c) : d ∈ Cusp x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨j, t, ht ▸ hd⟩

theorem z03_of (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hCuspFormOfCuspidalRep : CuspProperties p) (hPHI : ActionExtendsToDouble p)
    (hSC : SC_Cut p) (hORC : CuspLiftsOrthogonal p) (hKR3 : OrthogonalProcyclicSharpCount p) : CuspSupportTripod p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hg hn d hd
  subst hg hn
  by_contra hdc
  have hPF : ProP p F := hM.1.2.2.1
  have hp2 : p ≠ 2 := hM.1.1
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hdc ⟨0, 1, (Cyc _).one_mem⟩
  obtain ⟨c, hdc', hcmax⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hPF hd1
  obtain ⟨w, hw⟩ := (hSC H0 F ρ hM.1).1 d hd hd1 c hdc'
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, hn1⟩ := hDBL F 0 3 α β x hPF hM.2.1
  have hORW := weights_orthogonal_in_double p hGRP hPHI H0 F ρ 0 3 α β x hM D _ A B i i' r t c0 hD hn1
  obtain ⟨hG1, hG2, -⟩ := hGRP F 0 3 α β x hPF hM.2.1 D _ A B i i' r t c0 hD
  obtain ⟨hC1, hC2, -⟩ := hCuspFormOfCuspidalRep hp2 F 0 3 α β x hPF hM.2.1
  have hOC := hORC F 0 3 α β x hPF hM.2.1 D _ A B i i' r t c0 hD (by norm_num)
  let cs : Fin 4 → D := fun k => if h : (k : ℕ) < 3 then i (x ⟨k, h⟩) else i c
  have e1 : ∀ (k : Fin 4) (hk : (k : ℕ) < 3), cs k = i (x ⟨k, hk⟩) := fun k hk => dif_pos hk
  have e2 : ∀ k : Fin 4, ¬ (k : ℕ) < 3 → cs k = i c := fun k hk => dif_neg hk
  have hall : ∀ k l, OrthAll p (cs k) (cs l) := by
    intro k l
    by_cases hk : (k : ℕ) < 3 <;> by_cases hl : (l : ℕ) < 3
    · rw [e1 k hk, e1 l hl]; exact (hOC ⟨l, hl⟩ (x ⟨k, hk⟩)).1
    · rw [e1 k hk, e2 l hl]; exact (hOC ⟨k, hk⟩ c).2
    · rw [e2 k hk, e1 l hl]; exact (hOC ⟨l, hl⟩ c).1
    · rw [e2 k hk, e2 l hl]; exact hORW c c w w hw hw (by omega)
  have hmax : ∀ k, MaxCyc (cs k) := by
    intro k
    by_cases hk : (k : ℕ) < 3
    · rw [e1 k hk]; exact hG1 _ (hC1 _)
    · rw [e2 k hk]; exact hG1 _ hcmax
  have hnc : ∀ k l, k ≠ l → ¬ ConjCyc (cs k) (cs l) := by
    intro k l hkl hcc
    by_cases hk : (k : ℕ) < 3 <;> by_cases hl : (l : ℕ) < 3
    · rw [e1 k hk, e1 l hl] at hcc
      exact hC2 _ _ (fun h => hkl (Fin.ext (Fin.mk.inj_iff.1 h))) (hG2 _ _ hcc)
    · rw [e1 k hk, e2 l hl] at hcc
      exact hdc (cusp_of_cc x hdc' _ (hG2 _ _ hcc))
    · rw [e2 k hk, e1 l hl] at hcc
      exact hdc (cusp_of_cc x hdc' _ (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_symm₂ (hG2 _ _ hcc)))
    · have := k.isLt
      have := l.isLt
      exact hkl (Fin.ext (by omega))
  have := hKR3 D _ A B 4 cs ⟨hD.1, hD.2.1, hmax, hnc,
    fun W hWn hWo g' a' b' hS k l y y' hy hy' => hall k l W hWn hWo g' a' b' hS y y' hy hy'⟩
  omega

theorem cusp_support_of_no_stable_class_of_hypotheses (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hPHI : ActionExtendsToDouble p) (hSC : SC_Cut p)
    (hFIN : AuxiliaryFinalStatement p) (hKR : OrthogonalProcyclicFiniteness p) : CuspSupportOfNoStableClass p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hNS d hd
  by_contra hdc
  have hPF : ProP p F := hM.1.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hdc ⟨⟨0, by have := hM.2.1.1; omega⟩, 1, (Cyc _).one_mem⟩
  obtain ⟨c, hdc', hcmax⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hPF hd1
  obtain ⟨w, hw⟩ := (hSC H0 F ρ hM.1).1 d hd hd1 c hdc'
  have hcc : c ∉ Cusp x := by
    rintro ⟨j, s, hs⟩
    exact hdc ⟨j, s, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.cyc_le_cyc_of_mem hs hdc'⟩
  apply hNS c hcmax hcc
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, hn1⟩ := hDBL F g n α β x hPF hM.2.1
  have hORW := weights_orthogonal_in_double p hGRP hPHI H0 F ρ g n α β x hM D _ A B i i' r t c0 hD hn1
  obtain ⟨hG1, hG2, -⟩ := hGRP F g n α β x hPF hM.2.1 D _ A B i i' r t c0 hD
  refine hFIN H0 F ρ hM.1 c hcmax (4 * (2 * g + n - 1)) fun k τ hτ => ?_
  have := hKR D _ A B k (fun j => i (ρ (τ j) c)) hD.1 hD.2.1
    (fun j => hG1 _ (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.maxCyc_action (p := p) hA (τ j) hcmax))
    (fun j l hjl hcc => hτ j l hjl (hG2 _ _ hcc))
    (fun W hWn hWo g' a' b' hS j l y y' hy hy' =>
      hORW _ _ w w ((hSC H0 F ρ hM.1).2 (τ j) c w hw) ((hSC H0 F ρ hM.1).2 (τ l) c w hw)
        (by omega) W hWn hWo g' a' b' hS y y' hy hy')
  omega

theorem card_add_three_le_of_weights_sum_ne_one (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hPHI : ActionExtendsToDouble p) (hKR3 : OrthogonalProcyclicSharpCount p)
    {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkedGaloisHypotheses p H0 F ρ α β x)
    (Q : ℤ → Prop) (hQ : ∀ w w', Q w → Q w' → w + w' ≠ 1) (k : ℕ) (f : Fin k → F)
    (hmax : ∀ j, MaxCyc (f j)) (hwt : ∀ j, ∃ w, Q w ∧ WtC p ρ (f j) w)
    (hnc : ∀ j l, j ≠ l → ¬ ConjCyc (f j) (f l)) : k + 3 ≤ 3 * (2 * g + n - 1) := by
  have hPF : ProP p F := hM.1.2.2.1
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, hn1⟩ := hDBL F g n α β x hPF hM.2.1
  have hORW := weights_orthogonal_in_double p hGRP hPHI H0 F ρ g n α β x hM D _ A B i i' r t c0 hD hn1
  obtain ⟨hG1, hG2, -⟩ := hGRP F g n α β x hPF hM.2.1 D _ A B i i' r t c0 hD
  refine hKR3 D _ A B k (fun j => i (f j)) ⟨hD.1, hD.2.1, fun j => hG1 _ (hmax j),
    fun j l h hc => hnc j l h (hG2 _ _ hc), fun W hWn hWo g' a' b' hS j l y y' hy hy' => ?_⟩
  obtain ⟨w, hQw, hw⟩ := hwt j
  obtain ⟨w', hQw', hw'⟩ := hwt l
  exact hORW _ _ w w' hw hw' (hQ w w' hQw hQw') W hWn hWo g' a' b' hS y y' hy hy'

theorem z1fin_of (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hPHI : ActionExtendsToDouble p) (hSC : SC_Cut p)
    (hFIN : AuxiliaryFinalStatement p) (hKR3 : OrthogonalProcyclicSharpCount p) : SupportFinitelyManyProcyclic p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM
  have hPF : ProP p F := hM.1.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  let S : F → Prop := fun c => MaxCyc c ∧ ∃ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 ∧ d ∈ Cyc c
  have hSw : ∀ c, S c → ∃ w, WtC p ρ c w := fun c h => by
    obtain ⟨-, d, hd, hd1, hdc⟩ := h
    exact (hSC H0 F ρ hM.1).1 d hd hd1 c hdc
  let wt : F → ℤ := fun c => if h : S c then Classical.choose (hSw c h) else 0
  have hwt : ∀ c, S c → WtC p ρ c (wt c) := fun c h => by
    simp only [wt, dif_pos h]; exact Classical.choose_spec (hSw c h)
  let Fam : (ℤ → Prop) → ℕ → Prop := fun Q k => ∃ f : Fin k → F,
    (∀ j, S (f j) ∧ Q (wt (f j))) ∧ ∀ j l, j ≠ l → ¬ ConjCyc (f j) (f l)
  have hbd : ∀ Q : ℤ → Prop, (∀ w w', Q w → Q w' → w + w' ≠ 1) → ∀ k, Fam Q k →
      k + 3 ≤ 3 * (2 * g + n - 1) := by
    rintro Q hQ k ⟨f, hf, hnc⟩
    exact card_add_three_le_of_weights_sum_ne_one p hDBL hGRP hPHI hKR3 ρ hM Q hQ k f (fun j => (hf j).1.1)
      (fun j => ⟨_, (hf j).2, hwt _ (hf j).1⟩) hnc
  have hfam : ∀ Q : ℤ → Prop, (∀ w w', Q w → Q w' → w + w' ≠ 1) → ∃ k,
      k + 3 ≤ 3 * (2 * g + n - 1) ∧ ∃ f : Fin k → F, (∀ j, S (f j)) ∧
        ∀ c, S c → Q (wt c) → ∃ j, ConjCyc (f j) c := by
    intro Q hQ
    have h0 : Fam Q 0 := ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
    have hK : Fam Q (Nat.findGreatest (Fam Q) (3 * (2 * g + n - 1))) :=
      Nat.findGreatest_spec (P := Fam Q) (Nat.zero_le _) h0
    obtain ⟨f, hf, hnc⟩ := hK
    refine ⟨_, hbd Q hQ _ ⟨f, hf, hnc⟩, f, fun j => (hf j).1, fun c hc hQc => ?_⟩
    by_contra hno
    push Not at hno
    have hK1 : Fam Q (Nat.findGreatest (Fam Q) (3 * (2 * g + n - 1)) + 1) := by
      refine ⟨Fin.cons c f, fun j => ?_, fun j l hjl => ?_⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simp only [Fin.cons_zero]; exact ⟨hc, hQc⟩
        · simp only [Fin.cons_succ]; exact hf j
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
        · exact absurd rfl hjl
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h => hno l (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_symm₂ h)
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact hno j
        · simp only [Fin.cons_succ]
          exact hnc j l (fun h => hjl (by rw [h]))
    have hle := hbd Q hQ _ hK1
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega) hK1
  have hkept : ∀ c, S c → MaxCyc c ∧ ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c) := by
    intro c hc
    refine ⟨hc.1, hFIN H0 F ρ hM.1 c hc.1 (3 * (2 * g + n - 1)) fun k τ hτ => ?_⟩
    have := card_add_three_le_of_weights_sum_ne_one p hDBL hGRP hPHI hKR3 ρ hM (fun w => w = wt c) (by intros; omega) k
      (fun j => ρ (τ j) c) (fun j => AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.maxCyc_action (p := p) hA (τ j) hc.1)
      (fun j => ⟨wt c, rfl, (hSC H0 F ρ hM.1).2 (τ j) c (wt c) (hwt c hc)⟩) hτ
    omega
  obtain ⟨k1, hk1, f1, hf1, hc1⟩ := hfam (fun w => 1 ≤ w) (by intros; omega)
  obtain ⟨k2, hk2, f2, hf2, hc2⟩ := hfam (fun w => w ≤ 0) (by intros; omega)
  refine ⟨k1 + k2, Fin.append f1 f2, by omega, fun j => ?_, fun d hd => ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hkept _ (hf1 j)
    | right j => rw [Fin.append_right]; exact hkept _ (hf2 j)
  · by_cases hd1 : d = 1
    · exact Or.inr hd1
    · refine Or.inl ?_
      obtain ⟨c, hdc, hcmax⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hPF hd1
      have hS : S c := ⟨hcmax, d, hd, hd1, hdc⟩
      by_cases hpos : 1 ≤ wt c
      · obtain ⟨j, t, ht⟩ := hc1 c hS hpos
        exact ⟨Fin.castAdd k2 j, t, by rw [Fin.append_left]; exact ht ▸ hdc⟩
      · obtain ⟨j, t, ht⟩ := hc2 c hS (by omega)
        exact ⟨Fin.natAdd k1 j, t, by rw [Fin.append_right]; exact ht ▸ hdc⟩

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
