import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Finiteness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.WeightOrthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Weights


namespace AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finitelyManyStableClasses_holds_atEveryPrime : FinitelyManyStableClassesAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g a b hM
  have hPF : ProP p F := hM.1.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  have hSC := elementHasWeightClosed_holds_atEveryPrime p H0 F ρ g a b hM
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hM.1.2.1 hPF hM.2.1 hA hM.2.2
  have hFIN := boundedOrbitOpenStabiliser_holds_atEveryPrime p (existsPadicPowerHom_holds p) H0 F ρ hM.1 Ph g gen pr ρt e hLS
  let S : F → Prop := fun c => MaxCyc c ∧ ∃ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 ∧ d ∈ Cyc c
  have hSw : ∀ c, S c → ∃ w, WtC p ρ c w := fun c h => by
    obtain ⟨-, d, hd, hd1, hdc⟩ := h
    exact hSC.1 d hd hd1 c hdc
  let wt : F → ℤ := fun c => if h : S c then Classical.choose (hSw c h) else 0
  have hwt : ∀ c, S c → WtC p ρ c (wt c) := fun c h => by
    simp only [wt, dif_pos h]; exact Classical.choose_spec (hSw c h)
  let Fam : (ℤ → Prop) → ℕ → Prop := fun Q k => ∃ f : Fin k → F,
    (∀ j, S (f j) ∧ Q (wt (f j))) ∧ ∀ j l, j ≠ l → ¬ ConjCyc (f j) (f l)
  have hbd : ∀ Q : ℤ → Prop, (∀ w w', Q w → Q w' → w + w' ≠ 1) → ∀ k, Fam Q k →
      k + 2 ≤ 4 * g := by
    rintro Q hQ k ⟨f, hf, hnc⟩
    exact cs_bound_atEveryPrime p ρ hM Q hQ k f (fun j => (hf j).1.1)
      (fun j => ⟨_, (hf j).2, hwt _ (hf j).1⟩) hnc
  have hfam : ∀ Q : ℤ → Prop, (∀ w w', Q w → Q w' → w + w' ≠ 1) → ∃ k,
      k + 2 ≤ 4 * g ∧ ∃ f : Fin k → F, (∀ j, S (f j)) ∧
        ∀ c, S c → Q (wt c) → ∃ j, ConjCyc (f j) c := by
    intro Q hQ
    have h0 : Fam Q 0 := ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
    have hK : Fam Q (Nat.findGreatest (Fam Q) (4 * g)) :=
      Nat.findGreatest_spec (P := Fam Q) (Nat.zero_le _) h0
    obtain ⟨f, hf, hnc⟩ := hK
    refine ⟨_, hbd Q hQ _ ⟨f, hf, hnc⟩, f, fun j => (hf j).1, fun c hc hQc => ?_⟩
    by_contra hno
    push Not at hno
    have hK1 : Fam Q (Nat.findGreatest (Fam Q) (4 * g) + 1) := by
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
    refine ⟨hc.1, hFIN c hc.1 (4 * g) fun k τ hτ => ?_⟩
    have := cs_bound_atEveryPrime p ρ hM (fun w => w = wt c) (by intros; omega) k
      (fun j => ρ (τ j) c) (fun j => AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.maxCyc_action (p := p) hA (τ j) hc.1)
      (fun j => ⟨wt c, rfl, hSC.2 (τ j) c (wt c) (hwt c hc)⟩) hτ
    omega
  obtain ⟨k1, hk1, f1, hf1, hc1⟩ := hfam (fun w => 1 ≤ w) (by intros; omega)
  obtain ⟨k2, hk2, f2, hf2, hc2⟩ := hfam (fun w => w ≤ 0) (by intros; omega)
  refine ⟨k1 + k2, Fin.append f1 f2, fun j => ?_, fun d hd => ?_⟩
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

end AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
