import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasisInduction

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem invariant_almost_orthogonal_basis : invariantAlmostOrthogonalBasis := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hB hp3 hTB hDec H hH m
  classical
  have hst := fun Ci : ℝ => C2stepThm p Cp G S hB hp3 hTB hDec H hH m Ci
  let nxt : ℝ → ℝ := fun Ci => Classical.choose (hst Ci)
  have hnxt : ∀ Ci, 0 < nxt Ci := fun Ci => (Classical.choose_spec (hst Ci)).1
  let nn : ℝ → ℕ := fun Ci => Classical.choose (Classical.choose_spec (hst Ci)).2
  have hnn := fun Ci => Classical.choose_spec (Classical.choose_spec (hst Ci)).2
  let Cs : ℕ → ℝ := fun i => Nat.rec (1 : ℝ) (fun _ c => nxt c) i
  have hCs0 : Cs 0 = 1 := rfl
  have hCsS : ∀ i, Cs (i + 1) = nxt (Cs i) := fun i => rfl
  have hCpos : ∀ i, 0 < Cs i := by
    intro i; cases i with
    | zero => rw [hCs0]; exact one_pos
    | succ i => rw [hCsS]; exact hnxt _
  refine ⟨Cs m, hCpos m, (Finset.range m).sup (fun i => nn (Cs i)), ?_⟩
  intro n hn Q Ut e hUt hiso he hind hfix
  have hAO : ∀ i, i ≤ m → ∃ U : Fin m → Fin m → S.PS, almostOrthogonalUpTo S n U e i (Cs i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
      · intro j k hk; exact absurd hk (Nat.not_lt_zero _)
      · intro k hk; exact absurd hk (Nat.not_lt_zero _)
      · intro la _ k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ i ih =>
      intro hi
      obtain ⟨U, hU⟩ := ih (by omega)
      have hle : nn (Cs i) ≤ n :=
        le_trans (Finset.le_sup (f := fun i => nn (Cs i)) (Finset.mem_range.mpr (by omega))) hn
      obtain ⟨U', -, hU'⟩ := hnn (Cs i) n hle Q Ut e hUt hiso he hind hfix i (by omega) U hU
      exact ⟨U', by rw [hCsS]; exact hU'⟩
  obtain ⟨U, h1, h2, h3⟩ := hAO m le_rfl
  refine ⟨U, fun i k => h1 i k k.isLt, fun k => h2 k k.isLt, ?_⟩
  intro la hla k
  have := h3 la hla k k.isLt
  have hf : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rwa [hf] at this

end AbsoluteGrothendieck.UniformSenBounds.Core
