import AlephExternal.«0.4.5.0.65.ThirteenthStep»

/-!
# AlephExternal.«0.4.5.0.62.ThirteenthCompare»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/Archive/Tfqm/Imported/GenesisOngoing/Thirteenth/Compare.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 9d9033f6c198700d8d513a576849a9d7f28c57f7e1eba7e689ba442909869e76 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisOngoing.Thirteenth.Compare
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-!
# What survives a coarser writing that forgets the relation

Under C-C1 the coarser writing is computed from the two multiplicities, not a
third relation.  The ninth's results, cost and reachability survive by the
identity on states (`Step13` as `Step9`).  The unchosen coarser reading has
two finer results that are one coarser result.
-/

namespace Seed.Thirteenth

open Seed Seed.Ninth Seed.Seventh Seed.Eighth Seed.Eleventh NDSt

theorem fewest_changes13 {g : NDSt} (hgw : g.WF) :
    Reach13 empty9 g g.size ∧ ∀ n, Reach13 empty9 g n → g.size ≤ n :=
  fewest_changes9 hgw

theorem reach13_iff {s g : NDSt} (hs : s.WF) (hg : g.WF) :
    (∃ n, Reach13 s g n) ↔ (s.T.Nonempty → g.T.Nonempty) :=
  reach9_iff hs hg

theorem results_pair13 {m m' : Seed.Seventh.NSt} (hm : m.WF) (hm' : m'.WF)
    (hT : m'.T = m.T) :
    ∃ n, Reach13 empty9 ⟨m.T, fun q => match q with | false => m.M | true => m'.M⟩ n :=
  results_pair9 hm hm' hT

theorem no_third_rel (s : NDSt) :
    (s.proj false).M = s.M false ∧ (s.proj true).M = s.M true :=
  coarse_not_assertion s

theorem no_cross_constraint :
    coarse twoBetween = coarse twoBetween.swap ∧
      twoBetween.M false (0, 0) = twoBetween.swap.M false (0, 0) ∧
      twoBetween.M true (0, 0) = twoBetween.swap.M true (0, 0) := by
  refine ⟨(coarse_swap twoBetween).symm, ?_, ?_⟩
  · simp [NDSt.swap, twoBetween]
  · simp [NDSt.swap, twoBetween]

theorem coarse_extra :
    twoBetween ≠ twoBetween.swap ∧ coarse twoBetween = coarse twoBetween.swap :=
  ⟨Ne.symm twoBetween_ne_swap, (coarse_swap twoBetween).symm⟩

theorem coarse_cost_descends (s : NDSt) : (coarse s).size = s.size :=
  size_coarse s

theorem coarse_has_term (s : NDSt) : (coarse s).T.Nonempty ↔ s.T.Nonempty := by
  simp [coarse]

theorem toNDSt (s : NDSt) : s = s := rfl

end Seed.Thirteenth
