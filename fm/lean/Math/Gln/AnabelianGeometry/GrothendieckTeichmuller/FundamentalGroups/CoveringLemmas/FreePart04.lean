import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart11

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

theorem fibre_free_cocycle_holds  :
    FrC := by
  intro I _ a p
  have cr : Continuous fun q : PuncturedLine a => q.1.re := by fun_prop
  have N : ∀ᶠ q in 𝓝 p, ∀ k, (a.1 k).re ≠ p.1.re → (a.1 k).re ≠ q.1.re :=
    eventually_all.2 fun k => eventually_all.2 fun h =>
      ((cr.tendsto p).eventually_ne h.symm).mono fun _ => Ne.symm
  filter_upwards [eventually_lex_lt_iff a p, N] with q l n
  have far : q.1.re ≠ p.1.re → ∀ k, (a.1 k).re ≠ q.1.re := fun h k e =>
    n k (e ▸ h) e
  rcases lt_trichotomy q.1.re p.1.re with h | h | h
  · filter_upwards [eventually_lex_lt_iff a q, (cr.tendsto q).eventually (gt_mem_nhds h)] with r m hr
    have := prefixWord_congr a _ _ fun k => m k (Or.inl (far h.ne k))
    simp [auxCountIdentity, this, lex_lt_lex_iff, h, hr]
  · have e := prefixWord_congr a _ _ fun k => l k (Or.inr h)
    filter_upwards [eventually_lex_lt_iff a q] with r m
    by_cases g : r.1.re = q.1.re
    · have := prefixWord_congr a _ _ fun k => m k (Or.inr g)
      simp [auxCountIdentity, this, e]
    · simp [auxCountIdentity, e, lex_lt_lex_iff, ← h, g]
  · filter_upwards [eventually_lex_lt_iff a q, (cr.tendsto q).eventually (lt_mem_nhds h)] with r m hr
    have := prefixWord_congr a _ _ fun k => m k (Or.inl (far h.ne' k))
    simp [auxCountIdentity, this, lex_lt_lex_iff, h.not_gt, hr.not_gt, h.ne', hr.ne']

end PadicSections.GrothendieckTeichmullerTheory.T
