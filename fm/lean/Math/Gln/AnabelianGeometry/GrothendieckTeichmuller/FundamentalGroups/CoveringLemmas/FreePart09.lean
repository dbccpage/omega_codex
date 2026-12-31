import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart11

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

theorem freeness_first_lemma_of_premises (hHolNat : HolNat) (hFrC : FrC) (hHol : Hol) :
    FrU := by
  intro I _ a u v γ
  have L := fun t => (γ.continuous.tendsto t).eventually (eventually_lex_lt_iff a (γ t))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have H := (hHol _ _ _ (hFrC I a) u v γ).2 (fun s => (xp a (γ s).1)⁻¹) (fun t => ?_)
    · simpa only [Path.source, Path.target, fw, inv_inv] using H
    filter_upwards [L t] with s l
    unfold auxCountIdentity
    split_ifs with c
    · simp
    · rw [one_mul, prefixWord_congr a _ _ fun k => ?_]
      by_cases g : (a.1 k).re = (γ t).1.re
      · have : lx (a.1 k) < lx (γ t).1 := (lex_lt_lex_iff _ _).2 (Or.inr ⟨g, h t k g⟩)
        exact iff_of_true (this.trans_le (not_lt.1 c)) this
      · exact l k (Or.inl g)
  · have H := (hHol _ _ _ (hFrC I a) u v γ).2 (fun _ => 1) (fun t => ?_)
    · simpa only [fw, inv_one, mul_one] using H
    filter_upwards [L t] with s l
    unfold auxCountIdentity
    split_ifs with c
    · rw [prefixWord_congr a (γ s).1 (γ t).1 fun k => ?_]
      · simp
      by_cases g : (a.1 k).re = (γ t).1.re
      · have : lx (γ t).1 < lx (a.1 k) := (lex_lt_lex_iff _ _).2 (Or.inr ⟨g.symm, h t k g⟩)
        exact iff_of_false (c.trans this).not_gt this.not_gt
      · exact l k (Or.inl g)
    · simp

end PadicSections.GrothendieckTeichmullerTheory.T
