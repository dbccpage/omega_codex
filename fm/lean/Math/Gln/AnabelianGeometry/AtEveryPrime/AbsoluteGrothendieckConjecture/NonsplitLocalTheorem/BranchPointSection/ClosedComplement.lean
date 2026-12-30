import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.ClosedComplement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.KummerSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.CrossedProductTopology

namespace AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)

theorem exists_open_act_eq_act_atEveryPrime (f : T.E) (z : T.KK) : ∃ W : Set (GroupCrossedProductAtEveryPrime A), IsOpen W ∧ (f : GroupCrossedProductAtEveryPrime A) ∈ W ∧
    ∀ h : T.E, (h : GroupCrossedProductAtEveryPrime A) ∈ W → T.act h z = T.act f z := by
  obtain ⟨N, U, hN, hU, hfix⟩ := T.cont z
  let W0 : Set (GroupCrossedProductAtEveryPrime A) := GroupCrossedProductAtEveryPrime.left ⁻¹' (N : Set X.F) ∩
    (fun g : GroupCrossedProductAtEveryPrime A => ((g.right : A.G1) : padicAbsGaloisGroup p)) ⁻¹' (U : Set (padicAbsGaloisGroup p))
  have hW0 : IsOpen W0 := (hN.preimage GroupCrossedProductAtEveryPrime.continuous_left).inter
    (hU.preimage (continuous_subtype_val.comp GroupCrossedProductAtEveryPrime.continuous_right))
  refine ⟨(fun g => (f : GroupCrossedProductAtEveryPrime A)⁻¹ * g) ⁻¹' W0, hW0.preimage (continuous_const.mul continuous_id), ?_, fun h hh => ?_⟩
  · show (f : GroupCrossedProductAtEveryPrime A)⁻¹ * f ∈ W0
    rw [inv_mul_cancel]; exact ⟨N.one_mem, U.one_mem⟩
  · have h1 : T.act (f⁻¹ * h) z = z := hfix (f⁻¹ * h) hh.1 hh.2
    have h2 : h = f * (f⁻¹ * h) := by group
    rw [h2, map_mul]
    change T.act f (T.act (f⁻¹ * h) z) = _
    rw [h1]
variable {s : ℕ → T.KK}

def sectionComplementSetAtEveryPrime (s : ℕ → T.KK) : Set (GroupCrossedProductAtEveryPrime A) := {g | ∃ hg : g ∈ T.E, spPAtEveryPrime T O s ⟨g, hg⟩}

theorem isClosed_sectionComplementSet_atEveryPrime : IsClosed (sectionComplementSetAtEveryPrime T O s) := by
  refine closure_subset_iff_isClosed.1 fun f hf => ?_
  have hfE : f ∈ T.E := (isClosed_tower_E₂_atEveryPrime T).closure_subset_iff.2 (fun g hg => hg.1) hf
  let fe : T.E := ⟨f, hfE⟩
  have key : ∀ z : T.KK, ∃ g : T.E, spPAtEveryPrime T O s g ∧ T.act g z = T.act fe z := fun z => by
    obtain ⟨W, hW, hfW, hact⟩ := exists_open_act_eq_act_atEveryPrime T fe z
    obtain ⟨g, hgW, hgE, hgP⟩ := mem_closure_iff.1 hf W hW hfW
    exact ⟨⟨g, hgE⟩, hgP, hact ⟨g, hgE⟩ hgW⟩
  refine ⟨hfE, fun z => ?_, fun k => ?_⟩
  · obtain ⟨g, hg, hgz⟩ := key z
    rw [← show T.act g z = T.act fe z from hgz]; exact hg.1 z
  · obtain ⟨g, hg, hgz⟩ := key (s k)
    change congruentToConstant O.1 (T.act fe (s k) / s k) 1
    rw [← hgz]; exact hg.2 k

theorem eq_of_right_eq_of_mem_sectionComplementSet_atEveryPrime (hs : ∀ k, s k ≠ 0) (huq : ∀ e : T.E, spPAtEveryPrime T O s e → (e : GroupCrossedProductAtEveryPrime A).right = 1 → e = 1)
    {g g' : GroupCrossedProductAtEveryPrime A} (hg : g ∈ sectionComplementSetAtEveryPrime T O s) (hg' : g' ∈ sectionComplementSetAtEveryPrime T O s) (hr : g.right = g'.right) : g = g' := by
  obtain ⟨hgE, hgP⟩ := hg
  obtain ⟨hgE', hgP'⟩ := hg'
  have h1 := huq (⟨g, hgE⟩⁻¹ * ⟨g', hgE'⟩) (fixesRoots_mul₂_atEveryPrime T O hs (fixesRoots_inv₂_atEveryPrime T O hs hgP) hgP') (by
    change (g⁻¹ * g').right = 1
    rw [GroupCrossedProductAtEveryPrime.mul_right, GroupCrossedProductAtEveryPrime.inv_right, hr, inv_mul_cancel])
  have h2 := congrArg Subtype.val (inv_mul_eq_one.1 h1)
  exact h2

theorem mul_mem_sectionComplementSet_atEveryPrime (hs : ∀ k, s k ≠ 0) {g g' : GroupCrossedProductAtEveryPrime A} (hg : g ∈ sectionComplementSetAtEveryPrime T O s) (hg' : g' ∈ sectionComplementSetAtEveryPrime T O s) :
    g * g' ∈ sectionComplementSetAtEveryPrime T O s := by
  obtain ⟨hgE, hgP⟩ := hg
  obtain ⟨hgE', hgP'⟩ := hg'
  exact ⟨T.E.mul_mem hgE hgE', fixesRoots_mul₂_atEveryPrime T O hs hgP hgP'⟩

theorem one_mem_sectionComplementSet_atEveryPrime (hs : ∀ k, s k ≠ 0) : (1 : GroupCrossedProductAtEveryPrime A) ∈ sectionComplementSetAtEveryPrime T O s := ⟨T.E.one_mem, fixesRoots_one₂_atEveryPrime T O hs⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
