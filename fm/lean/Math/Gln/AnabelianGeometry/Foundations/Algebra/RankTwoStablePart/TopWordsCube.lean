import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.TopLetterCube
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.BetaOnLines

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p)

theorem lattice_one_eq_degreeLT_four : (TargetPolynomialModel X om).L 1 = degreeLT (BaseWittLevelRing X om 1) 4 := by
  show degreeLT _ (3 * qq X ^ (1 - 1) + 1) = _
  norm_num

theorem mem_lattice_one_of_natDegree_le_three (x : (BaseWittLevelRing X om 1)[X]) (hx : x.natDegree ≤ 3) : x ∈ (TargetPolynomialModel X om).L 1 := by
  rw [lattice_one_eq_degreeLT_four]
  exact mem_degreeLT.2 (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hx))

include hX

theorem spanXXSq_le_lattice_one : SpanXXSq (BaseWittLevelRing X om 1) ≤ (TargetPolynomialModel X om).L 1 := by
  haveI := nontrivial_Wv_one X hX om
  rw [lattice_one_eq_degreeLT_four]; exact spanXXSq_le_degreeLT_four

theorem polyWordOperator_surjOn_spanXXSq : ∀ v : List (SiV X), (∀ d ∈ v, d ∈ GapLetters X) →
    ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1), ∃ z ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 v z = y := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  intro v
  induction v using List.reverseRecOn with
  | nil => intro _ y hy; exact ⟨y, hy, by simp [PolyWordOperator]⟩
  | append_singleton v d ih =>
    intro hv y hy
    have bij := letter_bijOn_spanXXSq (T := TVk X om 1) h (letterOperator_levelOne_eq_contract X hX om) d (hv d (by simp))
    obtain ⟨w, hw, rfl⟩ := bij.surjOn hy
    obtain ⟨z, hz, rfl⟩ := ih (fun d' hd' => hv d' (List.mem_append_left _ hd')) w hw
    exact ⟨z, hz, by rw [polyWordOperator_append, polyWordOperator_single, Module.End.mul_apply]⟩

theorem polyWordOperator_mem_spanXXSq : ∀ v : List (SiV X),
    ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 v y ∈ SpanXXSq (BaseWittLevelRing X om 1) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  intro v
  induction v using List.reverseRecOn with
  | nil => intro y hy; simpa [PolyWordOperator] using hy
  | append_singleton v d ih =>
    intro y hy
    rw [polyWordOperator_append, polyWordOperator_single, Module.End.mul_apply]
    exact letter_mapsTo_spanXXSq (TVk X om 1) h (letterOperator_levelOne_eq_contract X hX om) d _ (ih y hy)

theorem polyWordOperator_X_cube_sub_mem_spanXXSq : ∀ v : List (SiV X),
    (∀ d ∈ v, (d 0).val = qq X - 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1) →
    PolyWordOperator X om 1 v (Polynomial.X ^ 3) - Polynomial.X ^ 3 ∈ SpanXXSq (BaseWittLevelRing X om 1) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  haveI := nontrivial_Wv_one X hX om
  have hq := h.q3
  intro v
  induction v using List.reverseRecOn with
  | nil => intro _; simp [PolyWordOperator]
  | append_singleton v d ih =>
    intro hv
    obtain ⟨d0, d1, d2⟩ := hv d (by simp)
    have ih' := ih (fun d' hd' => hv d' (List.mem_append_left _ hd'))
    rw [polyWordOperator_append, polyWordOperator_single, Module.End.mul_apply]
    have e : TVk X om 1 d (PolyWordOperator X om 1 v (Polynomial.X ^ 3)) - Polynomial.X ^ 3 =
        (TVk X om 1 d (Polynomial.X ^ 3) - Polynomial.X ^ 3) +
          TVk X om 1 d (PolyWordOperator X om 1 v (Polynomial.X ^ 3) - Polynomial.X ^ 3) := by
      rw [map_sub]; ring
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · rw [letterOperator_levelOne_eq_contract X hX om, d0, d1, d2]
      exact cubicOperator_X_cube_sub_mem _ (by omega)
    · rw [letterOperator_levelOne_eq_contract X hX om]
      exact contractLetter_mem_spanXXSq _ (by omega) (d 0).isLt (d 1).isLt (d 2).isLt ih'

end Hzk
end G
end PadicSections
