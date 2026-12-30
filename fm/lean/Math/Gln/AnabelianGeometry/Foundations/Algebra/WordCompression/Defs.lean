import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.LineElements
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Annihilator
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.BetaOnLines

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X))

include hA in
theorem polyWordOperator_comp_mem_wordImageLattice (w : List (SiV X)) : ∀ y ∈ WordImageLattice X om j u,
    ((PolyWordOperator X om (j + 1) u).comp (PolyWordOperator X om (j + 1) w)) y ∈ WordImageLattice X om j u := by
  intro y hy
  exact ⟨_, polyWordOperator_L X om hA _ _ _ (mem_lattice_of_mem_wordImageLattice X om hA j u y hy), rfl⟩

def WordCompression (w : List (SiV X)) : Module.End (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j u) :=
  ((PolyWordOperator X om (j + 1) u).comp (PolyWordOperator X om (j + 1) w)).restrict (polyWordOperator_comp_mem_wordImageLattice X om hA j u w)

theorem coe_wordCompression_apply (w : List (SiV X)) (y : WordImageLattice X om j u) :
    (WordCompression X om hA j u w y : (BaseWittLevelRing X om (j + 1))[X]) = PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) w y) := rfl

theorem wordCompression_nil (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x) :
    WordCompression X om hA j u [] = 1 := by
  refine LinearMap.ext (fun y => Subtype.ext ?_)
  rw [coe_wordCompression_apply]
  show PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) [] y) = y
  have : PolyWordOperator X om (j + 1) [] = 1 := rfl
  rw [this, Module.End.one_apply]
  exact polyWordOperator_eq_self_of_mem_wordImageLattice X om j u hE _ y.2

theorem wordCompression_mul (w w' : List (SiV X)) :
    WordCompression X om hA j u w * WordCompression X om hA j u w' = WordCompression X om hA j u (w' ++ u ++ w) := by
  refine LinearMap.ext (fun y => Subtype.ext ?_)
  rw [Module.End.mul_apply, coe_wordCompression_apply, coe_wordCompression_apply, coe_wordCompression_apply, polyWordOperator_append, polyWordOperator_append]
  rfl

def GapWordCompressions (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
    (hug : ∀ d ∈ u, d ∈ GapLetters X) : Submonoid (Module.End (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j u)) where
  carrier := {f | ∃ w : List (SiV X), (∀ d ∈ w, d ∈ GapLetters X) ∧ f = WordCompression X om hA j u w}
  mul_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    refine ⟨w' ++ u ++ w, ?_, wordCompression_mul X om hA j u w w'⟩
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · exact hw' d hd
    · exact hug d hd
    · exact hw d hd
  one_mem' := ⟨[], by simp, (wordCompression_nil X om hA j u hE).symm⟩

variable (hX : SrcAx p X)
include hX

omit hA in
theorem polyWordOperator_one_mem_spanXXSq (w : List (SiV X)) : ∀ z ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 w z ∈ SpanXXSq (BaseWittLevelRing X om 1) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  induction w using List.reverseRecOn with
  | nil => intro z hz; exact hz
  | append_singleton w d ih =>
    intro z hz
    rw [polyWordOperator_append, polyWordOperator_single, Module.End.mul_apply, letterOperator_levelOne_eq_contract X hX om]
    exact contractLetter_mem_spanXXSq _ (by linarith [h.q3]) (d 0).isLt (d 1).isLt (d 2).isLt (ih z hz)

theorem psiIterate_wordCompression (hu : u ≠ [])
    (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
      PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
    (hS1 : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))
    (hid1 : ∀ z ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 u z = z)
    (w : List (SiV X)) (y : WordImageLattice X om j u) :
    PsiIterate X om j (WordCompression X om hA j u w y) = PolyWordOperator X om 1 w (PsiIterate X om j y) := by
  rw [coe_wordCompression_apply, psiIterate_polyWordOperator X om hA j, psiIterate_polyWordOperator X om hA j]
  exact hid1 _ (polyWordOperator_one_mem_spanXXSq X om hX w _ (psiIterate_mem_spanXXSq X om hA j u hu hE hS1 _ y.2))

end Hzk
end G
end PadicSections
