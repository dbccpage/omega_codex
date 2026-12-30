import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements
import Gln.AnabelianGeometry.Foundations.Valuations.GoodRingUnion.DirectedUnion

noncomputable section

namespace PadicSections
namespace G

open B

def GoodRingRestrictsBetweenLayers : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N N' : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → grdOneLayer N' →
  ∀ h : N ≤ N', ∀ gN gN' : ℤ, 1 ≤ gN → 1 ≤ gN' → grdOneGen (k₁ := k₁) N gN → grdOneGen (k₁ := k₁) N' gN' →
  ∀ w' : ValuationSubring N', grdOneGood (grdOneIota (k₁ := k₁) N') O w' gN' →
    grdOneGood (grdOneIota (k₁ := k₁) N) O (w'.comap (IntermediateField.inclusion h).toRingHom) gN

theorem grdOne2UnionGlue_gen_unique {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    {N : IntermediateField L M} {g g' : ℤ} (h : grdOneGen (k₁ := k₁) N g) (h' : grdOneGen (k₁ := k₁) N g') :
    g = g' := by
  unfold grdOneGen at h h'
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  exact grdOne2R5_genus_unique h h'

theorem grdOne2Union_of (hExh : TowerExhaustedByFiniteLayers) (hCof : PositiveGenusLayersCofinal) (hR5 : GaloisLayerUniqueGoodReduction)
    (hRes : GoodRingRestrictsBetweenLayers) : ExistsRingGoodOnPositiveGenusLayers := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn
  have cof := hCof hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn
  have r5 := hR5 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn
  have res := hRes hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn
  let T := twT k₁ L A l (Set.range S)
  let P : IntermediateField L T → Prop := fun N =>
    grdOneLayer N ∧ ∃ g' : ℤ, 1 ≤ g' ∧ grdOneGen (k₁ := k₁) N g'
  classical
  let w : ∀ N : IntermediateField L T, ValuationSubring N := fun N =>
    if h : P N then (r5 N h.1 h.2.choose h.2.choose_spec.1 h.2.choose_spec.2).exists.choose else ⊤
  have hw : ∀ N (h : P N) (gN : ℤ), grdOneGen (k₁ := k₁) N gN →
      grdOneGood (grdOneIota (k₁ := k₁) N) O (w N) gN := by
    intro N h gN hg
    have e : gN = h.2.choose := grdOne2UnionGlue_gen_unique hg h.2.choose_spec.2
    subst e
    have := (r5 N h.1 h.2.choose h.2.choose_spec.1 h.2.choose_spec.2).exists.choose_spec
    simp only [w, dif_pos h]
    exact this
  have hcov : ∀ x : T, ∃ N, P N ∧ x ∈ N := by
    intro x
    obtain ⟨N, hN, hx⟩ := hExh k₁ L A l (Set.range S) x
    obtain ⟨N', hN', hle, g', hg', hgen⟩ := cof N hN
    exact ⟨N', ⟨hN', g', hg', hgen⟩, hle hx⟩
  have hdir : ∀ N₁ N₂, P N₁ → P N₂ → ∃ N₃, P N₃ ∧ N₁ ≤ N₃ ∧ N₂ ≤ N₃ := by
    intro N₁ N₂ h₁ h₂
    haveI := h₁.1.1; haveI := h₁.1.2; haveI := h₂.1.1; haveI := h₂.1.2
    have hl : grdOneLayer (N₁ ⊔ N₂) := ⟨inferInstance, inferInstance⟩
    obtain ⟨N', hN', hle, g', hg', hgen⟩ := cof _ hl
    exact ⟨N', ⟨hN', g', hg', hgen⟩, le_trans le_sup_left hle, le_trans le_sup_right hle⟩
  have hcomp : ∀ N N' (h : N ≤ N'), P N → P N' →
      (w N').comap (IntermediateField.inclusion h).toRingHom = w N := by
    intro N N' h hN hN'
    obtain ⟨g₁, hg₁, hgen₁⟩ := hN.2
    obtain ⟨g₂, hg₂, hgen₂⟩ := hN'.2
    have a := res N N' hN.1 hN'.1 h g₁ g₂ hg₁ hg₂ hgen₁ hgen₂ (w N') (hw N' hN' g₂ hgen₂)
    exact (r5 N hN.1 g₁ hg₁ hgen₁).unique a (hw N hN g₁ hgen₁)
  obtain ⟨W, hW⟩ := grdOne2UnionVal_exists P w hcov hdir hcomp
  refine ⟨W, ?_, ?_⟩
  · intro c
    obtain ⟨N, hN, -⟩ := hcov 0
    obtain ⟨g₁, -, hgen₁⟩ := hN.2
    obtain ⟨hov, -⟩ := hw N hN g₁ hgen₁
    have hm : algebraMap L T (algebraMap k₁ L c) ∈ N := N.algebraMap_mem _
    have e1 : algebraMap L T (algebraMap k₁ L c) ∈ W ↔
        (⟨_, hm⟩ : N) ∈ W.comap N.val.toRingHom := by
      rw [ValuationSubring.mem_comap]; rfl
    rw [e1, hW N hN]
    exact hov c
  · intro N hN gN hg hgen
    rw [hW N ⟨hN, gN, hg, hgen⟩]
    exact hw N ⟨hN, gN, hg, hgen⟩ gN hgen

end G
end PadicSections
