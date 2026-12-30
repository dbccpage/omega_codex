import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def AlgebraicElementsSubfield {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (F : IntermediateField k Ω) : IntermediateField K Ω :=
  Subfield.toIntermediateField (algebraicClosure F Ω).toSubfield (by
    intro c
    rw [IsScalarTower.algebraMap_apply K k Ω]
    show algebraMap k Ω (algebraMap K k c) ∈ algebraicClosure F Ω
    rw [mem_algebraicClosure_iff]
    have := isAlgebraic_algebraMap (R := F) (A := Ω) ⟨algebraMap k Ω (algebraMap K k c), F.algebraMap_mem _⟩
    exact this)

theorem mem_algebraicElementsSubfield {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (F : IntermediateField k Ω) (a : Ω) :
    a ∈ AlgebraicElementsSubfield (K := K) F ↔ IsAlgebraic F a := by
  show a ∈ algebraicClosure F Ω ↔ _
  exact mem_algebraicClosure_iff

theorem fl_add_le_sup_and_fl_sub_le_sup {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (y y' : T.M) :
    T.fl (y + y') ≤ T.fl y ⊔ T.fl y' ∧ T.fl (y - y') ≤ T.fl y ⊔ T.fl y' := by
  have h0 : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem
  have hn : T.fl (-y') ≤ T.fl y' := by
    have := hT.o5d 0 y'
    rw [zero_sub, h0, bot_sup_eq] at this
    exact this
  refine ⟨?_, hT.o5d y y'⟩
  have := hT.o5d y (-y')
  rw [sub_neg_eq_add] at this
  exact this.trans (sup_le_sup_left hn _)

theorem algebraicElements_htO : HtO := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y y' hy hy'
  have key : ∀ z : T.M, T.fl z ≤ T.fl y ⊔ T.fl y' → IsAlgebraicOverSimpleExtension k T τ z := by
    intro z hz a ha
    have hle : T.fl y ⊔ T.fl y' ≤ AlgebraicElementsSubfield (K := K) (IntermediateField.adjoin k {τ}) := by
      refine sup_le ?_ ?_
      · intro b hb; exact (mem_algebraicElementsSubfield _ b).2 (hy b hb)
      · intro b hb; exact (mem_algebraicElementsSubfield _ b).2 (hy' b hb)
    exact (mem_algebraicElementsSubfield _ a).1 (hle (hz ha))
  exact ⟨key _ (fl_add_le_sup_and_fl_sub_le_sup T hT y y').1, key _ (fl_add_le_sup_and_fl_sub_le_sup T hT y y').2⟩

end PadicSections.G.ZarhinThetaJacobians
