import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.AlgebraicPullback

noncomputable section

open Classical

namespace PadicSections.G.Mv

open scoped IntermediateField.algebraAdjoinAdjoin

theorem CompositumTranscendenceDegree.fr {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (k₀ A B : IntermediateField K Ω) (hA : k₀ ≤ A) (x y : Ω) (hxA : x ∈ A) (hyB : y ∈ B)
    (hAx : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k₀ {x}) a)
    (hBy : ∀ b ∈ B, IsAlgebraic (IntermediateField.adjoin k₀ {y}) b)
    (hx : Transcendental k₀ x) (hy : Transcendental A y) :
    Algebra.trdeg k₀ (IntermediateField.extendScalars (hA.trans le_sup_left : k₀ ≤ A ⊔ B)) = 2 := by
  set E := IntermediateField.extendScalars (hA.trans le_sup_left : k₀ ≤ A ⊔ B) with hE
  have hxE : x ∈ E := (le_sup_left : A ≤ A ⊔ B) hxA
  have hyE : y ∈ E := (le_sup_right : B ≤ A ⊔ B) hyB
  let fΩ : Option Unit → Ω := fun o => o.elim y (fun _ => x)
  let f : Option Unit → E := fun o => o.elim ⟨y, hyE⟩ (fun _ => ⟨x, hxE⟩)
  have hfv : (E.val : E →ₐ[k₀] Ω) ∘ f = fΩ := by
    funext o; cases o <;> rfl
  let A' : IntermediateField k₀ Ω := IntermediateField.extendScalars hA
  have hXA : IntermediateField.adjoin k₀ {x} ≤ A' := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hxA
  have hyX : Transcendental (Algebra.adjoin k₀ (Set.range fun _ : Unit => x)) y := by
    rw [Set.range_const]
    exact IntermediateField.transcendental_adjoin_iff.mp
      (AlgebraicTranscendentalTransfer.transc_down hXA (show Transcendental A' y from hy))
  have hΩ : AlgebraicIndependent k₀ fΩ :=
    AlgebraicIndependent.option_iff.mpr ⟨algebraicIndependent_unique_type_iff.mpr hx, hyX⟩
  have hind : AlgebraicIndependent k₀ f := AlgebraicIndependent.of_comp E.val (by rw [hfv]; exact hΩ)
  let F2 : IntermediateField k₀ Ω := IntermediateField.adjoin k₀ (Set.range fΩ)
  have hrange : Set.range fΩ = {x, y} := by
    ext z; constructor
    · rintro ⟨o, rfl⟩; cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨some (), rfl⟩
      · exact ⟨none, rfl⟩
  have hX2 : IntermediateField.adjoin k₀ {x} ≤ F2 := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    exact IntermediateField.subset_adjoin _ _ ⟨some (), rfl⟩
  have hY2 : IntermediateField.adjoin k₀ {y} ≤ F2 := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk2 : ∀ c : K, IsAlgebraic F2 (algebraMap K Ω c) := by
    intro c
    have h1 : algebraMap K Ω c ∈ F2 :=
      (IntermediateField.algebraMap_mem k₀ c : algebraMap K Ω c ∈ k₀) |> fun h =>
        F2.algebraMap_mem ⟨_, h⟩
    have e : algebraMap K Ω c = algebraMap F2 Ω ⟨_, h1⟩ := rfl
    rw [e]; exact isAlgebraic_algebraMap _
  let AC : IntermediateField K Ω :=
    { (algebraicClosure F2 Ω).toSubfield with
      algebraMap_mem' := fun c => mem_algebraicClosure_iff.mpr (hk2 c) }
  have hAC : A ⊔ B ≤ AC := by
    refine sup_le (fun a ha => ?_) (fun b hb => ?_)
    · exact mem_algebraicClosure_iff.mpr (AlgebraicAscentPullback.alg_up hX2 (hAx a ha))
    · exact mem_algebraicClosure_iff.mpr (AlgebraicAscentPullback.alg_up hY2 (hBy b hb))
  have halgΩ : ∀ e : E, IsAlgebraic (Algebra.adjoin k₀ (Set.range fΩ)) (e : Ω) := fun e =>
    IntermediateField.isAlgebraic_adjoin_iff.mp (mem_algebraicClosure_iff.mp (show (e : Ω) ∈ algebraicClosure F2 Ω from hAC e.2))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k₀ (Set.range f)) E := by
    refine ⟨fun e => AlgebraicAscentPullback.pull E.val _ ?_⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp, hfv]
    exact halgΩ e
  have hb : IsTranscendenceBasis k₀ f :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩
  rw [← hb.cardinalMk_eq_trdeg]
  simp

end PadicSections.G.Mv
