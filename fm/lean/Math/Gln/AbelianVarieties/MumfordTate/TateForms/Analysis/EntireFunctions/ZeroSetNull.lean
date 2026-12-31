import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

open MeasureTheory

theorem ae_ne_zero_of_entire_one_variable {G : ℂ → ℂ} (hG : Differentiable ℂ G) {z : ℂ} (h : G z ≠ 0) :
    ∀ᵐ t : ℝ, G t ≠ 0 := by
  have h1 := (mem_codiscrete'.1 (AnalyticOnNhd.preimage_zero_mem_codiscrete
    (fun w _ => hG.analyticAt w) h)).2
  have : DiscreteTopology ↑((G ⁻¹' {0}ᶜ)ᶜ) := isDiscrete_iff_discreteTopology.mp h1
  have h2 : ((G ⁻¹' {0}ᶜ)ᶜ).Countable :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact (h2.preimage ofReal_injective).measure_zero volume

theorem volume_real_zeroSet_of_entire : ∀ (n : ℕ) {F : (Fin n → ℂ) → ℂ}, Differentiable ℂ F → (∃ z, F z ≠ 0) →
    volume {x : Fin n → ℝ | F (rc x) = 0} = 0
  | 0, F, _, ⟨z, hz⟩ => by
    have : {x : Fin 0 → ℝ | F (rc x) = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hz (by rw [Subsingleton.elim z (rc x)]; exact hx)
    rw [this, measure_empty]
  | n + 1, F, hF, ⟨z, hz⟩ => by
    have hc : Differentiable ℂ
        fun p : ℂ × (Fin n → ℂ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ) := by
      refine differentiable_pi.2 fun i => Fin.cases ?_ (fun i => ?_) i
      · simpa using differentiable_fst
      · simp only [Fin.cons_succ]; fun_prop
    have hG := hF.comp hc
    let S : Set (ℝ × (Fin n → ℝ)) := {p | F (Fin.cons (p.1 : ℂ) (rc p.2)) = 0}
    have hS : MeasurableSet S := by
      have : Continuous fun p : ℝ × (Fin n → ℝ) => ((p.1 : ℂ), rc p.2) := by
        unfold rc; fun_prop
      exact (isClosed_eq (hG.continuous.comp this) continuous_const).measurableSet
    have h0 : volume S = 0 := by
      refine Measure.measure_prod_null_of_ae_null hS ?_
      have := ae_ne_zero_of_entire_one_variable (G := fun t => F (Fin.cons t (Fin.tail z)))
        (hG.comp (differentiable_id.prodMk (differentiable_const _))) (z := z 0) (by simpa using hz)
      filter_upwards [this] with t ht
      exact volume_real_zeroSet_of_entire n (F := fun y => F (Fin.cons (t : ℂ) y))
        (hG.comp ((differentiable_const _).prodMk differentiable_id)) ⟨_, ht⟩
    rw [← h0, ← (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).measure_preimage
      hS.nullMeasurableSet]
    congr 1
    ext x
    have : rc x = Fin.cons (x 0 : ℂ) (rc fun j => x j.succ) := by
      ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [rc]
    simp only [Set.mem_setOf_eq, this]
    rfl

theorem zero_set_null {F : (Fin n → ℂ) → ℂ} (hF : Differentiable ℂ F) (h : ∃ x, F (rc x) ≠ 0) :
    MeasureTheory.volume {x : Fin n → ℝ | F (rc x) = 0} = 0 :=
  volume_real_zeroSet_of_entire n hF (h.elim fun _ hx => ⟨_, hx⟩)

theorem exists_real_ne {F : (Fin n → ℂ) → ℂ} (hF : Differentiable ℂ F) (h : ∃ z, F z ≠ 0) :
    ∃ x, F (rc x) ≠ 0 := by
  by_contra hx
  have h1 := volume_real_zeroSet_of_entire n hF h
  rw [Set.eq_univ_of_forall fun x => not_not.1 (not_exists.1 hx x)] at h1
  exact (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) h1

end MumfordTateTateForms
