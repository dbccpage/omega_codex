import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.Fin.Tuple.Sort
set_option autoImplicit false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DiagonalConjugationMeasure

variable {A : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] (μ : Measure A) [SigmaFinite μ]
  [μ.IsAddLeftInvariant]

theorem shear_fin : ∀ (n : ℕ) (f : (Fin n → A) → Fin n → A), Measurable f →
    (∀ i b b', (∀ j, i < j → b j = b' j) → f b i - b i = f b' i - b' i) →
    MeasurePreserving f (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)
  | 0, f, _, _ => by
    have : f = id := funext fun v => Subsingleton.elim _ _
    rw [this]; exact MeasurePreserving.id _
  | n + 1, f, hf, hd => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hc : Measurable fun t : Fin n → A => (Fin.cons 0 t : Fin (n + 1) → A) := by
      refine measurable_pi_iff.2 fun i => ?_
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact measurable_const
      | succ j => simp only [Fin.cons_succ]; exact measurable_pi_apply j
    set g : (Fin n → A) → Fin n → A := fun t i => f (Fin.cons 0 t) i.succ
    have hg : Measurable g := measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (hf.comp hc)
    have ih := shear_fin n g hg (fun i b b' h => by
      have := hd i.succ (Fin.cons 0 b) (Fin.cons 0 b') (fun j hj => by
        induction j using Fin.cases with
        | zero => simp
        | succ l => simpa using h l (Fin.succ_lt_succ_iff.1 hj))
      simpa [g] using this)
    set φ : (Fin n → A) → A := fun t => f (Fin.cons 0 t) 0
    have hφ : Measurable φ := (measurable_pi_apply _).comp (hf.comp hc)
    have hsk : MeasurePreserving (fun p : (Fin n → A) × A => (g p.1, φ p.1 + p.2))
        ((Measure.pi fun _ => μ).prod μ) ((Measure.pi fun _ => μ).prod μ) :=
      ih.skew_product ((hφ.comp measurable_fst).add measurable_snd)
        (Filter.Eventually.of_forall fun v => (measurePreserving_add_left μ _).map_eq)
    have hmid : MeasurePreserving (fun p : A × (Fin n → A) => (φ p.2 + p.1, g p.2))
        (μ.prod (Measure.pi fun _ => μ)) (μ.prod (Measure.pi fun _ => μ)) :=
      (Measure.measurePreserving_swap.comp hsk).comp Measure.measurePreserving_swap
    have hfun : f = e.symm ∘ (fun p : A × (Fin n → A) => (φ p.2 + p.1, g p.2)) ∘ e := by
      funext v i
      have hv : ∀ j : Fin (n + 1), 0 < j → v j = (Fin.cons 0 (Fin.tail v) : Fin (n + 1) → A) j := fun j hj => by
        induction j using Fin.cases with
        | zero => exact absurd hj (lt_irrefl _)
        | succ l => simp [Fin.tail]
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp only [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.coe_mk, Fin.insertNthEquiv,
        Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.removeNth_zero, Fin.insertNth_zero']
      induction i using Fin.cases with
      | zero =>
        have := hd 0 v _ hv
        simp only [Fin.cons_zero, sub_zero] at this
        simp only [Fin.cons_zero, φ]
        rw [← this, sub_add_cancel]
      | succ l =>
        have := hd l.succ v _ (fun j hj => hv j ((Fin.succ_pos l).trans hj))
        simp only [Fin.cons_succ, Fin.tail, sub_left_inj] at this
        simp only [Fin.cons_succ, g]
        exact this
    rw [hfun]
    exact (he.symm _).comp (hmid.comp he)

theorem shear_rank {ι : Type} [Fintype ι] (rk : ι → ℕ) (f : (ι → A) → ι → A) (hf : Measurable f)
    (hd : ∀ i b b', (∀ j, rk i < rk j → b j = b' j) → f b i - b i = f b' i - b' i) :
    MeasurePreserving f (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  set e0 := Fintype.equivFin ι
  set σ := Tuple.sort (rk ∘ e0.symm)
  have hmono : Monotone ((rk ∘ e0.symm) ∘ σ) := Tuple.monotone_sort _
  set e : ι ≃ Fin (Fintype.card ι) := e0.trans σ.symm
  set E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => A) e
  have hE : MeasurePreserving E (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => μ) e
  have ha : ∀ b i, E b (e i) = b i := fun b i => by
    simp only [E, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (P := fun _ => A) e b i
  have hs : ∀ b i, E.symm b i = b (e i) := fun b i => by
    conv_rhs => rw [← E.apply_symm_apply b, ha]
  have h := shear_fin μ _ (E ∘ f ∘ E.symm) (E.measurable.comp (hf.comp E.symm.measurable))
    (fun i b b' h => by
      obtain ⟨i, rfl⟩ := e.surjective i
      simp only [Function.comp_apply, ha]
      rw [← hs b i, ← hs b' i]
      refine hd i _ _ fun j hj => ?_
      rw [hs, hs]
      refine h _ (lt_of_not_ge fun hle => ?_)
      have := hmono hle
      simp [e] at this
      omega)
  have e2 : f = E.symm ∘ (E ∘ f ∘ E.symm) ∘ E := by
    funext b
    simp
  rw [e2]
  exact (hE.symm _).comp (h.comp hE)

end ArtinGaloisProofs.DiagonalConjugationMeasure
