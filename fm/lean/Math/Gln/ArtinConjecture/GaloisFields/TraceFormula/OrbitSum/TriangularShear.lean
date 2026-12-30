import Mathlib.MeasureTheory.Constructions.Pi
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.MeasureTheory.Group.Measure
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, AddGroup (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableAdd₂ (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsAddLeftInvariant]

theorem measurePreserving_update_add (i : ι) (F : (∀ j, X j) → X i) (hF : Measurable F) (hd : ∀ x x', (∀ j, j ≠ i → x j = x' j) → F x = F x') :
    MeasurePreserving (fun x => Function.update x i (F x + x i)) (Measure.pi μ) (Measure.pi μ) := by
  let p : ι → Prop := fun j => j ≠ i
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  have he := measurePreserving_piEquivPiSubtypeProd μ p
  let c : (∀ j : Subtype p, X j) → ∀ j : {j // ¬ p j}, X j := fun r j =>
    Function.update (fun _ => 0) i (F (e.symm (r, 0))) j.1
  have hcm : Measurable c := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun j => ?_
    obtain ⟨j, hj⟩ := j
    have hj' : j = i := not_not.1 hj
    subst hj'
    simp only [c, Function.update_self]
    exact hF.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  let V : (∀ j : Subtype p, X j) × (∀ j : {j // ¬ p j}, X j) → (∀ j : Subtype p, X j) × (∀ j : {j // ¬ p j}, X j) :=
    fun q => (q.1, c q.1 + q.2)
  have hV : MeasurePreserving V ((Measure.pi fun j : Subtype p => μ j).prod (Measure.pi fun j : {j // ¬ p j} => μ j))
      ((Measure.pi fun j : Subtype p => μ j).prod (Measure.pi fun j : {j // ¬ p j} => μ j)) := by
    refine MeasurePreserving.skew_product (f := id) (g := fun r s => c r + s) (MeasurePreserving.id _) ?_ ?_
    · exact CompatibilityTheory.measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp (hcm.comp measurable_fst)).add
        ((measurable_pi_apply j).comp measurable_snd)
    · exact Filter.Eventually.of_forall fun r => map_add_left_eq_self _ (c r)
  have key : (fun x => Function.update x i (F x + x i)) = e.symm ∘ V ∘ e := by
    funext x
    apply e.injective
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    have hFx : F (e.symm ((e x).1, 0)) = F x := by
      apply hd; intro j hj
      change (Equiv.piEquivPiSubtypeProd p X).symm ((e x).1, 0) j = x j
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hj]; rfl
    ext j
    · obtain ⟨j, hj⟩ := j
      simp [e, V, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, Function.update_of_ne hj]
    · obtain ⟨j, hj⟩ := j
      have hj' : j = i := not_not.1 hj
      subst hj'
      simp [e, V, c, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      exact hd _ _ fun l hl => by simp [p, hl]
  rw [key]
  exact he.symm.comp (hV.comp he)

def shA (ht : ι → ℕ) (f : ∀ i, (∀ j, X j) → X i) (A : Finset ι) (x : ∀ j, X j) : ∀ j, X j :=
  fun j => if j ∈ A then f j x + x j else x j

theorem shear_mp (ht : ι → ℕ) (f : ∀ i, (∀ j, X j) → X i) (hf : ∀ i, Measurable (f i))
    (hdep : ∀ i x x', (∀ j, ht j < ht i → x j = x' j) → f i x = f i x') :
    MeasurePreserving (fun x i => f i x + x i) (Measure.pi μ) (Measure.pi μ) := by
  have main : ∀ n, ∀ A : Finset ι, A.card = n → MeasurePreserving (shA ht f A) (Measure.pi μ) (Measure.pi μ) := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Finset.card_eq_zero] at hA; subst hA
      have : shA ht f ∅ = id := by funext x j; simp [shA]
      rw [this]; exact MeasurePreserving.id _
    | succ n ih =>
      intro A hA
      have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image A ht hne
      have h1 := ih (A.erase i₀) (by rw [Finset.card_erase_of_mem hi₀]; omega)
      have h2 := measurePreserving_update_add μ i₀ (f i₀) (hf i₀) (fun x x' h => hdep i₀ x x' fun j hj => h j (by rintro rfl; omega))
      have key : shA ht f A = shA ht f (A.erase i₀) ∘ fun x => Function.update x i₀ (f i₀ x + x i₀) := by
        funext x j
        simp only [shA, Function.comp_apply, Finset.mem_erase]
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · rw [Function.update_of_ne hj]
          by_cases hjA : j ∈ A
          · simp only [hj, hjA, ne_eq, not_false_eq_true, and_self, if_true]
            congr 1
            apply hdep; intro l hl
            by_cases hl0 : l = i₀
            · subst hl0; have := hmax j hjA; omega
            · rw [Function.update_of_ne hl0]
          · simp [hjA]
      rw [key]; exact h1.comp h2
  have := main _ Finset.univ rfl
  have e : shA ht f Finset.univ = fun x i => f i x + x i := by funext x i; simp [shA]
  rwa [e] at this
end ArtinGaloisProofs.OrbitalDecomposition
