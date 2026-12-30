import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Defs
set_option autoImplicit false
open scoped ContDiff
open Filter
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ι → E → ℝ}

theorem Wd_deg0 (t : Fin 1 → ι) (x : E) (v : Fin 0 → E) : ElementaryWhitneyForm φ 0 t x v = φ (t 0) x := by
  simp [ElementaryWhitneyForm, WedgeOfDifferentials]

theorem Wd_supp (n : ℕ) (t : Fin (n + 1) → ι) (x : E) (h : ElementaryWhitneyForm φ n t x ≠ 0) (i : Fin (n + 1)) (V : Set E)
    (hV : V ∈ nhds x) : ∃ y ∈ V, φ (t i) y ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  exact h (Wd_ev n t x ⟨i, Filter.mem_of_superset hV fun y hy => hc y hy⟩).self_of_nhds

variable {s : Set E} (hs : IsOpen s) (hφ : ∀ g, ContDiffOn ℝ ∞ (φ g) s)
include hs hφ

theorem Ps_basic (hE : ∀ g, ∀ x ∈ s, fderiv ℝ (φ g) x x = 0) :
    ∀ (m : ℕ) (t : Fin m → ι), ∀ x ∈ s, ∀ (v : Fin m → E) (i : Fin m), v i = x → WedgeOfDifferentials φ m t x v = 0
  | 0, _, _, _, _, i, _ => i.elim0
  | m + 1, t, x, hx, v, i, hv => by
    rw [Ps_wedge hs hφ m t hx v]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj; rw [hv, hE _ x hx]; simp
    · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      rw [Ps_basic hE m (Fin.tail t) x hx (j.removeNth v) i' (by simp [Fin.removeNth, hi', hv])]
      simp

theorem Ps_nat {φ' : ι → E → ℝ} (hφ' : ∀ g, ContDiffOn ℝ ∞ (φ' g) s) (A : E →L[ℝ] E) (π : ι → ι)
    (hA : ∀ x ∈ s, A x ∈ s) (hπ : ∀ g, ∀ x ∈ s, φ' (π g) (A x) = φ g x) :
    ∀ (m : ℕ) (t : Fin m → ι), ∀ x ∈ s, ∀ v : Fin m → E,
      WedgeOfDifferentials φ' m (π ∘ t) (A x) (fun i => A (v i)) = WedgeOfDifferentials φ m t x v
  | 0, _, _, _, _ => by simp [WedgeOfDifferentials]
  | m + 1, t, x, hx, v => by
    rw [Ps_wedge hs hφ' m (π ∘ t) (hA x hx), Ps_wedge hs hφ m t hx v]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hD : fderiv ℝ (φ' (π (t 0))) (A x) (A (v j)) = fderiv ℝ (φ (t 0)) x (v j) := by
      have he : φ (t 0) =ᶠ[nhds x] (φ' (π (t 0))) ∘ A := by
        filter_upwards [hs.mem_nhds hx] with y hy using (hπ (t 0) y hy).symm
      have hd : DifferentiableAt ℝ (φ' (π (t 0))) (A x) :=
        ((hφ' _).contDiffAt (hs.mem_nhds (hA x hx))).differentiableAt (by simp)
      rw [he.fderiv_eq, fderiv_comp x hd A.differentiableAt, A.fderiv]
      rfl
    have hP := Ps_nat hφ' A π hA hπ m (Fin.tail t) x hx (j.removeNth v)
    simp only [Function.comp_apply] at hD ⊢
    rw [hD]
    congr 2

theorem exists_finset_sum_fderiv_eq_zero (hl : ∀ x ∈ s, ∃ V ∈ nhds x, {g | ∃ y ∈ V, φ g y ≠ 0}.Finite) (h1 : ∀ x ∈ s, ∑ᶠ g, φ g x = 1)
    {x : E} (hx : x ∈ s) :
    ∃ F : Finset ι, (∀ g ∉ F, φ g =ᶠ[nhds x] fun _ => 0) ∧ ∑ g ∈ F, fderiv ℝ (φ g) x = 0 := by
  obtain ⟨V, hV, hf⟩ := hl x hx
  refine ⟨hf.toFinset, fun g hg => ?_, ?_⟩
  · filter_upwards [hV] with y hy
    by_contra h
    exact hg (hf.mem_toFinset.2 ⟨y, hy, h⟩)
  · have hd : ∀ g ∈ hf.toFinset, DifferentiableAt ℝ (φ g) x := fun g _ =>
      ((hφ g).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
    rw [← fderiv_fun_sum hd]
    have he : (fun y => ∑ g ∈ hf.toFinset, φ g y) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [hV, hs.mem_nhds hx] with y hy hys
      rw [← h1 y hys]
      refine (finsum_eq_sum_of_support_subset _ fun g hg => ?_).symm
      rw [Set.Finite.coe_toFinset]
      exact ⟨y, hy, hg⟩
    rw [he.fderiv_eq]
    simp

end ArtinGaloisProofs.WhitneyFormSplit
