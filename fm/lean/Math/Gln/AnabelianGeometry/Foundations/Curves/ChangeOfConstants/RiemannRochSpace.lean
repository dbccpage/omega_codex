import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.GenusReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem divisorDegreeConstantsChange_holds : DivisorDegreeConstantsChange := by
  intro k₀ k₁ F _ _ _ _ _ φ hφ D
  unfold HDiv.deg
  rw [Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  simp only [hφ]

section
variable {k₀ k₁ F : Type} [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]

private theorem riemannRochDimConstantsChange_le (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (S : Set F) : ∀ x ∈ Submodule.span k₁ S, x ∈ Submodule.span k₀ S := by
  let P : Submodule k₁ F :=
    { carrier := {x | x ∈ Submodule.span k₀ S}
      zero_mem' := (Submodule.span k₀ S).zero_mem
      add_mem' := fun {a b} ha hb => (Submodule.span k₀ S).add_mem ha hb
      smul_mem' := fun c x hx => by
        have : c • x = e.symm c • x := by
          rw [Algebra.smul_def, Algebra.smul_def, ← he, RingEquiv.apply_symm_apply]
        show c • x ∈ Submodule.span k₀ S
        rw [this]; exact Submodule.smul_mem _ _ hx }
  have : Submodule.span k₁ S ≤ P := Submodule.span_le.2 (fun x hx => Submodule.subset_span hx)
  exact fun x hx => this hx

theorem riemannRochDimConstantsChange_span (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (S : Set F) : ((Submodule.span k₀ S : Submodule k₀ F) : Set F) = (Submodule.span k₁ S : Set F) := by
  have he' : ∀ y, algebraMap k₀ F (e.symm y) = algebraMap k₁ F y := by
    intro y; rw [← he, RingEquiv.apply_symm_apply]
  ext x
  exact ⟨fun hx => riemannRochDimConstantsChange_le e.symm he' S x hx, fun hx => riemannRochDimConstantsChange_le e he S x hx⟩

theorem riemannRochDimConstantsChange_rank (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (P₀ : Submodule k₀ F) (P₁ : Submodule k₁ F) (hP : (P₀ : Set F) = P₁) :
    Module.rank k₀ P₀ = Module.rank k₁ P₁ := by
  have m1 : ∀ x : F, x ∈ P₀ → x ∈ P₁ := fun x hx => by
    have : x ∈ (P₁ : Set F) := hP ▸ hx
    exact this
  have m2 : ∀ x : F, x ∈ P₁ → x ∈ P₀ := fun x hx => by
    have : x ∈ (P₀ : Set F) := hP.symm ▸ hx
    exact this
  let j : P₀ ≃+ P₁ :=
    { toFun := fun x => ⟨x.1, m1 _ x.2⟩
      invFun := fun x => ⟨x.1, m2 _ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine rank_eq_of_equiv_equiv (fun r => e r) j e.bijective (fun r m => ?_)
  apply Subtype.ext
  show r • (m : F) = e r • (m : F)
  rw [Algebra.smul_def, Algebra.smul_def, he]

end

theorem riemannRochDimConstantsChange_holds : RiemannRochDimConstantsChange := by
  intro k₀ k₁ F _ _ _ _ _ e he φ hφ D
  have hS : {f | InL D f} = {f | InL (Finsupp.equivMapDomain φ D) f} := by
    ext f
    simp only [Set.mem_ofPred_eq, InL, Finsupp.equivMapDomain_apply]
    constructor
    · intro h W t ht
      have := h (φ.symm W) t (by
        have hW := hφ (φ.symm W)
        rw [Equiv.apply_symm_apply] at hW
        unfold IsUnif at ht ⊢; rw [← hW]; exact ht)
      have hW := hφ (φ.symm W)
      rw [Equiv.apply_symm_apply] at hW
      rw [hW]; exact this
    · intro h V t ht
      have := h (φ V) t (by unfold IsUnif at ht ⊢; rw [hφ V]; exact ht)
      rw [Equiv.symm_apply_apply, hφ V] at this
      exact this
  have hC : ((LSp D : Submodule k₀ F) : Set F) = (LSp (Finsupp.equivMapDomain φ D) : Set F) := by
    unfold LSp; rw [hS]; exact riemannRochDimConstantsChange_span e he _
  have hr := riemannRochDimConstantsChange_rank e he _ _ hC
  refine ⟨fun h1 => ?_, ?_⟩
  · exact Module.rank_lt_aleph0_iff.1 (hr ▸ Module.rank_lt_aleph0_iff.2 h1)
  · unfold Module.finrank; rw [hr]

end G
end PadicSections

end
