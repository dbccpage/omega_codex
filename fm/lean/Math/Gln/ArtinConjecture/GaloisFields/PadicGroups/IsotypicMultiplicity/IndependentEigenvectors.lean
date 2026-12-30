import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.a5_e1e

section lin
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem sup_maps {ι : Type*} (sub : ι → Submodule ℂ V) (T : V →ₗ[ℂ] W) (S : Submodule ℂ W)
    (F : Finset ι) (h : ∀ j ∈ F, ∀ v ∈ sub j, T v ∈ S) : ∀ v ∈ F.sup sub, T v ∈ S := by
  have : F.sup sub ≤ S.comap T := Finset.sup_le fun j hj v hv => h j hj v hv
  exact fun v hv => this hv

theorem sup_stable {ι : Type*} (sub : ι → Submodule ℂ V) (T : V →ₗ[ℂ] V)
    (hT : ∀ j, ∀ v ∈ sub j, T v ∈ sub j) (F : Finset ι) : ∀ v ∈ F.sup sub, T v ∈ F.sup sub :=
  sup_maps sub T (F.sup sub) F fun j hj v hv => (Finset.le_sup (f := sub) hj) (hT j v hv)

theorem indep {I ι : Type*} (A : I → V →ₗ[ℂ] V) (sub : ι → Submodule ℂ V) (χ : ι → I → ℂ)
    (hsub : ∀ j, ∀ v ∈ sub j, ∀ i, A i v = χ j i • v) (χ₀ : I → ℂ) :
    ∀ F : Finset ι, (∀ j ∈ F, ∃ i, χ j i ≠ χ₀ i) → ∀ v : V, (∀ i, A i v = χ₀ i • v) →
      v ∈ F.sup sub → v = 0 := by
  intro F
  induction F using Finset.induction_on with
  | empty => intro _ v _ hvF; simpa using hvF
  | insert j F hj ih =>
    intro hF v hv hvF
    rw [Finset.sup_insert] at hvF
    obtain ⟨i₁, hi₁⟩ := hF j (Finset.mem_insert_self j F)
    let T : V →ₗ[ℂ] V := A i₁ - χ j i₁ • LinearMap.id
    have hTap : ∀ w, T w = A i₁ w - χ j i₁ • w := fun w => rfl
    have hTs : ∀ j', ∀ w ∈ sub j', T w ∈ sub j' := by
      intro j' w hw
      rw [hTap, hsub j' w hw i₁]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hw)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hvF
    have hTa : T a = 0 := by rw [hTap, hsub j a ha i₁, sub_self]
    have hTb : T b ∈ F.sup sub := sup_stable sub T hTs F b hb
    have key : (χ₀ i₁ - χ j i₁) • (a + b) = T b := by
      have : T (a + b) = (χ₀ i₁ - χ j i₁) • (a + b) := by
        rw [hTap, hv i₁, sub_smul]
      rw [← this, map_add, hTa, zero_add]
    have h0 : (χ₀ i₁ - χ j i₁) • (a + b) = 0 := by
      refine ih (fun j' hj' => hF j' (Finset.mem_insert_of_mem hj')) _ ?_ ?_
      · intro i; rw [LinearMap.map_smul, hv i, smul_comm]
      · rw [key]; exact hTb
    rcases smul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h) (Ne.symm hi₁)
    · exact h

theorem finrank_sup_le [FiniteDimensional ℂ V] {ι : Type*} (sub : ι → Submodule ℂ V) (F : Finset ι) :
    Module.finrank ℂ ↥(F.sup sub : Submodule ℂ V) ≤ ∑ j ∈ F, Module.finrank ℂ (sub j) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

end lin
end ArtinGaloisProofs.a5_e1e
