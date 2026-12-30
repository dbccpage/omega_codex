import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.B3spec

section inv
variable {G X : Type} [AddCommGroup X] [Module ℂ X] (ρ : G → X →ₗ[ℂ] X)

def Inv (π : Submodule ℂ X) : Prop := ∀ g, ∀ x ∈ π, ρ g x ∈ π

theorem inv_sup {a b : Submodule ℂ X} (ha : Inv ρ a) (hb : Inv ρ b) : Inv ρ (a ⊔ b) := by
  intro g x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (ha g y hy) (hb g z hz)

theorem inv_inf {a b : Submodule ℂ X} (ha : Inv ρ a) (hb : Inv ρ b) : Inv ρ (a ⊓ b) :=
  fun g x hx => ⟨ha g x hx.1, hb g x hx.2⟩

theorem invariant_finset_sup (s : Finset (Submodule ℂ X)) (hs : ∀ a ∈ s, Inv ρ a) : Inv ρ (s.sup id) :=
  Finset.sup_induction (p := Inv ρ) (fun g x hx => by
      rw [Submodule.mem_bot] at hx; subst hx; rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ h₁ _ h₂ => inv_sup ρ h₁ h₂) hs

theorem greedy (P : Finset (Submodule ℂ X))
    (hP : ∀ a ∈ P, Inv ρ a ∧ ∀ b ≤ a, Inv ρ b → b = ⊥ ∨ b = a) :
    ∃ t ⊆ P, t.SupIndep id ∧ t.sup id = P.sup id := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, Finset.supIndep_empty _, rfl⟩
  | insert a s ha ih =>
    obtain ⟨t, hts, hti, htsup⟩ := ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
    have hInv : Inv ρ (t.sup id) := invariant_finset_sup ρ t (fun b hb => (hP b (Finset.mem_insert_of_mem (hts hb))).1)
    have haP := hP a (Finset.mem_insert_self a s)
    by_cases hd : Disjoint a (t.sup id)
    · refine ⟨insert a t, Finset.insert_subset_insert a hts, hti.insert hd, ?_⟩
      rw [Finset.sup_insert, Finset.sup_insert, htsup]
    · have h1 : a ⊓ t.sup id = a := by
        rcases haP.2 (a ⊓ t.sup id) inf_le_left (inv_inf ρ haP.1 hInv) with h | h
        · exact absurd (disjoint_iff.2 h) hd
        · exact h
      have h2 : a ≤ t.sup id := by rw [← h1]; exact inf_le_right
      refine ⟨t, hts.trans (Finset.subset_insert a s), hti, ?_⟩
      rw [Finset.sup_insert, ← htsup]
      exact (sup_eq_right.2 h2).symm
end inv

theorem finrank_biSup_le_sum {V : Type} [AddCommGroup V] [Module ℂ V] (V₀ : Submodule ℂ V) [FiniteDimensional ℂ V₀]
    {ι : Type} (W : ι → Submodule ℂ V) (hW : ∀ i, W i ≤ V₀) (s : Finset ι) :
    Module.finrank ℂ (⨆ i ∈ s, W i : Submodule ℂ V) ≤ ∑ i ∈ s, Module.finrank ℂ (W i) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [this, finrank_bot]; exact Nat.zero_le _
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hA : FiniteDimensional ℂ (W a) := Submodule.finiteDimensional_of_le (hW a)
    have hB : FiniteDimensional ℂ (⨆ i ∈ s, W i : Submodule ℂ V) :=
      Submodule.finiteDimensional_of_le (iSup₂_le fun i _ => hW i)
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem fin_sub {V : Type} [AddCommGroup V] [Module ℂ V] (V₀ : Submodule ℂ V) [FiniteDimensional ℂ V₀]
    {ι : Type} (W : ι → Submodule ℂ V) (s : Set ι) (h : V₀ ≤ ⨆ i ∈ s, W i) :
    ∃ P : Finset ι, (↑P ⊆ s) ∧ V₀ ≤ ⨆ i ∈ P, W i := by
  have hc : IsCompactElement V₀ := (Submodule.fg_iff_compact V₀).1 (Module.Finite.iff_fg.1 inferInstance)
  have h' : V₀ ≤ ⨆ j : s, W j := by
    refine h.trans (iSup₂_le fun i hi => ?_)
    exact le_iSup (fun j : s => W j) ⟨i, hi⟩
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc _ h'
  refine ⟨t.image Subtype.val, by simp, ht.trans (iSup₂_le fun j hj => ?_)⟩
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ t.image Subtype.val) => W i) j.1 (Finset.mem_image_of_mem _ hj) le_rfl

end ArtinGaloisProofs.B3spec
