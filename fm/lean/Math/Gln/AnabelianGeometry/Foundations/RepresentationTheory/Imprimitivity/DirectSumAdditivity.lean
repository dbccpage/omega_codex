import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.EigenvalueSum

namespace PadicSections
namespace G

open Polynomial Module

variable {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]

theorem eigenspace_inf_sup_of_disjoint (f : Module.End k M) (μ : k) (Y₁ Y₂ : Submodule k M)
    (h₁ : ∀ v ∈ Y₁, f v ∈ Y₁) (h₂ : ∀ v ∈ Y₂, f v ∈ Y₂) (hd : Disjoint Y₁ Y₂) :
    f.eigenspace μ ⊓ (Y₁ ⊔ Y₂) = (f.eigenspace μ ⊓ Y₁) ⊔ (f.eigenspace μ ⊓ Y₂) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨hvE, hvY⟩ := Submodule.mem_inf.mp hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hvY
    have hE := Module.End.mem_eigenspace_iff.mp hvE
    have hz : f a - μ • a = μ • b - f b := by
      rw [map_add, smul_add] at hE
      rw [sub_eq_sub_iff_add_eq_add, hE, add_comm]
    have hz1 : f a - μ • a ∈ Y₁ := Y₁.sub_mem (h₁ a ha) (Y₁.smul_mem μ ha)
    have hz2 : f a - μ • a ∈ Y₂ := hz ▸ Y₂.sub_mem (Y₂.smul_mem μ hb) (h₂ b hb)
    have h0 : f a - μ • a = 0 := by
      have := hd.le_bot (Submodule.mem_inf.mpr ⟨hz1, hz2⟩)
      simpa using this
    have ha' : f a = μ • a := sub_eq_zero.mp h0
    have hb' : f b = μ • b := by
      rw [h0] at hz
      exact (sub_eq_zero.mp hz.symm).symm
    exact Submodule.add_mem_sup
      (Submodule.mem_inf.mpr ⟨Module.End.mem_eigenspace_iff.mpr ha', ha⟩)
      (Submodule.mem_inf.mpr ⟨Module.End.mem_eigenspace_iff.mpr hb', hb⟩)
  · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

theorem weightedEigenvalueCount_sup_of_disjoint [FiniteDimensional k M] (N : ℕ) (t : k → ℂ) (f : Module.End k M)
    (Y₁ Y₂ : Submodule k M)
    (h₁ : ∀ v ∈ Y₁, f v ∈ Y₁) (h₂ : ∀ v ∈ Y₂, f v ∈ Y₂) (hd : Disjoint Y₁ Y₂) :
    WeightedEigenvalueCount N t (Y₁ ⊔ Y₂) f = WeightedEigenvalueCount N t Y₁ f + WeightedEigenvalueCount N t Y₂ f := by
  unfold WeightedEigenvalueCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [eigenspace_inf_sup_of_disjoint f μ Y₁ Y₂ h₁ h₂ hd, ← add_mul]
  congr 1
  have hdis : Disjoint (f.eigenspace μ ⊓ Y₁) (f.eigenspace μ ⊓ Y₂) :=
    hd.mono inf_le_right inf_le_right
  have := Submodule.finrank_sup_add_finrank_inf_eq (f.eigenspace μ ⊓ Y₁) (f.eigenspace μ ⊓ Y₂)
  rw [hdis.eq_bot, finrank_bot, add_zero] at this
  exact_mod_cast this

theorem apply_mem_finsetSup_of_invariant (f : Module.End k M) {ι : Type} (s : Finset ι) (Y : ι → Submodule k M)
    (hY : ∀ i ∈ s, ∀ v ∈ Y i, f v ∈ Y i) : ∀ v ∈ s.sup Y, f v ∈ s.sup Y := by
  intro v hv
  have hle : (s.sup Y).map f ≤ s.sup Y := by
    rw [Submodule.map_le_iff_le_comap, Finset.sup_le_iff]
    intro i hi w hw
    exact Finset.le_sup (f := Y) hi (hY i hi w hw)
  exact hle ⟨v, hv, rfl⟩

theorem weightedEigenvalueCount_finsetSup_of_supIndep [FiniteDimensional k M] (N : ℕ) (t : k → ℂ) (f : Module.End k M)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (Y : ι → Submodule k M) (hs : s.SupIndep Y)
    (hY : ∀ i ∈ s, ∀ v ∈ Y i, f v ∈ Y i) :
    WeightedEigenvalueCount N t (s.sup Y) f = ∑ i ∈ s, WeightedEigenvalueCount N t (Y i) f := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    unfold WeightedEigenvalueCount
    refine Finset.sum_eq_zero (fun μ _ => ?_)
    rw [inf_bot_eq, finrank_bot]
    simp
  | insert a s ha ih =>
    have hs' : s.SupIndep Y := hs.subset (Finset.subset_insert a s)
    have hY' : ∀ i ∈ s, ∀ v ∈ Y i, f v ∈ Y i := fun i hi => hY i (Finset.mem_insert_of_mem hi)
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih hs' hY']
    apply weightedEigenvalueCount_sup_of_disjoint
    · exact hY a (Finset.mem_insert_self a s)
    · exact apply_mem_finsetSup_of_invariant f s Y hY'
    · exact hs (Finset.subset_insert a s) (Finset.mem_insert_self a s) ha

end G
end PadicSections
