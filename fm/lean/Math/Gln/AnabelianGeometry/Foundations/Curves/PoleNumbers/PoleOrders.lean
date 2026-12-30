import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension

noncomputable section

namespace PadicSections
namespace G
namespace PoleOrderAtPlace

open B

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

abbrev PlaceMultipleDivisor₄ (c : HPlace k F) (j : ℤ) : HDiv k F := j • Finsupp.single c 1

open Classical in
theorem smul_single_apply (c V : HPlace k F) (j : ℤ) :
    ((j • Finsupp.single c (1 : ℤ) : HDiv k F)) V = if c = V then j else 0 := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]

theorem Dj_eq_single (c : HPlace k F) (j : ℤ) : PlaceMultipleDivisor₄ c j = Finsupp.single c j := by
  rw [PlaceMultipleDivisor₄, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mono (c : HPlace k F) {i j : ℤ} (h : i ≤ j) : LSp (PlaceMultipleDivisor₄ c i) ≤ LSp (PlaceMultipleDivisor₄ c j) := by
  apply riemannRochSpace_mono₇
  intro V
  rw [smul_single_apply, smul_single_apply]
  split_ifs <;> omega

theorem poleEx_ne_zero {c : HPlace k F} {j : ℕ} {f : F} (h : HR.PoleEx c j f) : f ≠ 0 := by
  rintro rfl; exact h.2 (Submodule.zero_mem _)

theorem poleEx_unique {c : HPlace k F} {i j : ℕ} {f : F} (hi : HR.PoleEx c i f)
    (hj : HR.PoleEx c j f) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (mono c (by omega : (i : ℤ) ≤ (j : ℤ) - 1) hi.1) hj.2
  · exact h
  · exact absurd (mono c (by omega : (j : ℤ) ≤ (i : ℤ) - 1) hj.1) hi.2

theorem mem_of_ne (hF : IsFunField k F) {c V : HPlace k F} {j : ℤ} {f : F}
    (hf : f ∈ LSp (PlaceMultipleDivisor₄ c j)) (hV : V ≠ c) : f ∈ V.1 := by
  obtain ⟨-, hu, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨t, ht⟩ := hu V
  have h := (mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [smul_single_apply, if_neg (Ne.symm hV), neg_zero, zpow_zero] at h
  exact (V.1.valuation_le_one_iff f).1 h

theorem exists_mem_of_reg (hF : IsFunField k F) (c : HPlace k F) {f : F}
    (hf : ∀ V : HPlace k F, V ≠ c → f ∈ V.1) : ∃ n : ℕ, f ∈ LSp (PlaceMultipleDivisor₄ c n) := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hF
  by_cases h0 : f = 0
  · exact ⟨0, by rw [h0]; exact Submodule.zero_mem _⟩
  obtain ⟨D, hD⟩ := hdiv f h0
  refine ⟨(-D c).toNat, mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_⟩
  rw [smul_single_apply]
  split_ifs with hcV
  · subst hcV
    rw [hD c t ht, PadicSections.G.ResidueValueDivisor.zpow_unif_le_iff ht]
    omega
  · rw [neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff f).2 (hf V (Ne.symm hcV))

theorem finrank_step (hF : IsFunField k F) (c : HPlace k F) (j : ℤ) :
    Module.finrank k (LSp (PlaceMultipleDivisor₄ c j)) ≤ Module.finrank k (LSp (PlaceMultipleDivisor₄ c (j - 1))) + 1 := by
  have h := PadicSections.V.finrank_add_single_le_succ PadicSections.V.CBaseT_base PadicSections.V.laurentExpansion_at_places hF (PlaceMultipleDivisor₄ c (j - 1)) c
  have e : PlaceMultipleDivisor₄ c (j - 1) + Finsupp.single c 1 = PlaceMultipleDivisor₄ c j := by
    rw [Dj_eq_single, Dj_eq_single, ← Finsupp.single_add, sub_add_cancel]
  rwa [e] at h

theorem lead (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) {c : HPlace k F} {j : ℕ}
    {f f' : F} (hf : HR.PoleEx c j f) (hf' : HR.PoleEx c j f') :
    ∃ a : k, f - algebraMap k F a * f' ∈ LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) := by
  have hU : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c (j : ℤ))) := (hg.1 _).1
  have hWU : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ≤ LSp (PlaceMultipleDivisor₄ c (j : ℤ)) := mono c (by omega)
  have hlt : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) < LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} :=
    lt_of_le_of_ne le_sup_left (fun h => hf'.2 (by
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f')))
  have hle : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} ≤ LSp (PlaceMultipleDivisor₄ c (j : ℤ)) :=
    sup_le hWU ((Submodule.span_singleton_le_iff_mem _ _).2 hf'.1)
  have hS : FiniteDimensional k ↥(LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'}) :=
    Submodule.finiteDimensional_of_le hle
  have heq : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} = LSp (PlaceMultipleDivisor₄ c (j : ℤ)) := by
    by_contra hne
    have h1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    have h4 := finrank_step hF c (j : ℤ)
    omega
  have hfm : f ∈ LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} := by rw [heq]; exact hf.1
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hfm
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨a, ?_⟩
  rw [← Algebra.smul_def, add_sub_cancel_right]; exact hw

theorem poleEx_add {c : HPlace k F} {j : ℕ} {f h : F} (hf : HR.PoleEx c j f)
    (hh : h ∈ LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1))) : HR.PoleEx c j (f + h) := by
  refine ⟨Submodule.add_mem _ hf.1 (mono c (by omega) hh), fun h1 => hf.2 ?_⟩
  have := Submodule.sub_mem _ h1 hh
  rwa [add_sub_cancel_right] at this

theorem poleEx_smul {c : HPlace k F} {j : ℕ} {f : F} (hf : HR.PoleEx c j f) {a : k} (ha : a ≠ 0) :
    HR.PoleEx c j (algebraMap k F a * f) := by
  refine ⟨?_, fun h1 => hf.2 ?_⟩
  · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ a hf.1
  · have := Submodule.smul_mem _ a⁻¹ h1
    rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at this

end PoleOrderAtPlace
end G
end PadicSections
