import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfConstants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isDivOf_principalDivisor (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {a : K}
    (ha : a ≠ 0) : B.IsDivOf ka K a (dvF ka a) := by
  have h := hd a ha
  unfold dvF
  rw [dif_pos h]
  exact h.choose_spec

theorem mem_riemannRochSpace_iff_functionDivisor_add_nonneg (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {a : K} (ha : a ≠ 0)
    (D : B.HDiv ka K) : a ∈ B.LSp D ↔ 0 ≤ dvF ka a + D := by
  rw [mem_riemannRochSpace_iff_inL₃]
  exact inL_iff_nonneg_add hu (isDivOf_principalDivisor hd ha) D

theorem finsupp_mapDomain_nonneg {α β : Type} (f : α → β) (v : α →₀ ℤ) (hv : 0 ≤ v) :
    0 ≤ Finsupp.mapDomain f v := by
  intro y
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_nonneg fun a _ => by
    show 0 ≤ (Finsupp.single (f a) (v a)) y
    rw [Finsupp.single_apply]; split_ifs
    · exact hv a
    · exact le_refl _

end

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem constantReduction_sections {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (huF : ∀ V : B.HPlace κ F, ∃ t : F, B.IsUnif V t)
    (hdF : ∀ a : F, a ≠ 0 → ∃ D : B.HDiv κ F, B.IsDivOf κ F a D)
    (huL : ∀ V : B.HPlace k L, ∃ t : L, B.IsUnif V t)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    (D : B.HDiv κ F) (x : B.HPlace κ F) (f : F) (hf : f ∈ B.LSp D)
    (hfn : f ∉ B.LSp (D - Finsupp.single x 1)) (T : Set (B.HPlace κ F))
    (hDT : ↑D.support ⊆ T) (hxT : x ∈ T) (hfT : ↑(dvF κ f).support ⊆ T) (hinj : Set.InjOn rp T) :
    ∃ h : L, h ∈ B.LSp (Finsupp.mapDomain rp D) ∧
      h ∉ B.LSp (Finsupp.mapDomain rp D - Finsupp.single (rp x) 1) := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := hRd
  have hf0 : f ≠ 0 := by rintro rfl; exact hfn (Submodule.zero_mem _)
  obtain ⟨a, ha⟩ := h4 f
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at ha
    exact hf0 ha
  have hc0 : algebraMap κ F a ≠ 0 := (map_ne_zero _).2 ha0
  have hcv : u.valuation (algebraMap κ F a) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hg1 : u.valuation (f * (algebraMap κ F a)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, ha, mul_inv_cancel₀ hcv]
  have hgu : f * (algebraMap κ F a)⁻¹ ∈ u := (u.valuation_le_one_iff _).1 hg1.le
  have hunit : IsUnit (⟨_, hgu⟩ : u) := (u.valuation_eq_one_iff _).2 hg1
  have hrd0 : rd ⟨_, hgu⟩ ≠ 0 := (hunit.map rd).ne_zero
  have hdiv := h6 ⟨_, hgu⟩ hrd0
  have hg0 : f * (algebraMap κ F a)⁻¹ ≠ 0 := mul_ne_zero hf0 (inv_ne_zero hc0)
  have hgdiv : B.IsDivOf κ F (f * (algebraMap κ F a)⁻¹) (dvF κ f) := fun V t ht => by
    have hinv : (algebraMap κ F a)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
    rw [map_mul, (isDivOf_principalDivisor hdF hf0) V t ht, map_inv₀,
      valuation_eq_one_of_mem_of_inv_mem₂₀ V.1 _ hc0 (V.2.1 a) hinv, inv_one, mul_one]
  have heq : dvF κ (f * (algebraMap κ F a)⁻¹) = dvF κ f :=
    isDivOf_unique_of_exists_unif₂ huF (isDivOf_principalDivisor hdF hg0) hgdiv
  simp only [heq] at hdiv
  refine ⟨rd ⟨_, hgu⟩, ?_, ?_⟩
  · rw [mem_riemannRochSpace_iff_functionDivisor_add_nonneg huL hdL hrd0, hdiv, ← Finsupp.mapDomain_add]
    exact finsupp_mapDomain_nonneg rp _ ((mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hf0 D).1 hf)
  · rw [mem_riemannRochSpace_iff_functionDivisor_add_nonneg huL hdL hrd0, hdiv]
    intro hle
    have hx := hle (rp x)
    have hsupp : ↑(dvF κ f + D).support ⊆ T := fun z hz => by
      rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
      exacts [hfT h, hDT h]
    have hval := Finsupp.mapDomain_apply' T (dvF κ f + D) hsupp hinj hxT
    rw [Finsupp.mapDomain_add] at hval
    have hnn := (mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hf0 D).1 hf
    have hn2 : ¬ 0 ≤ dvF κ f + (D - Finsupp.single x 1) := fun h => hfn ((mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hf0 _).2 h)
    have hnx : (dvF κ f + D) x = 0 := by
      by_contra hne
      apply hn2
      intro z
      have h0z := hnn z
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
        Pi.zero_apply] at h0z hne ⊢
      rw [Finsupp.single_apply]
      split_ifs with hz
      · subst hz; omega
      · omega
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.coe_zero, Pi.zero_apply] at hx hval hnx
    omega

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
