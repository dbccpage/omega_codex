import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part05

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem polar_part_mem_of_simple_poles {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hL : B.IsFunField k L)
    (g : ℕ) (V₀ : Fin g → B.HPlace k L) (hinj : Function.Injective V₀)
    (h1 : Module.finrank k (B.LSp (∑ i, Finsupp.single (V₀ i) 1 : B.HDiv k L)) = 1)
    (π : Fin g → L) (hπ : ∀ i, B.IsUnif (V₀ i) (π i)) (c : Fin g → L) (hc : ∀ i, c i ∈ (V₀ i).1)
    (h₀ : L) (hoff : ∀ y, (¬ ∃ i, V₀ i = y) → h₀ ∈ y.1) (hon : ∀ i, h₀ - c i * (π i)⁻¹ ∈ (V₀ i).1) :
    ∀ i, c i * (π i)⁻¹ ∈ (V₀ i).1 := by
  set D : B.HDiv k L := ∑ i, Finsupp.single (V₀ i) 1 with hD
  have hDi : ∀ i, D (V₀ i) = 1 := by
    intro i
    rw [hD, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [single_one_apply_eq_ite, if_neg (fun e => hji (hinj e).symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hDn : ∀ y, (¬ ∃ i, V₀ i = y) → D y = 0 := by
    intro y hy
    rw [hD, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [single_one_apply_eq_ite, if_neg (fun e => hy ⟨j, e.symm⟩)]
  have hinL : B.InL D h₀ := by
    intro y t ht
    by_cases hy : ∃ i, V₀ i = y
    · obtain ⟨i, rfl⟩ := hy
      rw [hDi i, zpow_neg, zpow_one]
      have hπ0 : 0 < (V₀ i).1.valuation (π i) := DivisorDegreeElementary.unif_pos (hπ i)
      have ht0 : 0 < (V₀ i).1.valuation t := DivisorDegreeElementary.unif_pos ht
      have heq : (V₀ i).1.valuation t = (V₀ i).1.valuation (π i) :=
        le_antisymm ((hπ i).2 _ ht.1) (ht.2 _ (hπ i).1)
      rw [heq]
      have e : h₀ = (h₀ - c i * (π i)⁻¹) + c i * (π i)⁻¹ := by ring
      rw [e]
      refine ((V₀ i).1.valuation.map_add _ _).trans (max_le ?_ ?_)
      · exact ((( V₀ i).1.valuation_le_one_iff _).2 (hon i)).trans (one_le_inv₀ hπ0 |>.2 (hπ i).1.le)
      · rw [map_mul, map_inv₀]
        exact mul_le_of_le_one_left (le_of_lt (inv_pos.2 hπ0)) (((V₀ i).1.valuation_le_one_iff _).2 (hc i))
    · rw [hDn y hy, neg_zero, zpow_zero]
      exact (y.1.valuation_le_one_iff _).2 (hoff y hy)
  have hD0 : ∀ V, 0 ≤ D V := fun V => nonneg_sum g V₀ V
  have h10 : B.InL (0 : B.HDiv k L) (1 : L) := by intro V t ht; simp
  have h1m : (1 : L) ∈ B.LSp D := Submodule.subset_span (inL_mono₂ (fun W => by simpa using hD0 W) h10)
  have hhm : h₀ ∈ B.LSp D := Submodule.subset_span hinL
  have hv : (⟨1, h1m⟩ : B.LSp D) ≠ 0 := by
    intro e; have := congrArg Subtype.val e; simp at this
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).1 h1 ⟨h₀, hhm⟩
  have ha' : a • (1 : L) = h₀ := congrArg Subtype.val ha
  intro i
  have hmem : h₀ ∈ (V₀ i).1 := by rw [← ha', Algebra.smul_def, mul_one]; exact (V₀ i).2.1 a
  have e : c i * (π i)⁻¹ = h₀ - (h₀ - c i * (π i)⁻¹) := by ring
  rw [e]; exact (V₀ i).1.sub_mem hmem (hon i)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
