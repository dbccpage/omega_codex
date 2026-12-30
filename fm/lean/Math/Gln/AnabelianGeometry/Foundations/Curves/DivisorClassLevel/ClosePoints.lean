import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.VanishingValue
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GenericPointFrame

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem single_one_apply_eq_ite {α : Type} (x z : α) : (Finsupp.single z (1 : ℤ)) x = if x = z then 1 else 0 := by
  rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl

theorem jl_of_close_points {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y, (up y).1.comap (algebraMap L F) = y.1) (g : ℕ) (V₀ : Fin g → B.HPlace k L)
    (hinj : Function.Injective V₀) (ϖ : κ) (hϖ0 : ϖ ≠ 0) (hϖ : w.valuation ϖ < 1)
    (v : Fin g → B.HPlace κ F) (hv : ∀ i, rp (v i) = V₀ i) (π : Fin g → L) (hπ : ∀ i, B.IsUnif (V₀ i) (π i))
    (hlev : ∀ i, w.valuation (vl (v i) (algebraMap L F (π i))) ≤ w.valuation ϖ) :
    IsLevelDivisorClass u rp ϖ (∑ i, (Finsupp.single (v i) 1 - Finsupp.single (up (V₀ i)) 1)) := by
  set a : Fin g → κ := fun i => vl (v i) (algebraMap L F (π i)) with ha
  have hb : ∀ i, a i / ϖ ∈ w := by
    intro i; rw [← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (hlev i) zero_le
  have halt : ∀ i, w.valuation (a i) < 1 := fun i => (hlev i).trans_lt hϖ
  have hpinv : ∀ i, algebraMap L F (π i)⁻¹ ∈ u := fun i => (hR.2.2.1 ((π i)⁻¹)).1
  let fi : Fin g → u := fun i => ⟨-(algebraMap κ F (a i / ϖ)) * algebraMap L F (π i)⁻¹,
    u.mul_mem _ _ (u.neg_mem _ (constantReduction_const_mem hR (hb i))) (hpinv i)⟩
  let f : B.HPlace k L → u := fun y => if h : ∃ i, V₀ i = y then fi h.choose else 0
  have hfV : ∀ i, f (V₀ i) = fi i := by
    intro i
    have h : ∃ j, V₀ j = V₀ i := ⟨i, rfl⟩
    simp only [f, dif_pos h]
    rw [hinj h.choose_spec]
  have hfn : ∀ y, (¬ ∃ i, V₀ i = y) → f y = 0 := fun y h => by simp only [f, dif_neg h]
  refine ⟨f, ∑ i, (Finsupp.single (v i) 1 - Finsupp.single (up (V₀ i)) 1), ?_, ?_, by simp⟩
  · apply (Set.finite_range V₀).subset
    intro y hy
    by_contra h
    exact hy (hfn y (by simpa using h))
  · intro x
    by_cases hx : ∃ i, V₀ i = rp x
    · obtain ⟨i, hi⟩ := hx
      rw [← hi, hfV i]
      have hπi0 : π i ≠ 0 := fun h => B.Voc_unif_ne_zero _ (hπ i) (by simp [h])
      have hπ0 : algebraMap L F (π i) ≠ 0 := by simpa using hπi0
      obtain ⟨h1, hrdπ⟩ := hR.2.2.1 (π i)
      have h2 := constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 (halt i).le)
      set H₁ := algebraMap L F (π i) - algebraMap κ F (a i) with hH₁
      have hH₁u : H₁ ∈ u := u.sub_mem h1 h2
      have hrd1 : rd ⟨H₁, hH₁u⟩ = π i := by
        have : (⟨H₁, hH₁u⟩ : u) = ⟨_, h1⟩ - ⟨_, h2⟩ := rfl
        rw [this, map_sub, hrdπ, reduction_of_constant hR (halt i), sub_zero]
      have hH₁0 : H₁ ≠ 0 := by
        intro h0
        have : (⟨H₁, hH₁u⟩ : u) = 0 := Subtype.ext h0
        rw [this, map_zero] at hrd1; exact hπi0 hrd1.symm
      have hd1 := reducedUniformizer_disc hL hF hR (hπ i) hH₁u hrd1
        (fun x' hx' => x'.1.sub_mem (reductionValue_mem hR (hπ i) hx') (x'.2.1 (a i))) (hv i)
        (vl_zero_of_reduction hF hR (hπ i) (hv i)) x hi.symm
      have hd2 := reducedUniformizer_disc hL hF hR (hπ i) h1 hrdπ (fun x' hx' => reductionValue_mem hR (hπ i) hx')
        (rp_up_of_reduction hL hR (hup _)) (valuation_algebraMap_uniformizer_lt_one₂ (hπ i) (hup _)) x hi.symm
      have e1 : (1 : F) + algebraMap κ F ϖ * ((fi i : u) : F) = H₁ / algebraMap L F (π i) := by
        have hϖF : algebraMap κ F ϖ ≠ 0 := by simpa using hϖ0
        simp only [fi, hH₁, map_inv₀, map_div₀]
        field_simp
        ring
      rw [e1, dvF_div hF hH₁0 hπ0, Finsupp.sub_apply, hd1, hd2, Finsupp.finsetSum_apply,
        Finset.sum_eq_single i]
      · rw [Finsupp.sub_apply, single_one_apply_eq_ite, single_one_apply_eq_ite]
      · intro j _ hji
        have hv' : x ≠ v j := fun e => hji (hinj (by rw [← hv j, ← e, hi]))
        have hu' : x ≠ up (V₀ j) := fun e => hji (hinj (by rw [← rp_up_of_reduction hL hR (hup (V₀ j)), ← e, hi]))
        rw [Finsupp.sub_apply, single_one_apply_eq_ite, single_one_apply_eq_ite, if_neg hv', if_neg hu', sub_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [hfn _ hx, ZeroMemClass.coe_zero, mul_zero, add_zero, constantReduction_dvF_one hF, Finsupp.zero_apply]
      have hterm : ∀ j, ((Finsupp.single (v j) 1 - Finsupp.single (up (V₀ j)) 1 : B.HDiv κ F)) x = 0 := by
        intro j
        have hv' : x ≠ v j := fun e => hx ⟨j, by rw [e, hv j]⟩
        have hu' : x ≠ up (V₀ j) := fun e => hx ⟨j, by rw [e, rp_up_of_reduction hL hR (hup (V₀ j))]⟩
        rw [Finsupp.sub_apply, single_one_apply_eq_ite, single_one_apply_eq_ite, if_neg hv', if_neg hu', sub_zero]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_zero (fun j _ => hterm j)]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
