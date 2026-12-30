import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem formIn_zero_form {k F : Type u} [Field k] [Field F] [Algebra k F] (D : HDiv k F) :
    FormIn D (0 : KaehlerDifferential k F) := by
  intro V t _
  exact ⟨0, by simp, by simp⟩

theorem formIn_add_form {k F : Type u} [Field k] [Field F] [Algebra k F] (D : HDiv k F)
    (a b : KaehlerDifferential k F) (ha : FormIn D a) (hb : FormIn D b) : FormIn D (a + b) := by
  intro V t ht
  obtain ⟨h1, rfl, h1v⟩ := ha V t ht
  obtain ⟨h2, e2, h2v⟩ := hb V t ht
  refine ⟨h1 + h2, by rw [e2, add_smul], ?_⟩
  exact (V.1.valuation.map_add h1 h2).trans (max_le h1v h2v)

theorem formIn_const_smul {k F : Type u} [Field k] [Field F] [Algebra k F] (D : HDiv k F)
    (c : k) (a : KaehlerDifferential k F) (ha : FormIn D a) : FormIn D (c • a) := by
  intro V t ht
  obtain ⟨h1, rfl, h1v⟩ := ha V t ht
  refine ⟨algebraMap k F c * h1, by rw [← smul_eq_mul, ← smul_assoc, algebraMap_smul], ?_⟩
  have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  rw [map_mul]
  exact (mul_le_of_le_one_left' hc).trans h1v

theorem newFormPartDecompositionUnconditional_holds (q : ℕ) : NewFormPartDecompositionUnconditional.{u} q := by
  intro k F E _ _ _ _ _ _ _ _ _ _ _ _ l c J ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, η, hη, rfl⟩ := hx
    refine ⟨fun i => if i = j then η else 0, fun i => ?_, ?_⟩
    · by_cases h : i = j
      · subst h; simpa using hη
      · simpa [h] using formIn_zero_form _
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd hj h)]
      simp
  | zero => exact ⟨fun _ => 0, fun _ => formIn_zero_form _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨η1, h1, rfl⟩ := hx
    obtain ⟨η2, h2, rfl⟩ := hy
    refine ⟨fun i => η1 i + η2 i, fun i => formIn_add_form _ _ _ (h1 i) (h2 i), ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  | smul a x _ hx =>
    obtain ⟨η1, h1, rfl⟩ := hx
    refine ⟨fun i => a • η1 i, fun i => formIn_const_smul _ _ _ (h1 i), ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul_of_tower, smul_comm]

end Z
end PadicSections
