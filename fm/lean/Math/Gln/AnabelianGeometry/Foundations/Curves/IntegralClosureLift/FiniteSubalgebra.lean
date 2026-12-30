import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.LiftIntegral

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace IntegralLiftMultiplication

open FrobeniusLevelData FunctionFieldCuspElement IntegralLiftReduction

variable {X : FrobeniusLevelData}

theorem coordinateRing_mul_mem_finiteSubalgebra (La : Finset X.A) {b : X.A} (hb : b ∈ B0 X) {z : X.A}
    (hz : z ∈ NilpotenceDefinitions.R0 X La) : b * z ∈ NilpotenceDefinitions.R0 X La := by
  induction hb using Algebra.adjoin_induction generalizing z with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, l, hl, rfl⟩ := hw
      exact Submodule.subset_span ⟨j + 1, l, hl, by ring⟩
    | zero => simp
    | add u w _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c u _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | algebraMap r => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hz
  | add x y _ _ h1 h2 => rw [add_mul]; exact add_mem (h1 hz) (h2 hz)
  | mul x y _ _ h1 h2 => rw [mul_assoc]; exact h1 (h2 hz)

theorem exists_subalgebra_red_image_eq_integral (hX : X.IsFrobeniusLevelData) (hK : IntegralClosureFacts X) : ∃ (La : Finset X.A) (T : Subalgebra X.Wk X.A),
    (NilpotenceDefinitions.R0 X La : Set X.A) = T ∧ X.Dt.y ∈ T ∧
    X.red '' (T : Set X.A) = {o | IsIntegral (ReducedCoordinateRing X) o} := by
  classical
  obtain ⟨-, ⟨G, hG, hGgen⟩, -⟩ := hK
  choose! lam hlam using fun g (hg : g ∈ G) => exists_red_eq_of_isIntegral hX (hG g hg)
  set Λ : Finset X.A := G.image lam with hΛ
  have hΛint : ∀ x ∈ (Λ : Set X.A), IsIntegral (B0 X) x := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    exact isIntegral_of_isIntegral_red hX (by rw [hlam g hg]; exact hG g hg)
  set T1 : Subalgebra (B0 X) X.A := Algebra.adjoin (B0 X) (Λ : Set X.A)
  obtain ⟨La, hLa⟩ := fg_adjoin_of_finite Λ.finite_toSet hΛint
  refine ⟨La, T1.restrictScalars X.Wk, ?_, ?_, ?_⟩
  · ext x
    simp only [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, l, hl, rfl⟩ := hw
        have hl' : l ∈ T1 := by
          have : l ∈ Submodule.span (B0 X) (La : Set X.A) := Submodule.subset_span hl
          rw [hLa] at this; exact this
        have hy : X.Dt.y ∈ T1 := by
          have := Subalgebra.algebraMap_mem T1 (⟨X.Dt.y, Algebra.subset_adjoin rfl⟩ : B0 X)
          exact this
        exact mul_mem (pow_mem hy j) hl'
      | zero => exact zero_mem _
      | add u w _ _ h1 h2 => exact add_mem h1 h2
      | smul c u _ h =>
        rw [← algebraMap_smul (B0 X) c u]
        exact Subalgebra.smul_mem T1 h _
    · intro hx
      have hx' : x ∈ Submodule.span (B0 X) (La : Set X.A) := by
        rw [hLa]; exact hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem w hw => exact Submodule.subset_span ⟨0, w, hw, by simp⟩
      | zero => exact zero_mem _
      | add u w _ _ h1 h2 => exact add_mem h1 h2
      | smul c u _ h =>
        rw [Subalgebra.smul_def]
        exact coordinateRing_mul_mem_finiteSubalgebra La c.2 h
  · rw [Subalgebra.mem_restrictScalars]
    exact Subalgebra.algebraMap_mem T1 (⟨X.Dt.y, Algebra.subset_adjoin rfl⟩ : B0 X)
  · ext o
    simp only [Set.mem_image, SetLike.mem_coe, Subalgebra.mem_restrictScalars, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
        rw [hlam g hg]; exact hG g hg
      | algebraMap b =>
        exact isIntegral_algebraMap (x := (⟨X.red b, red_mem_coordinateRing_of_mem hX b.2⟩ : ReducedCoordinateRing X))
      | add x y _ _ h1 h2 => rw [map_add]; exact h1.add h2
      | mul x y _ _ h1 h2 => rw [map_mul]; exact h1.mul h2
    · intro ho
      have := hGgen o ho
      clear ho
      induction this using Algebra.adjoin_induction with
      | mem g hg =>
        exact ⟨lam g, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem lam hg)),
          hlam g hg⟩
      | algebraMap c =>
        obtain ⟨b, hb, e⟩ := exists_red_eq_of_mem_coordinateRing hX c.2
        exact ⟨b, Subalgebra.algebraMap_mem T1 (⟨b, hb⟩ : B0 X), e⟩
      | add x y _ _ h1 h2 =>
        obtain ⟨a1, m1, e1⟩ := h1; obtain ⟨a2, m2, e2⟩ := h2
        exact ⟨a1 + a2, add_mem m1 m2, by rw [map_add, e1, e2]⟩
      | mul x y _ _ h1 h2 =>
        obtain ⟨a1, m1, e1⟩ := h1; obtain ⟨a2, m2, e2⟩ := h2
        exact ⟨a1 * a2, mul_mem m1 m2, by rw [map_mul, e1, e2]⟩

end IntegralLiftMultiplication
end Hzk
end G
end PadicSections
