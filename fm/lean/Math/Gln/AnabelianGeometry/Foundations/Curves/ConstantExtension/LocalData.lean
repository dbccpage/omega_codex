import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.UniformizerDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial

structure PlaceResidueGeneratorData (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (v : ValuationSubring K) (t θ : K) (P : Polynomial k) : Prop where
  htv : t ∈ v
  ht : v.valuation t < 1
  ht0 : t ≠ 0
  hdiv : ∀ y : K, v.valuation y < 1 → ∃ b ∈ v, y = t * b
  exists_pow_mul_mem₂ : ∀ x : K, ∃ M : ℕ, t ^ M * x ∈ v
  hθv : θ ∈ v
  hθ : ∀ c ∈ v, ∃ G : Polynomial k, v.valuation (c - aeval θ G) < 1
  hPm : P.Monic
  hPs : P.Separable
  hP : v.valuation (aeval θ P) < 1

variable (k : Type) {K F : Type} [Field k] [Field K] [Algebra k K] [Field F]
  [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
  (h1 : ∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a))
  (v : ValuationSubring K) (t θ : K) (P : Polynomial k) (V : B.HPlace (AlgebraicClosure k) F)

include h1 in
theorem exists_lagrangeRootFactor_pow_mul_eq_pow_mul_unit (hL : PlaceResidueGeneratorData k v t θ P) (hV : V.1.comap ι = v)
    (r : AlgebraicClosure k) (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (N : ℕ) : ∀ a ∈ ConstantExtValuationAlgebra k ι v, a ≠ 0 → ¬ V.1.valuation a ≤ V.1.valuation (ι t) ^ N →
      ∃ (j m : ℕ) (u : F), u ∈ ConstantExtValuationAlgebra k ι v ∧ V.1.valuation u = 1 ∧
        aeval (ι θ) (LagrangeRootFactor k P r) ^ m * a = ι t ^ j * u := by
  induction N with
  | zero =>
    intro a ha _ hN
    exact absurd ((V.1.valuation_le_one_iff _).2 (mem_place_of_mem_constantExtValuationAlgebra k ι v V hV a ha)) (by simpa using hN)
  | succ N ih =>
    intro a ha ha0 hN
    have haV := (V.1.valuation_le_one_iff _).2 (mem_place_of_mem_constantExtValuationAlgebra k ι v V hV a ha)
    rcases haV.lt_or_eq with hlt | heq
    · obtain ⟨a', ha', e⟩ := lagrangeRootFactor_mul_eq_uniformizer_mul_key k ι h1 v t θ V hV hL.htv hL.ht hL.hdiv hL.hθv hL.hθ P
        hL.hPm hL.hP r hr a ha hlt
      have hε := valuation_aeval_lagrangeRootFactor_eq_one k ι v θ V hV hL.hθv P hL.hPs r hr
      have hval : V.1.valuation a = V.1.valuation (ι t) * V.1.valuation a' := by
        have := congrArg V.1.valuation e
        rwa [map_mul, map_mul, hε, one_mul] at this
      have ha'0 : a' ≠ 0 := by
        rintro rfl; rw [map_zero, mul_zero] at hval; exact ha0 ((map_eq_zero _).1 hval)
      have hN' : ¬ V.1.valuation a' ≤ V.1.valuation (ι t) ^ N := by
        intro hle; apply hN; rw [hval, pow_succ']
        exact mul_le_mul_right hle _
      obtain ⟨j, m, u, hu, hu1, e'⟩ := ih a' ha' ha'0 hN'
      refine ⟨j + 1, m + 1, u, hu, hu1, ?_⟩
      rw [pow_succ, mul_assoc, e, mul_left_comm, e', pow_succ]; ring
    · exact ⟨0, 0, a, ha, heq, by simp⟩


theorem exists_pow_mul_mem_constantExtValuationAlgebra (hL : PlaceResidueGeneratorData k v t θ P)
    (hgen : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤) (f : F) :
    ∃ M : ℕ, ι t ^ M * f ∈ ConstantExtValuationAlgebra k ι v := by
  have hf : f ∈ Algebra.adjoin (AlgebraicClosure k) (Set.range ι) := by rw [hgen]; exact Algebra.mem_top
  have htA : ∀ n : ℕ, ι t ^ n ∈ ConstantExtValuationAlgebra k ι v := fun n =>
    Subalgebra.pow_mem _ (map_mem_constantExtValuationAlgebra k ι v t hL.htv) n
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨M, hM⟩ := hL.exists_pow_mul_mem₂ x
    exact ⟨M, by rw [← map_pow, ← map_mul]; exact map_mem_constantExtValuationAlgebra k ι v _ hM⟩
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ a⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx; obtain ⟨M', hM'⟩ := hy
    refine ⟨M + M', ?_⟩
    have e : ι t ^ (M + M') * (x + y) = ι t ^ M' * (ι t ^ M * x) + ι t ^ M * (ι t ^ M' * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (htA _) hM) (Subalgebra.mul_mem _ (htA _) hM')
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx; obtain ⟨M', hM'⟩ := hy
    refine ⟨M + M', ?_⟩
    have e : ι t ^ (M + M') * (x * y) = (ι t ^ M * x) * (ι t ^ M' * y) := by ring
    rw [e]; exact Subalgebra.mul_mem _ hM hM'

include h1 in
theorem exists_normal_form_at_place (hL : PlaceResidueGeneratorData k v t θ P) (hV : V.1.comap ι = v)
    (hgen : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤)
    (harch : ∀ x : F, x ≠ 0 → ∃ N : ℕ, ¬ V.1.valuation x ≤ V.1.valuation (ι t) ^ N)
    (r : AlgebraicClosure k) (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (f : F) (hf : f ≠ 0) :
    ∃ (M j m : ℕ) (u : F), u ∈ ConstantExtValuationAlgebra k ι v ∧ V.1.valuation u = 1 ∧
        aeval (ι θ) (LagrangeRootFactor k P r) ^ m * (ι t ^ M * f) = ι t ^ j * u := by
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_constantExtValuationAlgebra k ι v t θ P hL hgen f
  have ht0 : ι t ≠ 0 := (map_ne_zero ι).2 hL.ht0
  have hg0 : ι t ^ M * f ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) hf
  obtain ⟨N, hN⟩ := harch _ hg0
  obtain ⟨j, m, u, hu, hu1, e⟩ := exists_lagrangeRootFactor_pow_mul_eq_pow_mul_unit k ι h1 v t θ P V hL hV r hr N _ hM hg0 hN
  exact ⟨M, j, m, u, hu, hu1, e⟩


include h1 in
theorem exists_valuation_eq_valuation_map₂ (hL : PlaceResidueGeneratorData k v t θ P) (hV : V.1.comap ι = v)
    (hgen : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤)
    (harch : ∀ x : F, x ≠ 0 → ∃ N : ℕ, ¬ V.1.valuation x ≤ V.1.valuation (ι t) ^ N)
    (r : AlgebraicClosure k) (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (f : F) (hf : f ≠ 0) : ∃ b : K, V.1.valuation f = V.1.valuation (ι b) := by
  obtain ⟨M, j, m, u, -, hu1, e⟩ := exists_normal_form_at_place k ι h1 v t θ P V hL hV hgen harch r hr f hf
  have hε := valuation_aeval_lagrangeRootFactor_eq_one k ι v θ V hV hL.hθv P hL.hPs r hr
  have ht0 : V.1.valuation (ι t) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero]; exact hL.ht0
  have e2 := congrArg V.1.valuation e
  simp only [map_mul, map_pow, hε, one_pow, one_mul, hu1, mul_one] at e2
  refine ⟨t ^ j / t ^ M, ?_⟩
  rw [map_div₀, map_pow, map_pow, map_div₀, map_pow, map_pow, ← e2, mul_div_cancel_left₀ _
    (pow_ne_zero _ ht0)]

include h1 in
theorem place_le_of_valuation_sub_lt_one (hL : PlaceResidueGeneratorData k v t θ P) (W : B.HPlace (AlgebraicClosure k) F)
    (hV : V.1.comap ι = v) (hW : W.1.comap ι = v)
    (hgen : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤)
    (harch : ∀ x : F, x ≠ 0 → ∃ N : ℕ, ¬ V.1.valuation x ≤ V.1.valuation (ι t) ^ N)
    (r : AlgebraicClosure k) (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (hrW : W.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1) :
    V.1 ≤ W.1 := by
  intro f hfV
  by_cases hf : f = 0
  · rw [hf]; exact W.1.zero_mem
  obtain ⟨M, j, m, u, hu, hu1, e⟩ := exists_normal_form_at_place k ι h1 v t θ P V hL hV hgen harch r hr f hf
  have hεV := valuation_aeval_lagrangeRootFactor_eq_one k ι v θ V hV hL.hθv P hL.hPs r hr
  have hεW := valuation_aeval_lagrangeRootFactor_eq_one k ι v θ W hW hL.hθv P hL.hPs r hrW
  have huW : W.1.valuation u = 1 := by
    rcases ((W.1.valuation_le_one_iff _).2 (mem_place_of_mem_constantExtValuationAlgebra k ι v W hW u hu)).lt_or_eq with hlt | heq
    · exfalso
      obtain ⟨a', ha', e'⟩ := lagrangeRootFactor_mul_eq_uniformizer_mul_key k ι h1 v t θ W hW hL.htv hL.ht hL.hdiv hL.hθv hL.hθ P
        hL.hPm hL.hP r hrW u hu hlt
      have := congrArg V.1.valuation e'
      rw [map_mul, map_mul, hεV, hu1, one_mul] at this
      have h2 : V.1.valuation (ι t) * V.1.valuation a' < 1 :=
        mul_lt_one_of_lt_of_le ((valuation_map_lt_one_iff_of_comap_eq₄ k ι v V hV t).2 hL.ht)
          ((V.1.valuation_le_one_iff _).2 (mem_place_of_mem_constantExtValuationAlgebra k ι v V hV a' ha'))
      rw [← this] at h2; exact lt_irrefl _ h2
    · exact heq
  have eV := congrArg V.1.valuation e
  have eW := congrArg W.1.valuation e
  simp only [map_mul, map_pow, hεV, hεW, one_pow, one_mul, hu1, huW, mul_one] at eV eW
  have htV := (valuation_map_lt_one_iff_of_comap_eq₄ k ι v V hV t).2 hL.ht
  have htV0 : V.1.valuation (ι t) ≠ 0 := by rw [Ne, map_eq_zero, map_eq_zero]; exact hL.ht0
  have htW0 : W.1.valuation (ι t) ≠ 0 := by rw [Ne, map_eq_zero, map_eq_zero]; exact hL.ht0
  have hMj : M ≤ j := by
    by_contra hlt
    rw [not_le] at hlt
    have h3 : V.1.valuation (ι t) ^ M < V.1.valuation (ι t) ^ j :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 htV0) htV hlt
    have h4 : V.1.valuation (ι t) ^ j ≤ V.1.valuation (ι t) ^ M := by
      rw [← eV]; exact mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 hfV)
    exact absurd (lt_of_lt_of_le h3 h4) (lt_irrefl _)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMj
  rw [pow_add] at eW
  have h5 := mul_left_cancel₀ (pow_ne_zero M htW0) eW
  rw [← W.1.valuation_le_one_iff, h5]
  exact pow_le_one₀ zero_le ((valuation_map_lt_one_iff_of_comap_eq₄ k ι v W hW t).2 hL.ht).le

end ConstantBaseChange
end G
end PadicSections
