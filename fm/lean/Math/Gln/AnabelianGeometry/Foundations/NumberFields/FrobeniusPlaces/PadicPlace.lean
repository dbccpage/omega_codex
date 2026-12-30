import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.Existence

noncomputable section

namespace PadicSections
namespace G
namespace PrimeNormPlaces

open B

variable {K : Type} [Field K] {q : ℕ} [Fact q.Prime]

theorem padicAlgCl_norm_prime_lt_one₄ : ‖((q : ℕ) : PadicAlgCl q)‖ < 1 := by
  have h : ((q : ℕ) : PadicAlgCl q) = (((q : ℚ_[q])) : PadicAlgCl q) := by simp
  rw [h, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem padicAlgCl_norm_prime_pos₂ : 0 < ‖((q : ℕ) : PadicAlgCl q)‖ := by
  rw [norm_pos_iff]
  exact_mod_cast (Fact.out : q.Prime).ne_zero

theorem embedding_valuation_lt_one_of_norm_lt_one (j : HE.Cl K →+* PadicAlgCl q) (x : HE.Cl K)
    (hx : ‖j x‖ < 1) : (V.AlgClosureEmbeddingValuationRing j).valuation x < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hle : (V.AlgClosureEmbeddingValuationRing j).valuation x ≤ 1 :=
    ((V.AlgClosureEmbeddingValuationRing j).valuation_le_one_iff x).2 (le_of_lt hx)
  refine lt_of_le_of_ne hle ?_
  intro he
  have hi : (V.AlgClosureEmbeddingValuationRing j).valuation x⁻¹ ≤ 1 := by rw [map_inv₀, he, inv_one]
  have hm : ‖j x⁻¹‖ ≤ 1 := ((V.AlgClosureEmbeddingValuationRing j).valuation_le_one_iff _).1 hi
  rw [map_inv₀, norm_inv] at hm
  have hpos : 0 < ‖j x‖ := by
    rw [norm_pos_iff]; intro hj; exact h0 ((map_eq_zero_iff j j.injective).1 hj)
  have : 1 < ‖j x‖⁻¹ := one_lt_inv₀ hpos |>.2 hx
  linarith

theorem algClosureEmbeddingValuationRing_ne_top (j : HE.Cl K →+* PadicAlgCl q) : V.AlgClosureEmbeddingValuationRing j ≠ ⊤ := by
  intro h
  have hm : ((q : HE.Cl K))⁻¹ ∈ V.AlgClosureEmbeddingValuationRing j := by rw [h]; trivial
  rw [V.mem_algClosureEmbeddingValuationRing_iff, map_inv₀, norm_inv, map_natCast] at hm
  have := (one_lt_inv₀ (padicAlgCl_norm_prime_pos₂ (q := q))).2 (padicAlgCl_norm_prime_lt_one₄ (q := q))
  linarith

end PrimeNormPlaces
end G
end PadicSections

namespace PadicSections
namespace G
namespace PrimeNormPlaces

open B

variable {K : Type} [Field K] {q : ℕ} [Fact q.Prime]

theorem mem_decompositionGroup_of_pow_congruence (j : HE.Cl K →+* PadicAlgCl q) (m : ℕ) (σ : HE.GK K)
    (h : ActsAsResiduePower m j (σ : HE.Cl K → HE.Cl K)) : σ ∈ PlaceDecompositionGroup₃ j := by
  intro c hc
  have h1 := h c hc
  have h2 : ‖j (c ^ m)‖ ≤ 1 := by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  have he : j (σ c) = j (σ c - c ^ m) + j (c ^ m) := by rw [← map_add, sub_add_cancel]
  rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le h2)

theorem galois_apply_mem_embeddingValuationRing_iff (j : HE.Cl K →+* PadicAlgCl q) (m : ℕ) (σ : HE.GK K)
    (h : ActsAsResiduePower m j (σ : HE.Cl K → HE.Cl K)) (a : HE.Cl K) :
    σ a ∈ V.AlgClosureEmbeddingValuationRing j ↔ a ∈ V.AlgClosureEmbeddingValuationRing j := by
  rw [V.mem_algClosureEmbeddingValuationRing_iff, V.mem_algClosureEmbeddingValuationRing_iff]
  exact V.norm_decomposition_apply_le_one_iff (mem_decompositionGroup_of_pow_congruence j m σ h) a

theorem inertAt_algClosureEmbeddingValuationRing (j : HE.Cl K →+* PadicAlgCl q) (σ : HE.GK K)
    (h : ActsAsResiduePower 1 j (σ : HE.Cl K → HE.Cl K)) : HE.InertAt σ (V.AlgClosureEmbeddingValuationRing j) := by
  refine ⟨galois_apply_mem_embeddingValuationRing_iff j 1 σ h, ?_⟩
  intro a ha
  apply embedding_valuation_lt_one_of_norm_lt_one
  simpa using h a ha

theorem frobenius_algClosureEmbeddingValuationRing (j : HE.Cl K →+* PadicAlgCl q) (σ : HE.GK K)
    (h : ActsAsResiduePower q j (σ : HE.Cl K → HE.Cl K)) : HE.Fr q σ (V.AlgClosureEmbeddingValuationRing j) 1 := by
  refine ⟨le_rfl, galois_apply_mem_embeddingValuationRing_iff j q σ h, ?_⟩
  intro a ha
  apply embedding_valuation_lt_one_of_norm_lt_one
  simpa using h a ha

theorem ringChar_residueField_below_embeddingValuationRing (j : HE.Cl K →+* PadicAlgCl q) :
    ringChar (IsLocalRing.ResidueField (HE.below (V.AlgClosureEmbeddingValuationRing j))) = q := by
  set v := HE.below (V.AlgClosureEmbeddingValuationRing j)
  have hq : q.Prime := Fact.out
  have hnu : ¬ IsUnit ((q : ℕ) : v) := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have hyv : ((y : K)) ∈ v := y.2
    have hym : ‖j (algebraMap K (HE.Cl K) (y : K))‖ ≤ 1 := hyv
    have hk : ((q : K)) * (y : K) = 1 := by
      have := congrArg (fun z : v => (z : K)) hy
      simpa using this
    have hc := congrArg (fun z : K => ‖j (algebraMap K (HE.Cl K) z)‖) hk
    simp only [map_mul, map_natCast, norm_mul, map_one, norm_one] at hc
    have h1 := padicAlgCl_norm_prime_lt_one₄ (q := q)
    have h0 := norm_nonneg (j (algebraMap K (HE.Cl K) (y : K)))
    have h3 := mul_le_mul_of_nonneg_left hym (norm_nonneg ((q : ℕ) : PadicAlgCl q))
    linarith
  have hz : ((q : ℕ) : IsLocalRing.ResidueField v) = 0 := by
    rw [← map_natCast (IsLocalRing.residue v), IsLocalRing.residue_eq_zero_iff]
    exact hnu
  have : CharP (IsLocalRing.ResidueField v) q := (CharP.charP_iff_prime_eq_zero hq).2 hz
  exact ringChar.eq _ q

end PrimeNormPlaces
end G
end PadicSections
