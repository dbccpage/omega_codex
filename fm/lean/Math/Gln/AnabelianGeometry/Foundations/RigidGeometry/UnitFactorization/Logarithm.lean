import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Decomposition
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem norm_natCast_mul_laurent {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (l : ℕ) (hl : 0 < l)
    (hS : ∀ s : S, ‖(l : S) * s‖ = ‖s‖ / l) (x : K) : ‖(l : K) * x‖ = ‖x‖ / l := by
  have hco : ∀ j i, L.co ((l : K) * x) j i = (l : S) * L.co x j i := fun j i => by
    rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  apply le_antisymm
  · exact (L.nr _ _ (div_nonneg (norm_nonneg _) hl'.le)).2 fun j i => by
      rw [hco, hS]; exact div_le_div_of_nonneg_right (norm_co_le_norm L x j i) hl'.le
  · have : ‖x‖ ≤ l * ‖(l : K) * x‖ := (L.nr _ _ (mul_nonneg hl'.le (norm_nonneg _))).2 fun j i => by
      have h := norm_co_le_norm L ((l : K) * x) j i
      rw [hco, hS, div_le_iff₀ hl'] at h; linarith
    rw [div_le_iff₀ hl']; linarith
theorem norm_prime_mul_padicComplex (l : ℕ) [Fact l.Prime] (s : ℂ_[l]) : ‖(l : ℂ_[l]) * s‖ = ‖s‖ / l := by
  have h1 : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  have h2 : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by rw [← h1, PadicComplex.norm_extends', Padic.norm_p]
  rw [norm_mul, h2, div_eq_inv_mul]
theorem ringInverse_eq_of_mul_eq_one₂ {X : Type} [CommRing X] {a b : X} (h : a * b = 1) : Ring.inverse a = b := by
  have hu : IsUnit a := ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩
  have h2 := Ring.mul_inverse_cancel a hu
  linear_combination b * h2 - Ring.inverse a * h
section T
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  (T : Subring S) (hT : IsClosed (T : Set S)) (hι : ∀ o, C.ι o ∈ T)
theorem coeffSubringSplitting_padic_condition (l : ℕ) (hl : l.Prime) (s : S) (hs : s ∈ T) (hsl : (l : S) * s = 1) (hcA : C.c s ∈ C.A) (hcB : C.c s ∈ C.B)
    (hn : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l) : (CoeffSubringSplitting C T hT hι).IsScaledPrimeInvertible l := by
  have hmem : C.c s ∈ CoeffSubringSeries C T hT := fun j m => by
    rw [C.cs]; split_ifs
    · exact hs
    · exact T.zero_mem
  refine ⟨hl, ⟨⟨C.c s, hmem⟩, hcA, hcB, ?_⟩, fun x => ?_⟩
  · apply Subtype.ext
    show ((l : CoeffSubringSeries C T hT) : K) * C.c s = 1
    rw [show ((l : CoeffSubringSeries C T hT) : K) = C.c (l : S) by simp, ← map_mul, hsl, map_one]
  · show ‖((l : CoeffSubringSeries C T hT) : K) * x.1‖ = ‖x.1‖ / l
    rw [show ((l : CoeffSubringSeries C T hT) : K) = (l : K) by simp]; exact hn x.1
theorem padicLog_coe_subring_of_tendsto (l : ℕ) (hQ : (CoeffSubringSplitting C T hT hι).IsScaledPrimeInvertible l) (u : CoeffSubringSeries C T hT)
    (ht : Tendsto (fun n : ℕ => Ring.inverse (l : CoeffSubringSeries C T hT) ^ n * (u ^ l ^ n - 1)) atTop (𝓝 (lo l u))) :
    lo l (u : K) = ((lo l u : CoeffSubringSeries C T hT) : K) := by
  obtain ⟨_, ⟨i, _, _, hi⟩, _⟩ := hQ
  have h1 : Ring.inverse (l : CoeffSubringSeries C T hT) = i := ringInverse_eq_of_mul_eq_one₂ hi
  have h2 : Ring.inverse (l : K) = (i : K) := ringInverse_eq_of_mul_eq_one₂ (by have := congrArg Subtype.val hi; simpa using this)
  have ht' := (continuous_subtype_val.tendsto _).comp ht
  have he : (Subtype.val ∘ fun n : ℕ => Ring.inverse (l : CoeffSubringSeries C T hT) ^ n * (u ^ l ^ n - 1)) =
      fun n : ℕ => Ring.inverse (l : K) ^ n * ((u : K) ^ l ^ n - 1) := by
    funext n; simp [h1, h2]
  rw [he] at ht'
  exact ht'.limUnder_eq
end T
end PadicSections.G.LocalCurveModels.Q
