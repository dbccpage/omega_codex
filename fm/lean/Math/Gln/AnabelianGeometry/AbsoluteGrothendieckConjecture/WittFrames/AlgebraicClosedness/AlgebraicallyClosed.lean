import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.AlgebraicClosedness.ResidueLift

namespace AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
noncomputable section
open Polynomial

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

theorem in_base {k : Type} [Field k] [IsAlgClosed k] (ι : k →+* K) (hS : IsSphericallyCompleteSeq K) (hF : Full K)
    (hι : ∀ a : k, ‖ι a‖ ≤ 1) (hR : ResOnto ι) (α : L) : ∃ y : K, α = algebraMap K L y := by
  set D : K → ℝ := fun y => spectralNorm K L (α - algebraMap K L y) with hD
  have hD0 : ∀ y, 0 ≤ D y := fun y => spectralNorm_nonneg _
  set s := sInf (Set.range D) with hs
  have hbdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hD0 y⟩
  have hsle : ∀ y, s ≤ D y := fun y => csInf_le hbdd ⟨y, rfl⟩
  have hex : ∀ n : ℕ, ∃ y : K, D y < s + 1 / ((n : ℝ) + 1) := by
    intro n
    have : s < s + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty D) this
    exact ⟨y, hy⟩
  choose x hx using hex
  set r : ℕ → ℝ := fun n => s + 1 / ((n : ℝ) + 1) with hr
  have hanti : Antitone r := by
    intro m n hmn
    simp only [hr]
    gcongr
  have hstep : ∀ n, ‖x (n + 1) - x n‖ ≤ r n := by
    intro n
    have e : ‖x (n + 1) - x n‖ = spectralNorm K L
        ((α - algebraMap K L (x n)) - (α - algebraMap K L (x (n + 1)))) := by
      rw [← spectralNorm_extends (K := K) (L := L)]
      congr 1
      rw [map_sub]
      ring
    rw [e]
    refine (spectralNorm_sub_le_max _ _).trans ?_
    exact max_le (hx n).le ((hx (n + 1)).le.trans (hanti (Nat.le_succ n)))
  obtain ⟨z, hz⟩ := hS x r hanti hstep
  have hDz : D z ≤ s := by
    have hn : ∀ n : ℕ, D z ≤ r n := by
      intro n
      have e : α - algebraMap K L z = (α - algebraMap K L (x n)) - algebraMap K L (z - x n) := by
        rw [map_sub]
        ring
      show spectralNorm K L (α - algebraMap K L z) ≤ r n
      rw [e]
      refine (spectralNorm_sub_le_max _ _).trans (max_le (hx n).le ?_)
      rw [spectralNorm_extends]
      exact hz n
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := hn n
    simp only [hr] at this
    linarith
  by_cases h0 : D z = 0
  · refine ⟨z, ?_⟩
    have := eq_zero_of_map_spectralNorm_eq_zero h0 (Algebra.IsAlgebraic.isAlgebraic _)
    exact sub_eq_zero.mp this
  · exfalso
    have hpos : 0 < D z := lt_of_le_of_ne (hD0 z) (Ne.symm h0)
    obtain ⟨t, ht⟩ := hF (D z) hpos
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [norm_zero] at ht
      exact h0 ht.symm
    set β := algebraMap K L t⁻¹ * (α - algebraMap K L z) with hβ
    have hβn : spectralNorm K L β ≤ 1 := by
      rw [hβ, spectralNorm_mul_eq, spectralNorm_extends, norm_inv, ht]
      show (D z)⁻¹ * D z ≤ 1
      exact (inv_mul_cancel₀ h0).le
    obtain ⟨c, hc⟩ := res_lift ι hι hR β hβn
    have e : α - algebraMap K L (z + t * c) = algebraMap K L t * (β - algebraMap K L c) := by
      rw [hβ, mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0, map_one, one_mul, map_add,
        map_mul]
      ring
    have h1 : D (z + t * c) < D z := by
      show spectralNorm K L (α - algebraMap K L (z + t * c)) < D z
      rw [e, spectralNorm_mul_eq, spectralNorm_extends, ht]
      exact mul_lt_of_lt_one_right hpos hc
    linarith [hsle (z + t * c)]

end

theorem sphericallyCompleteIsAlgClosed_holds : SphericallyCompleteAlgClosedCriterion := by
  intro k _ _ K _ _ _ ι hS hF hι hR
  apply IsAlgClosed.of_exists_root
  intro p _ hirr
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) p
    (degree_pos_of_irreducible hirr).ne'
  obtain ⟨y, rfl⟩ := in_base (L := AlgebraicClosure K) ι hS hF hι hR α
  refine ⟨y, ?_⟩
  rw [aeval_algebraMap_apply] at hα
  have := (map_eq_zero (algebraMap K (AlgebraicClosure K))).mp hα
  simpa using this

end
end AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
