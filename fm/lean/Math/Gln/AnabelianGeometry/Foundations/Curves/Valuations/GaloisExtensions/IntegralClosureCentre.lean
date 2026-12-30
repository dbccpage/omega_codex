import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.RelationTails

noncomputable section

namespace PadicSections
namespace K
namespace IntegralClosureLeadingCoeff

open Finset Polynomial PadicSections.K.LeadingCoeffIntegrality

variable {L : Type*} [Field L]

theorem lcProp_intCl (R : Type*) [CommRing R] [Algebra R L] :
    HasLeadingCoeffProperty (integralClosure R L).toSubring := by
  intro c m x hc hrel
  by_cases hcm : c m = 0
  · rw [hcm, zero_mul]; exact Subring.zero_mem _
  set T := integralClosure R L
  let c' : ℕ → T := fun i => if h : i ≤ m then ⟨c i, hc i h⟩ else 0
  have hc' : ∀ i ≤ m, (c' i : L) = c i := fun i hi => by simp [c', hi]
  let q : T[X] := ∑ i ∈ range (m + 1), C (c' i) * X ^ i
  have hcoeff : ∀ k, q.coeff k = if k < m + 1 then c' k else 0 := by
    intro k
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp [mem_range]
  have hcm' : c' m ≠ 0 := by
    intro h; apply hcm; rw [← hc' m le_rfl, h]; rfl
  have hdeg : q.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff]
      have : ¬ k < m + 1 := by omega
      simp [this]
    · rw [hcoeff]; simpa using hcm'
  have hlc : q.leadingCoeff = c' m := by
    rw [leadingCoeff, hdeg, hcoeff]; simp
  have hq : aeval x q = 0 := by
    rw [← hrel]
    simp only [q, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    refine sum_congr rfl fun i hi => ?_
    change (c' i : L) * x ^ i = c i * x ^ i
    rw [hc' i (by simpa [Nat.lt_succ_iff] using hi)]
  have h1 := isIntegral_leadingCoeff_smul q x hq
  rw [hlc] at h1
  have h2 : IsIntegral R (c' m • x) := isIntegral_trans _ h1
  rw [Subalgebra.smul_def, hc' m le_rfl] at h2
  exact h2

theorem intCl_le (A0 : Subring L) (W : ValuationSubring L) (h : A0 ≤ W.toSubring) (b : L)
    (hb : IsIntegral A0 b) : b ∈ W := by
  have hW : IsIntegral W b := by
    obtain ⟨p, hm, hp⟩ := hb
    refine ⟨p.map (Subring.inclusion h), hm.map _, ?_⟩
    rw [eval₂_map]; exact hp
  have hI : W.valuation.Integers W :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun y => (W.valuation_le_one_iff _).mpr y.2
      exists_of_le_one := fun r hr => ⟨⟨r, (W.valuation_le_one_iff r).mp hr⟩, rfl⟩ }
  exact (W.valuation_le_one_iff b).mp (hI.isIntegral_iff_v_le_one.mp hW)

end IntegralClosureLeadingCoeff
end K
end PadicSections


namespace PadicSections
namespace K
namespace IntegralClosureLeadingCoeff

open Finset Polynomial PadicSections.K.LeadingCoeffIntegrality

variable {L : Type*} [Field L]

theorem eqW (K : Type*) [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (A0 : Subring L)
    (W W' : ValuationSubring L)
    (hc : ∀ b ∈ (integralClosure A0 L).toSubring, W.valuation b < 1 ↔ W'.valuation b < 1)
    (hK : ∀ k : K, algebraMap K L k ∈ W' → algebraMap K L k ∈ A0)
    (x : L) (hx : x ∈ W) : x ∈ W' := by
  obtain ⟨f, hf0, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  set N := f.natDegree
  let c : ℕ → L := fun i => algebraMap K L (f.coeff i)
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun i => W'.valuation (c i))
    ⟨N, by simp⟩
  have hcN : c N ≠ 0 := by
    intro h
    exact leadingCoeff_ne_zero.mpr hf0 ((map_eq_zero_iff _ (algebraMap K L).injective).mp h)
  have hcm : c m ≠ 0 := by
    intro h
    have := hmax N (by simp)
    rw [h, map_zero] at this
    exact hcN ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hvm : 0 < W'.valuation (c m) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hcm)
  let d : ℕ → L := fun i => c i / c m
  have hdK : ∀ i, d i = algebraMap K L (f.coeff i / f.coeff m) := by
    intro i; simp [d, c, map_div₀]
  have hle : ∀ i ≤ N, W'.valuation (d i) ≤ 1 := by
    intro i hi
    simp only [d, map_div₀]
    exact (div_le_one₀ hvm).mpr (hmax i (by simpa [Nat.lt_succ_iff] using hi))
  have hd : ∀ i ≤ N, d i ∈ (integralClosure A0 L).toSubring := by
    intro i hi
    have h0 : d i ∈ A0 := by
      rw [hdK i] at *
      exact hK _ ((W'.valuation_le_one_iff _).mp (by rw [← hdK i]; exact hle i hi))
    show IsIntegral A0 (d i)
    exact isIntegral_algebraMap (x := (⟨d i, h0⟩ : A0))
  have hone : ∃ i ≤ N, ¬ W'.valuation (d i) < 1 := by
    refine ⟨m, by simpa [Nat.lt_succ_iff] using hm, ?_⟩
    simp [d, div_self hcm]
  have hrel0 : ∑ i ∈ range (N + 1), c i * x ^ i = 0 := by
    rw [← hfx, aeval_eq_sum_range]; simp [c, Algebra.smul_def, N]
  have hrel : ∑ i ∈ range (N + 1), d i * x ^ i = 0 := by
    have : ∑ i ∈ range (N + 1), d i * x ^ i = (∑ i ∈ range (N + 1), c i * x ^ i) / c m := by
      rw [sum_div]; refine sum_congr rfl fun i _ => ?_; simp only [d]; ring
    rw [this, hrel0, zero_div]
  exact key _ (lcProp_intCl A0) W W' hc d N hd hle hone x hrel hx

end IntegralClosureLeadingCoeff
end K
end PadicSections

end
