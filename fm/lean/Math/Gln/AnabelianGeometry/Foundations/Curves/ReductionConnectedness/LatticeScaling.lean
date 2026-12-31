import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticeStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Idempotent

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

theorem GrdNineCLatScale_den {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) (S : Finset k₁) :
    ∃ c : O, c ≠ 0 ∧ ∀ κ ∈ S, (c : k₁) * κ ∈ O := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert κ S _ ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    by_cases h : (c : k₁) * κ ∈ O
    · refine ⟨c, hc0, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h
      · exact hc x hx
    · have hne : (c : k₁) * κ ≠ 0 := fun h0 => h (h0 ▸ O.zero_mem)
      have hinv : ((c : k₁) * κ)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left h
      refine ⟨c * ⟨_, hinv⟩, ?_, fun x hx => ?_⟩
      · refine mul_ne_zero hc0 fun h0 => ?_
        have := congrArg Subtype.val h0
        exact inv_ne_zero hne this
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · have e : ((c * ⟨_, hinv⟩ : O) : k₁) * x = 1 := by
            show (c : k₁) * ((c : k₁) * x)⁻¹ * x = 1
            calc (c : k₁) * ((c : k₁) * x)⁻¹ * x = ((c : k₁) * x) * ((c : k₁) * x)⁻¹ := by ring
              _ = 1 := mul_inv_cancel₀ hne
          rw [e]; exact O.one_mem
        · have e : ((c * ⟨_, hinv⟩ : O) : k₁) * x = ((c : k₁) * x) * ((c : k₁) * κ)⁻¹ := by
            show (c : k₁) * ((c : k₁) * κ)⁻¹ * x = _
            ring
          rw [e]; exact O.mul_mem _ _ (hc x hx) hinv

theorem GrdNineCLatScale_holds : IntegralElementScaling := by
  intro k₁ L _ _ _ p O z hS t ht α hα
  obtain ⟨f, hfm, hf0⟩ := hα
  set m := f.natDegree
  have hrel : α ^ m + ∑ i ∈ Finset.range m,
      (f.coeff i : L) * α ^ i = 0 := by
    have e := hf0
    rw [hfm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at e
    simpa [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] using e
  have hP : ∀ i, ∃ P : Polynomial k₁, Polynomial.aeval t P = (f.coeff i : L) := by
    intro i
    have h2 := (SetLike.ext_iff.1 (Algebra.adjoin_singleton_eq_range_aeval k₁ t) (f.coeff i : L)).1 (f.coeff i).2
    exact (AlgHom.mem_range _).1 h2
  choose P hPt using hP
  obtain ⟨c, hc0, hcS⟩ := GrdNineCLatScale_den O ((Finset.range m).biUnion
    fun i => (Finset.range ((P i).natDegree + 1)).image fun n => (P i).coeff n)
  refine ⟨c, hc0, fun W hW => ?_⟩
  have htW : t ∈ W := by
    rcases ht with rfl | rfl
    · exact gauss_parameter_mem hW
    · exact gauss_parameter_inv_mem hW
  have hOW : ∀ e : O, algebraMap k₁ L (e : k₁) ∈ W := by
    intro e
    have h : (e : k₁) ∈ W.comap (algebraMap k₁ L) := by rw [hW.1]; exact e.2
    exact ValuationSubring.mem_comap.1 h
  set C := algebraMap k₁ L (c : k₁)
  have hcoef : ∀ i ∈ Finset.range m, C ^ (m - i) * (f.coeff i : L) ∈ W := by
    intro i hi
    have hi' : i < m := Finset.mem_range.1 hi
    rw [← hPt i, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine W.sum_mem fun n hn => ?_
    have hκ : (c : k₁) * (P i).coeff n ∈ O := hcS _ (Finset.mem_biUnion.2 ⟨i, hi,
      Finset.mem_image.2 ⟨n, hn, rfl⟩⟩)
    obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
    have e : C ^ (m - i) * ((P i).coeff n • t ^ n) =
        algebraMap k₁ L ((c : k₁) ^ k * ((c : k₁) * (P i).coeff n)) * t ^ n := by
      rw [Algebra.smul_def, map_mul, map_mul, map_pow, hk, pow_succ]
      ring
    rw [e]
    refine W.mul_mem _ _ ?_ (W.pow_mem htW _)
    exact hOW ⟨_, O.mul_mem _ _ (O.pow_mem c.2 _) hκ⟩
  apply GrdNineCIdA_monic W (C * α) m (fun i => C ^ (m - (i : ℕ)) * (f.coeff i : L))
    (fun i => hcoef i (Finset.mem_range.2 i.2))
  rw [Fin.sum_univ_eq_sum_range (fun i => C ^ (m - i) * (f.coeff i : L) * (C * α) ^ i) m]
  have e2 : ∑ i ∈ Finset.range m, C ^ (m - i) * (f.coeff i : L) * (C * α) ^ i =
      C ^ m * ∑ i ∈ Finset.range m, (f.coeff i : L) * α ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := (Finset.mem_range.1 hi).le
    rw [mul_pow]
    have : C ^ m = C ^ (m - i) * C ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this]; ring
  rw [e2, mul_pow, ← mul_add, hrel, mul_zero]

end G
end PadicSections
