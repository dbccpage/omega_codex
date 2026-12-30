import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.LeadingCoefficient

namespace PadicSections.G.LaurentExpansionExistence

open PadicSections.G.UniformizerValuationBounds

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : PadicSections.B.HPlace Ω F)

theorem zpow_le_zpow_of_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (ha0 : a ≠ 0) (ha : a ≤ 1)
    {m n : ℤ} (h : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have e : n = m + k := by omega
  rw [e, zpow_add₀ ha0, zpow_natCast]
  calc a ^ m * a ^ k ≤ a ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' ha k)
    _ = a ^ m := mul_one _

def IsLaurentExpansion (t f : F) (a : ℤ → Ω) : Prop :=
  ∃ M : ℤ, (∀ i, M < i → a i = 0) ∧ ∀ N : ℕ,
    V.1.valuation (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (a i) * t ^ (-i)) ≤
      V.1.valuation t ^ ((N : ℤ) + 1)

noncomputable def st (t g : F) (k : ℤ) : Ω := by
  classical
  exact if h : ∃ c : Ω, V.1.valuation (g - algebraMap Ω F c * t ^ k) ≤ V.1.valuation t ^ (k + 1)
    then h.choose else 0

noncomputable def rm (t f : F) (M : ℤ) : ℕ → F
  | 0 => f
  | n + 1 => rm t f M n - algebraMap Ω F (st V t (rm t f M n) ((n : ℤ) - M)) * t ^ ((n : ℤ) - M)

noncomputable def co (t f : F) (M : ℤ) (i : ℤ) : Ω :=
  if i ≤ M then st V t (rm V t f M (M - i).toNat) (((M - i).toNat : ℤ) - M) else 0

theorem valuation_laurentRemainder_le {t : F} (ht : PadicSections.B.IsUnif V t)
    (hres : ∀ u ∈ V.1, ∃ a : Ω, V.1.valuation (u - algebraMap Ω F a) < 1)
    {f : F} {M : ℤ} (hf : V.1.valuation f ≤ V.1.valuation t ^ (-M)) :
    ∀ n : ℕ, V.1.valuation (rm V t f M n) ≤ V.1.valuation t ^ ((n : ℤ) - M) := by
  intro n
  induction n with
  | zero => simpa [rm] using hf
  | succ n ih =>
    have h := PadicSections.G.LaurentExpansionInduction.step V ht hres ih
    have hs : V.1.valuation (rm V t f M n - algebraMap Ω F (st V t (rm V t f M n) ((n : ℤ) - M)) *
        t ^ ((n : ℤ) - M)) ≤ V.1.valuation t ^ ((n : ℤ) - M + 1) := by
      unfold st
      rw [dif_pos h]
      exact h.choose_spec
    simp only [rm]
    have e : ((n + 1 : ℕ) : ℤ) - M = (n : ℤ) - M + 1 := by push_cast; ring
    rw [e]; exact hs

theorem sub_sum_range_eq_laurentRemainder (t f : F) (M : ℤ) (K : ℕ) :
    f - ∑ n ∈ Finset.range K, algebraMap Ω F (st V t (rm V t f M n) ((n : ℤ) - M)) *
      t ^ ((n : ℤ) - M) = rm V t f M K := by
  induction K with
  | zero => simp [rm]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    rfl

theorem reidx (t f : F) (M : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (co V t f M i) * t ^ (-i) =
      ∑ n ∈ Finset.range (N + M + 1).toNat,
        algebraMap Ω F (st V t (rm V t f M n) ((n : ℤ) - M)) * t ^ ((n : ℤ) - M) := by
  refine Finset.sum_nbij' (fun i => (M - i).toNat) (fun n => M - n) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have e : ((M - i).toNat : ℤ) - M = -i := by omega
    simp only [co, if_pos hi.2, e]

theorem exist {t : F} (ht : PadicSections.B.IsUnif V t)
    (hres : ∀ u ∈ V.1, ∃ a : Ω, V.1.valuation (u - algebraMap Ω F a) < 1)
    {f : F} {M : ℤ} (hf : V.1.valuation f ≤ V.1.valuation t ^ (-M)) :
    (∀ i, M < i → co V t f M i = 0) ∧ ∀ N : ℕ,
      V.1.valuation (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (co V t f M i) * t ^ (-i)) ≤
        V.1.valuation t ^ ((N : ℤ) + 1) := by
  refine ⟨fun i hi => by simp [co, not_le.2 hi], fun N => ?_⟩
  rw [reidx, sub_sum_range_eq_laurentRemainder]
  refine (valuation_laurentRemainder_le V ht hres hf _).trans ?_
  exact zpow_le_zpow_of_le_one (PadicSections.B.Voc_unif_ne_zero V ht) ht.1.le (by omega)

end PadicSections.G.LaurentExpansionExistence
