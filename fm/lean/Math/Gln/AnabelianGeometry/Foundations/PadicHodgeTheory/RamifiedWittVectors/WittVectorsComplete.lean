import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.WittVectorAdicCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [CommRing k] [CharP k p] [PerfectRing k p]

theorem wittVector_constantCoeff_eq_zero_iff (a : WittVector p k) : WittVector.constantCoeff a = 0 ↔ ∃ b, a = (p : WittVector p k) * b := by
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [← hb, mul_comm]⟩
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [hb, mul_comm]⟩

theorem witt_eq_zero_of_p_mul_eq_zero (a : WittVector p k) (h : (p : WittVector p k) * a = 0) : a = 0 :=
  WittVector.eq_zero_of_p_mul_eq_zero a (by rw [mul_comm]; exact h)

theorem wittVector_mem_span_pow_smul_top_iff (n : ℕ) (y : WittVector p k) :
    y ∈ (Ideal.span {(p : WittVector p k)} ^ n • (⊤ : Submodule (WittVector p k) (WittVector p k))) ↔
      ∃ b, y = (p : WittVector p k) ^ n * b := by
  simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [← hb, mul_comm]⟩
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [hb, mul_comm]⟩

theorem wittVector_eq_zero_of_forall_pow_dvd (y : WittVector p k) (h : ∀ n, ∃ b, y = (p : WittVector p k) ^ n * b) : y = 0 := by
  have hH : IsHausdorff (Ideal.span {(p : WittVector p k)}) (WittVector p k) := inferInstance
  apply hH.haus'
  intro n
  rw [SModEq.zero, wittVector_mem_span_pow_smul_top_iff]
  exact h n

theorem witt_exists_adic_sum (a : ℕ → WittVector p k) : ∃ s, ∀ N, ∃ b,
    s = ∑ n ∈ Finset.range N, (p : WittVector p k) ^ n * a n + (p : WittVector p k) ^ N * b := by
  have hP : IsPrecomplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) := inferInstance
  set f : ℕ → WittVector p k := fun N => ∑ n ∈ Finset.range N, (p : WittVector p k) ^ n * a n
  have hf : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (Ideal.span {(p : WittVector p k)} ^ m •
      (⊤ : Submodule (WittVector p k) (WittVector p k)))] := by
    intro m n hmn
    rw [SModEq.sub_mem, wittVector_mem_span_pow_smul_top_iff]
    refine ⟨-∑ i ∈ Finset.range (n - m), (p : WittVector p k) ^ i * a (m + i), ?_⟩
    simp only [f]
    rw [← Finset.sum_range_add_sum_Ico _ hmn, Finset.sum_Ico_eq_sum_range]
    simp only [pow_add, mul_neg, Finset.mul_sum]
    ring_nf
  obtain ⟨L, hL⟩ := hP.prec' f hf
  refine ⟨L, fun N => ?_⟩
  have := hL N
  rw [SModEq.sub_mem, wittVector_mem_span_pow_smul_top_iff] at this
  obtain ⟨b, hb⟩ := this
  exact ⟨-b, by rw [mul_neg, ← sub_eq_add_neg, ← hb]; simp [f]⟩
end PadicSections.G.WittVectorAdicCompleteness
