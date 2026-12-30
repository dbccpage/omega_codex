import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_exists_pow_prime_pow_sub_eq_prime_mul (ζ : PadicAlgCl p) (n : ℕ) (hζ : ζ ^ (p ^ n) = ζ) (R : Subring (PadicAlgCl p))
    (hR : R = Subring.closure ((fun a : ℤ_[p] => ((a : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ}))
    (hp : ¬ IsUnit (p : R)) (y0 : R) : ∃ z : R, y0 ^ (p ^ n) - y0 = (p : R) * z := by
  have hmemR : ∀ y, y ∈ (fun a : ℤ_[p] => ((a : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ} → y ∈ R :=
    fun y hy => hR ▸ Subring.subset_closure hy
  have hIne : Ideal.span {(p : R)} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  have : Nontrivial (R ⧸ Ideal.span {(p : R)}) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have hp0 : ((p : ℕ) : R ⧸ Ideal.span {(p : R)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have : CharP (R ⧸ Ideal.span {(p : R)}) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
  have hle : Subring.closure ((fun a : ℤ_[p] => ((a : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ}) ≤
      (((iterateFrobenius (R ⧸ Ideal.span {(p : R)}) p n).eqLocus (RingHom.id _)).comap
        (Ideal.Quotient.mk (Ideal.span {(p : R)}))).map R.subtype := by
    rw [Subring.closure_le]
    rintro y (⟨a, -, rfl⟩ | hy)
    · obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range a
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
      obtain ⟨b, hb⟩ := hm
      have hbR : ((b : ℚ_[p]) : PadicAlgCl p) ∈ R := hmemR _ (Or.inl ⟨b, Set.mem_univ _, rfl⟩)
      refine ⟨(m : R) + (p : R) * ⟨_, hbR⟩, ?_, ?_⟩
      · show iterateFrobenius _ p n (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
        rw [map_add, map_mul, map_natCast, map_natCast, hp0, zero_mul, add_zero, map_natCast]
      · simp only [Subring.coe_subtype, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast]
        have : a = (m : ℤ_[p]) + b * p := by rw [hb]; ring
        rw [this]
        push_cast
        ring
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      refine ⟨⟨ζ, hmemR _ (Or.inr rfl)⟩, ?_, rfl⟩
      show iterateFrobenius _ p n (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
      rw [iterateFrobenius_def, ← map_pow]
      congr 1
      exact Subtype.ext (by simp [hζ])
  have key : (Ideal.Quotient.mk (Ideal.span {(p : R)}) y0) ^ (p ^ n) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) y0 := by
    have hy0 : (y0 : PadicAlgCl p) ∈ Subring.closure ((fun a : ℤ_[p] => ((a : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ}) := by
      rw [← hR]; exact y0.2
    obtain ⟨w, hw, hwx⟩ := hle hy0
    have : w = y0 := Subtype.ext hwx
    subst this
    have h2 : iterateFrobenius _ p n (Ideal.Quotient.mk (Ideal.span {(p : R)}) w) =
        Ideal.Quotient.mk (Ideal.span {(p : R)}) w := hw
    rw [iterateFrobenius_def] at h2
    exact h2
  have hmem : y0 ^ (p ^ n) - y0 ∈ Ideal.span {(p : R)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, key, sub_self]
  rw [Ideal.mem_span_singleton'] at hmem
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, by rw [← hz, mul_comm]⟩

end Hzk
end G
end PadicSections
