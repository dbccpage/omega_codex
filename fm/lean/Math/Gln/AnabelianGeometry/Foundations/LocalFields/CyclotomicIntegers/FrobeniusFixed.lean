import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.RootOfUnitySubOne

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicFrobeniusFixed

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits CyclotomicIntegersLocal CyclotomicUniformizerCandidate

variable (l : ℕ) [Fact l.Prime]

theorem frob_fix {N : ℕ} (hN : 1 ≤ N) {p : PadicAlgCl l} (hp : p ∈ PadicCyclotomicIntegers l N)
    (hl : Dvd l N p (l : PadicAlgCl l)) {ζ : PadicAlgCl l} (hζ : IsPrimitiveRoot ζ N)
    {f m t : ℕ} (hq : l ^ f = 1 + m * t) (hζm : Dvd l N p (ζ ^ m - 1)) :
    ∀ x ∈ PadicCyclotomicIntegers l N, Dvd l N p (x ^ (l ^ f) - x) := by
  have : NeZero N := ⟨by omega⟩
  set p' : PadicCyclotomicIntegers l N := ⟨p, hp⟩
  set I := Ideal.span {p'}
  set mk := Ideal.Quotient.mk I
  have hmk0 : ∀ z : PadicCyclotomicIntegers l N, Dvd l N p (z : PadicAlgCl l) → mk z = 0 := by
    rintro z ⟨y, hy, hz⟩
    apply Ideal.Quotient.eq_zero_iff_mem.2
    refine Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, p', hz]; ring
  have hl0 : ((l : ℕ) : PadicCyclotomicIntegers l N ⧸ I) = 0 := by
    rw [← map_natCast mk]; exact hmk0 _ (by simpa using hl)
  obtain ⟨F, hF⟩ := frob l hl0 f
  set ζ' : PadicCyclotomicIntegers l N := ⟨ζ, root_mem l hζ.pow_eq_one⟩
  have hζ1 : mk ζ' ^ m = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one mk, ← map_sub]
    exact hmk0 _ (by simpa [ζ'] using hζm)
  have hFζ : F (mk ζ') = mk ζ' := by
    rw [hF, hq, pow_add, pow_one, pow_mul, hζ1, one_pow, mul_one]
  let S : Subring (PadicCyclotomicIntegers l N) := (F.eqLocus (RingHom.id _)).comap mk
  have hT : PadicCyclotomicIntegers l N ≤ S.map (PadicCyclotomicIntegers l N).subtype := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨c, rfl⟩ | hy)
    · have hc := PadicInt.sub_zmodRepr_mem c
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hc
      obtain ⟨s, hs⟩ := hc
      have hsm : iK l s ∈ PadicCyclotomicIntegers l N := Subring.subset_closure (Or.inl ⟨s, rfl⟩)
      refine ⟨((c.zmodRepr : ℕ) : PadicCyclotomicIntegers l N) + ⟨iK l s, hsm⟩ * ((l : ℕ) : PadicCyclotomicIntegers l N), ?_, ?_⟩
      · show F (mk _) = mk _
        rw [map_add, map_mul, map_natCast, map_natCast, hl0, mul_zero, add_zero, map_natCast]
      · show ((c.zmodRepr : ℕ) : PadicAlgCl l) + iK l s * (l : PadicAlgCl l) = iK l c
        have : c = (c.zmodRepr : ℤ_[l]) + s * (l : ℤ_[l]) := by rw [hs]; ring
        conv_rhs => rw [this]
        simp [map_add, map_mul, map_natCast]
    · obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (show y ^ N = 1 from hy)
      refine ⟨ζ' ^ k, ?_, rfl⟩
      show F (mk _) = mk _
      rw [map_pow, map_pow, hFζ]
  intro x hx
  obtain ⟨x', hx', rfl⟩ := hT hx
  have h1 : F (mk x') = mk x' := hx'
  rw [hF, ← map_pow, ← sub_eq_zero, ← map_sub] at h1
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  refine ⟨y, y.2, ?_⟩
  have := congrArg Subtype.val hy
  push_cast at this
  simp only [Subring.coe_subtype]
  rw [← this, mul_comm]

end CyclotomicFrobeniusFixed
end G
end PadicSections
