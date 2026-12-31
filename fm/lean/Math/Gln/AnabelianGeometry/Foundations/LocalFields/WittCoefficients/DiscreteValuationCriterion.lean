import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {W : Type} [CommRing W] [IsDomain W]

theorem irreducible_of_isUnit_or_dvd (p : W) (hp0 : p ≠ 0) (hnu : ¬ IsUnit p)
    (hloc : ∀ x : W, IsUnit x ∨ p ∣ x) : Irreducible p := by
  refine irreducible_iff.2 ⟨hnu, fun a b hab => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨a', rfl⟩ := (hloc a).resolve_left hc.1
  obtain ⟨b', rfl⟩ := (hloc b).resolve_left hc.2
  have h1 : p * (1 - p * (a' * b')) = 0 := by
    have : p * (1 - p * (a' * b')) = p - p * a' * (p * b') := by ring
    rw [this, ← hab, sub_self]
  have h2 : 1 - p * (a' * b') = 0 := (mul_eq_zero.1 h1).resolve_left hp0
  exact hnu (IsUnit.of_mul_eq_one (a' * b') (by rw [sub_eq_zero] at h2; exact h2.symm))

omit [IsDomain W] in
theorem eq_zero_of_forall_pow_dvd_of_isHausdorff (p : W) [IsHausdorff (Ideal.span {p}) W] (x : W)
    (hx : ∀ n : ℕ, p ^ n ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I := Ideal.span {p}) inferInstance x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hx n

theorem isDiscreteValuationRing_of_unit_or_dvd (p : W) (hp0 : p ≠ 0) (hnu : ¬ IsUnit p)
    (hloc : ∀ x : W, IsUnit x ∨ p ∣ x) (hH : ∀ x : W, (∀ n : ℕ, p ^ n ∣ x) → x = 0) :
    IsDiscreteValuationRing W := by
  classical
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p, irreducible_of_isUnit_or_dvd p hp0 hnu hloc, fun {x} hx => ?_⟩
  have hex : ∃ n, ¬ p ^ n ∣ x := by
    by_contra hc; push Not at hc; exact hx (hH x hc)
  let n0 := Nat.find hex
  have hn0 : ¬ p ^ n0 ∣ x := Nat.find_spec hex
  have hpos : n0 ≠ 0 := by
    intro h; apply hn0; rw [h, pow_zero]; exact one_dvd x
  have hd : p ^ (n0 - 1) ∣ x := by
    have := Nat.find_min hex (m := n0 - 1) (by omega)
    push Not at this; exact this
  obtain ⟨u, hu⟩ := hd
  have huu : IsUnit u := by
    refine (hloc u).resolve_right fun ⟨v, hv⟩ => hn0 ⟨v, ?_⟩
    rw [hu, hv, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]
  exact ⟨n0 - 1, huu.unit, by rw [IsUnit.unit_spec, hu]⟩

end

end Hzk
end G
end PadicSections
