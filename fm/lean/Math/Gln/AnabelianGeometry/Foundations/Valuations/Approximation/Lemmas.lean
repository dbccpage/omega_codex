import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ValuationSubrings
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ResidueSubfield

noncomputable section

namespace PadicSections
namespace G

theorem ne_top_of_exists_inertAt {K : Type} [Field K] {W : ValuationSubring (HE.Cl K)}
    (h : ∃ x : HE.GK K, x ≠ 1 ∧ HE.InertAt x W) : W ≠ ⊤ := by
  rintro rfl
  obtain ⟨x, hx1, -, hx⟩ := h
  apply hx1
  ext a
  have h1 := hx a (ValuationSubring.mem_top a)
  by_contra hne
  have h0 : x a - a ≠ 0 := sub_ne_zero.2 (by simpa using hne)
  rw [valuation_lt_one_iff_of_ne_zero _ h0] at h1
  exact h1.2 (ValuationSubring.mem_top _)

theorem exists_pow_eq_one_ne_one (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r.Prime) (hpr : p < r) :
    ∃ ζ : HE.RatFuncZModClosure p, ζ ^ r = 1 ∧ ζ ≠ 1 := by
  have := charP_ratFuncClosure p
  have hr0 : (r : HE.RatFuncZModClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (HE.RatFuncZModClosure p) p]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).1 h
    omega
  have : NeZero (r : HE.RatFuncZModClosure p) := ⟨hr0⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic r (HE.RatFuncZModClosure p)) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hr.pos).ne')
  have hprim := (Polynomial.isRoot_cyclotomic_iff).1 hζ
  exact ⟨ζ, hprim.pow_eq_one, hprim.ne_one hr.one_lt⟩

theorem rootOfUnity_frobenius_fixed_of_congr (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r.Prime) (hpr : p < r)
    (W : ValuationSubring (HE.RatFuncZModClosure p)) (ζ : HE.RatFuncZModClosure p) (hζr : ζ ^ r = 1) (m : ℕ)
    (hv : W.valuation (ζ ^ (p ^ m) - ζ) < 1) : ζ ^ (p ^ m) = ζ := by
  have := charP_ratFuncClosure p
  have hferm : ζ ^ (p ^ (r - 1)) = ζ := by
    have : Fact r.Prime := ⟨hr⟩
    have hp0 : (p : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact absurd (Nat.le_of_dvd (Fact.out : p.Prime).pos h) (by omega)
    have h1 := ZMod.pow_card_sub_one_eq_one hp0
    have h2 : (p ^ (r - 1)) % r = 1 := by
      have h3 : ((p ^ (r - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by push_cast; exact h1
      rw [ZMod.natCast_eq_natCast_iff'] at h3
      rw [h3, Nat.mod_eq_of_lt hr.one_lt]
    rw [← Nat.mod_add_div (p ^ (r - 1)) r, h2, pow_add, pow_mul, hζr, one_pow, mul_one, pow_one]
  set y := ζ ^ (p ^ m) - ζ with hydef
  have hy : y ^ (p ^ (r - 1)) = y := by
    rw [hydef, sub_pow_char_pow, ← pow_mul, mul_comm (p ^ m), pow_mul, hferm]
  by_contra hne
  have hy0 : y ≠ 0 := sub_ne_zero.2 hne
  have hq : 2 ≤ p ^ (r - 1) := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by have := hr.two_le; omega) p)
  have h4 := valuation_eq_one_of_pow_eq_self₂ W hq hy hy0
  rw [h4] at hv
  exact lt_irrefl _ hv

theorem exists_finset_agree_on_finite_extension {K : Type} [Field K] (L : IntermediateField K (HE.Cl K))
    [FiniteDimensional K L] :
    ∃ T : Finset (HE.GK K), ∀ h : HE.GK K, ∃ g ∈ T, ∀ x ∈ L, g.symm x = h.symm x := by
  classical
  let ρ : HE.GK K → (L →ₐ[K] HE.Cl K) := fun h => (h.symm : HE.Cl K →ₐ[K] HE.Cl K).comp L.val
  let sel : (L →ₐ[K] HE.Cl K) → HE.GK K := fun φ => if hφ : ∃ g, ρ g = φ then hφ.choose else 1
  refine ⟨(Set.toFinite (Set.range ρ)).toFinset.image sel, fun h => ⟨sel (ρ h),
    Finset.mem_image.2 ⟨ρ h, (Set.Finite.mem_toFinset _).2 ⟨h, rfl⟩, rfl⟩, fun x hx => ?_⟩⟩
  have hex : ∃ g, ρ g = ρ h := ⟨h, rfl⟩
  have h1 : sel (ρ h) = hex.choose := dif_pos hex
  have h2 := congrArg (fun φ : L →ₐ[K] HE.Cl K => φ ⟨x, hx⟩) hex.choose_spec
  rw [h1]
  simpa [ρ] using h2

end G
end PadicSections
