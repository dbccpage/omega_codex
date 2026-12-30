import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {K : Type} [Field K] {O : Type} [CommRing O] (f : O →+* K)

def ValuationCentre (v : ValuationSubring K) (hv : ∀ o, f o ∈ v) : Ideal O :=
  Ideal.comap (f.codRestrict v hv) (IsLocalRing.maximalIdeal v)

theorem mem_valuationCentre_iff (v : ValuationSubring K) (hv : ∀ o, f o ∈ v) (o : O) :
    o ∈ ValuationCentre f v hv ↔ v.valuation (f o) < 1 := by
  unfold ValuationCentre
  rw [Ideal.mem_comap, v.valuation_lt_one_iff]
  rfl

instance isPrime_valuationCentre [IsDomain O] (v : ValuationSubring K) (hv : ∀ o, f o ∈ v) : (ValuationCentre f v hv).IsPrime :=
  Ideal.comap_isPrime _ _

theorem exists_eq_div_notMem_valuationCentre [IsDedekindDomain O] (hf : Function.Injective f)
    (hfrac : ∀ x : K, ∃ b c : O, c ≠ 0 ∧ x = f b / f c)
    (v : ValuationSubring K) (hv : ∀ o, f o ∈ v) (hP : ValuationCentre f v hv ≠ ⊥) (x : K) (hx : x ∈ v) :
    ∃ a s : O, s ∉ ValuationCentre f v hv ∧ x = f a / f s := by
  set P := ValuationCentre f v hv with hPdef
  obtain ⟨b, c, hc, rfl⟩ := hfrac x
  have hfc : f c ≠ 0 := (map_ne_zero_iff f hf).2 hc
  by_cases hb : b = 0
  · refine ⟨0, 1, ?_, by simp [hb]⟩
    exact (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top inferInstance)
  have hfb : f b ≠ 0 := (map_ne_zero_iff f hf).2 hb
  let L := Localization.AtPrime P
  have hinj : Function.Injective (algebraMap O L) :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors P)
  have : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hP L
  have hs0 : ∀ s : P.primeCompl, (s : O) ≠ 0 := fun s h => s.2 (h ▸ P.zero_mem)
  have hfs : ∀ s : P.primeCompl, f s ≠ 0 := fun s => (map_ne_zero_iff f hf).2 (hs0 s)
  have key : ∀ (b c : O) (γ : L), algebraMap O L b = algebraMap O L c * γ →
      ∃ (d : O) (s : P.primeCompl), (s : O) * b = c * d := by
    intro b c γ h
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl γ
    refine ⟨d, s, hinj ?_⟩
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← IsLocalization.mk'_one (M := P.primeCompl) L b,
      IsLocalization.mk'_eq_iff_eq] at h
    simpa using h
  rcases ValuationRing.dvd_total (algebraMap O L c) (algebraMap O L b) with ⟨γ, h⟩ | ⟨γ, h⟩
  · obtain ⟨d, s, hs⟩ := key b c γ h
    refine ⟨d, s, s.2, ?_⟩
    rw [div_eq_div_iff hfc (hfs s), ← map_mul, ← map_mul]
    congr 1
    first | linear_combination hs | linear_combination -hs
  · obtain ⟨d, s, hs⟩ := key c b γ h
    by_cases hd : d ∈ P
    · exfalso
      have hd' := (mem_valuationCentre_iff f v hv d).1 hd
      have hs' : v.valuation (f s) = 1 := by
        have h1 : v.valuation (f s) ≤ 1 := (v.valuation_le_one_iff _).2 (hv s)
        refine le_antisymm h1 (not_lt.1 fun hlt => s.2 ((mem_valuationCentre_iff f v hv s).2 hlt))
      have hx1 : v.valuation (f b / f c) ≤ 1 := (v.valuation_le_one_iff _).2 hx
      have heq : f c / f b = f d / f s := by
        rw [div_eq_div_iff hfb (hfs s), ← map_mul, ← map_mul]
        congr 1
        first | linear_combination hs | linear_combination -hs
      have hinv : v.valuation (f c / f b) < 1 := by
        rw [heq, map_div₀, hs', div_one]; exact hd'
      have : v.valuation ((f b / f c) * (f c / f b)) < 1 := by
        rw [map_mul]
        calc v.valuation (f b / f c) * v.valuation (f c / f b) ≤ 1 * v.valuation (f c / f b) :=
              mul_le_mul_left hx1 _
          _ < 1 := by rw [one_mul]; exact hinv
      rw [div_mul_div_comm, mul_comm (f b), div_self (mul_ne_zero hfc hfb), map_one] at this
      exact lt_irrefl _ this
    · refine ⟨s, d, hd, ?_⟩
      have hfd : f d ≠ 0 := by
        intro h0
        apply hfc
        have := congrArg f hs
        rw [map_mul, map_mul, h0, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_left (hfs s)
      rw [div_eq_div_iff hfc hfd, ← map_mul, ← map_mul]
      congr 1
      first | linear_combination hs | linear_combination -hs

end

end Hzk
end G
end PadicSections
