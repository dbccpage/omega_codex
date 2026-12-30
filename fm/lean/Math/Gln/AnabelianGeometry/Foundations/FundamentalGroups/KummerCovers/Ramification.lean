import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.TotallyRamified
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem gLCovRam : KummerCoverRamificationIndex := by
  intro k F F₁ _ _ _ _ _ _ _ _ hF hF₁ l hl hdim f y hf0 hy V W hO t t₁ ht ht₁ m hm hf
  obtain ⟨-, -, hdv, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, -, hdv₁, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F₁ hF₁
  have hcop : IsCoprime m (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl
    have := Int.gcd_dvd_right m (l : ℤ)
    rcases (Nat.dvd_prime hl).1 (by exact_mod_cast Int.natAbs_dvd_natAbs.2 this |>.trans (by simp)) with h | h
    · exact h
    · exfalso
      apply hm
      have h2 := Int.gcd_dvd_left m (l : ℤ)
      rw [h] at h2
      exact h2
  obtain ⟨a, b, hab⟩ := hcop
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero, eq_comm, map_eq_zero] at hy
    exact hf0 hy
  set T : F₁ := algebraMap F F₁ t with hT
  set g : F := f ^ a * t ^ ((l : ℤ) * b) with hg
  set Y : F₁ := y ^ a * T ^ b with hY
  have e1 : Y ^ l = y ^ (a * l) * T ^ (b * l) := by
    rw [hY, mul_pow, ← zpow_natCast (y ^ a), ← zpow_natCast (T ^ b), ← zpow_mul, ← zpow_mul]
  have e2 : algebraMap F F₁ g = y ^ ((l : ℤ) * a) * T ^ ((l : ℤ) * b) := by
    rw [hg, map_mul, map_zpow₀, map_zpow₀, ← hy, ← zpow_natCast y l, ← zpow_mul]
  have hYl : Y ^ l = algebraMap F F₁ g := by
    rw [e1, e2]
    congr 2 <;> ring
  have hvt : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hgv : V.1.valuation g = V.1.valuation t ^ (1 : ℤ) := by
    rw [hg, map_mul, map_zpow₀, map_zpow₀, hf, ← zpow_mul, ← zpow_add₀ hvt]
    congr 1
    linear_combination hab
  exact (kummer_totallyRamified_valuation_eq hdv hdv₁ hO hl hYl hdim ht ht₁ (Or.inl rfl) hgv).1

end G
end PadicSections
