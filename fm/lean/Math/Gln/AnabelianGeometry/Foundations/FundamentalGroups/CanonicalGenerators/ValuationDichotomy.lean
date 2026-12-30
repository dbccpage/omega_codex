import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.GeneratorUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace LayerCanonicalDichotomy

open B FrattiniFrame

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem valuation_pow_dichotomy (hb : twBase k L A l) (W : towerPlace k L A l S) (V : HPlace k L)
    (hV : W.1.comap (algebraMap L _) = V.1) {t : L} (ht : IsUnif V t)
    (M : IntermediateField L (twT k L A l S)) (b : ℕ) {y : twT k L A l S} (hyM : y ∈ M)
    (hy : y ≠ 0) :
    (∃ m : ℤ, W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1) ∨
      ∃ y0 ∈ M, y0 ≠ 0 ∧ W.1.valuation y0 ^ (l ^ b) = W.1.valuation (algebraMap L _ t) := by
  obtain ⟨π, e, hπ0, hj, hte, -⟩ := UniformizerRootLayer.layer hb W V hV ht y
  obtain ⟨j, hyj⟩ := hj hy
  have hl := hb.2.2.2.2.1
  have hvπ : W.1.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have ht0 : algebraMap L (twT k L A l S) t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hte; exact pow_ne_zero _ hvπ hte.symm
  by_cases hd : ((l ^ e : ℕ) : ℤ) ∣ j * ((l ^ b : ℕ) : ℤ)
  · obtain ⟨m, hm⟩ := hd
    left
    refine ⟨m, ?_⟩
    rw [map_mul, map_pow, map_zpow₀, hyj, hte, CanonicalGeneratorUniqueness.zpow_pow_mul_pow_zpow_neg hvπ, hm, sub_self, zpow_zero]
  · right
    set d := Int.gcd j ((l ^ e : ℕ) : ℤ) with hdd
    have hdl : d ∣ l ^ e := by
      have := Int.gcd_dvd_right (a := j) (b := ((l ^ e : ℕ) : ℤ))
      exact Int.natCast_dvd_natCast.1 (by simpa [hdd] using this)
    obtain ⟨s, hse, hsd⟩ := (Nat.dvd_prime_pow hl).1 hdl
    have hdj : (d : ℤ) ∣ j := by rw [hdd]; exact Int.gcd_dvd_left j _
    have hsb : s + b < e := by
      by_contra hcon
      apply hd
      rw [hsd] at hdj
      obtain ⟨q, hq⟩ := hdj
      refine ⟨q * ((l ^ (s + b - e) : ℕ) : ℤ), ?_⟩
      rw [hq]
      have : (l ^ s : ℕ) * l ^ b = l ^ e * l ^ (s + b - e) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h2 : (((l ^ s : ℕ) : ℤ)) * ((l ^ b : ℕ) : ℤ) = ((l ^ e : ℕ) : ℤ) * ((l ^ (s + b - e) : ℕ) : ℤ) := by
        exact_mod_cast this
      linear_combination q * h2
    have hbz := Int.gcd_eq_gcd_ab j ((l ^ e : ℕ) : ℤ)
    set x := Int.gcdA j ((l ^ e : ℕ) : ℤ)
    set w := Int.gcdB j ((l ^ e : ℕ) : ℤ)
    refine ⟨(y ^ x * algebraMap L _ t ^ w) ^ (l ^ (e - b - s)), ?_, ?_, ?_⟩
    · exact pow_mem (mul_mem (zpow_mem hyM _) (zpow_mem (M.algebraMap_mem t) _)) _
    · exact pow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hy) (zpow_ne_zero _ ht0))
    · rw [map_pow, map_mul, map_zpow₀, map_zpow₀, hyj, hte, ← pow_mul]
      rw [← zpow_natCast (W.1.valuation π) (l ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hvπ,
        ← hbz, ← hdd, hsd, ← zpow_natCast _ (l ^ (e - b - s) * l ^ b), ← zpow_mul]
      congr 1
      push_cast
      rw [← pow_add, ← pow_add]
      congr 1
      omega

end LayerCanonicalDichotomy
end G
end PadicSections
