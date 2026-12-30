import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages

universe u

namespace PadicSections
namespace Y

open B

theorem zpow_le_zpow_of_lt_one_of_ne_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (hx0 : x ≠ 0)
    (hx1 : x < 1) {m n : ℤ} (h : m ≤ n) : x ^ n ≤ x ^ m :=
  zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hx0) hx1.le h

theorem formPolesAtSinglePlace_holds : PadicSections.Y.FormPolesAtSinglePlace := by
  classical
  intro K' F _ _ _ Q Q' t k gth c N a hk hg V tV htV
  obtain ⟨h₀, hω, hh₀⟩ := hg V tV htV
  refine ⟨(algebraMap K' F c * k - 1) ^ a * h₀, ?_, ?_⟩
  · rw [mul_smul, hω, smul_smul]
  · have hv0 : V.1.valuation tV ≠ 0 := Voc_unif_ne_zero V htV
    have hv1 : V.1.valuation tV < 1 := htV.1
    set e : ℤ := (N • Finsupp.single Q (1 : ℤ)) V with he
    have he0 : 0 ≤ e := by
      rw [he, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp
    have hk' : V.1.valuation k ≤ V.1.valuation tV ^ (-e) := by
      rw [hk V tV htV]
      apply zpow_le_zpow_of_lt_one_of_ne_zero _ hv0 hv1
      rw [he, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    have hu1 : 1 ≤ V.1.valuation tV ^ (-e) :=
      one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hv0) hv1.le (by omega)
    have hc : V.1.valuation (algebraMap K' F c) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    have hck : V.1.valuation (algebraMap K' F c * k - 1) ≤ V.1.valuation tV ^ (-e) := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        calc V.1.valuation (algebraMap K' F c) * V.1.valuation k
            ≤ 1 * V.1.valuation tV ^ (-e) := mul_le_mul' hc hk'
          _ = _ := one_mul _
      · rw [Valuation.map_one]; exact hu1
    have hexp : -(((a * N) • Finsupp.single Q (1 : ℤ)) V) = (-e) * (a : ℤ) := by
      rw [he, Finsupp.smul_apply, Finsupp.smul_apply]
      ring
    rw [hexp, zpow_mul, zpow_natCast, map_mul, map_pow]
    calc V.1.valuation (algebraMap K' F c * k - 1) ^ a * V.1.valuation h₀
        ≤ (V.1.valuation tV ^ (-e)) ^ a * 1 := by
          apply mul_le_mul' (pow_le_pow_left' hck a)
          simpa using hh₀
      _ = _ := mul_one _

end Y
end PadicSections
