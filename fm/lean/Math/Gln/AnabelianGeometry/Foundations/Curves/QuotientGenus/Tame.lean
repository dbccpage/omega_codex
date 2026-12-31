import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.TameAndWild
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.KummerGenerator

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem hurwitzPrimeOrderTame_of_kummerCoverHurwitz (hH : KummerCoverHurwitzFormula) : HurwitzPrimeOrderTame := by
  classical
  intro k F _ _ _ _ g g₀ r hff hg hr hrk s hs hsr hne hff0 hg0
  obtain ⟨y, hy0, hyr, hadj, hnp⟩ := exists_kummer_generator_autFixedField r hr hrk s hs hsr hne hff
  obtain ⟨-, -, hdiv, hL0, -⟩ := CBaseT_base k (autFixedField₂ s hs) hff0
  have hg00 : 0 ≤ g₀ := by
    have h := (hg0.1 0).2
    rw [hL0] at h
    have e : HDiv.deg (0 : HDiv k (autFixedField₂ s hs)) = 0 := by simp [HDiv.deg]
    rw [e] at h
    omega
  have hg0' : IsGenus k (autFixedField₂ s hs) ((g₀.toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hg00]; exact hg0
  let f0 : autFixedField₂ s hs := ⟨y ^ r, hyr⟩
  have hf0 : f0 ≠ 0 := by
    intro h
    have : y ^ r = 0 := congrArg Subtype.val h
    exact pow_ne_zero r hy0 this
  obtain ⟨D, hD⟩ := hdiv f0 hf0
  let u : (autFixedField₂ s hs)ˣ := Units.mk0 f0 hf0
  have hu : u ∈ twU k (autFixedField₂ s hs) D.support r :=
    ⟨D, hD, fun V hV => by rw [Finsupp.notMem_support_iff.1 hV]; exact dvd_zero _⟩
  have hnot : u ∉ twPow (autFixedField₂ s hs) r := by
    rintro ⟨b, hb⟩
    have hb' : ((b : autFixedField₂ s hs) : F) ^ r = y ^ r := by
      have := congrArg (fun v : (autFixedField₂ s hs)ˣ => (((v : autFixedField₂ s hs) : F))) hb
      simpa [u, f0] using this
    exact hnp _ (b : autFixedField₂ s hs).2 hb'
  have htw : twHyp k (autFixedField₂ s hs) g₀.toNat r :=
    ⟨inferInstance, hff0, hg0', hr.one_lt.le, hrk⟩
  have hyeq : y ^ r = algebraMap (autFixedField₂ s hs) F ((u : autFixedField₂ s hs) : autFixedField₂ s hs) := rfl
  obtain ⟨-, hgen, -⟩ := hH k (autFixedField₂ s hs) D.support g₀.toNat r htw hr u hu hnot D hD F y hyeq hadj
  have h := hgen g hg
  rw [Int.toNat_of_nonneg hg00] at h
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr.one_lt.le
  have key : ∀ c : ℕ, 2 * g - 2 = (r : ℤ) * (2 * g₀ - 2) + ((r : ℤ) - 1) * (c : ℤ) →
      (r : ℤ) * (2 * g₀ - 2) ≤ 2 * g - 2 := fun c hc => by
    have h0 : (0 : ℤ) ≤ ((r : ℤ) - 1) * (c : ℤ) :=
      mul_nonneg (by linarith) (Int.natCast_nonneg c)
    linarith
  exact key _ h

end G
end PadicSections
