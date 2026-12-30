import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.Defs
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.InertiaFixedRoot
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.FixedElementsInseparable
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.Hilbert90

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem kummerCocycleUnramifiedOff_proof : KummerCocycleUnramifiedOff := by
  intro p hp ka K' _ _ _ _ _ hK S _ N hN1 hpN c hcN hcoc hU hin
  obtain ⟨U, hUo, hcU⟩ := hU
  obtain ⟨β0, hβ0, hc0⟩ := hilbert90_absolute_of_isOpen (by omega : 0 < N) c hcN hcoc U hUo hcU
  have hgβ : ∀ g : GK K', g β0 = c g * β0 := fun g => by rw [hc0 g, div_mul_cancel₀ _ hβ0]
  have hfx : ∀ g : GK K', g (β0 ^ N) = β0 ^ N := by
    intro g
    rw [map_pow, hgβ, mul_pow, hcN, one_mul]
  obtain ⟨n, b1, hb1⟩ := exists_pow_mem_range_of_forall_fixed hp (β0 ^ N) hfx
  have hcop : Nat.Coprime (p ^ n) N :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hb10 : b1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb1
    exact pow_ne_zero _ (pow_ne_zero _ hβ0) hb1.symm
  set β : Cl K' := β0 ^ (u * ((p ^ n : ℕ) : ℤ)) with hβdef
  have hβne : β ≠ 0 := zpow_ne_zero _ hβ0
  have hβN : β ^ N = algebraMap K' (Cl K') (b1 ^ u) := by
    rw [map_zpow₀, hb1, hβdef, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have hcg : ∀ g : GK K', c g = g β / β := by
    intro g
    have hc1 : c g ≠ 0 := fun h0 => by
      have := hcN g
      rw [h0, zero_pow (by omega)] at this
      exact zero_ne_one this
    rw [hβdef, map_zpow₀, ← div_zpow, ← hc0 g]
    have hN' : c g ^ (N : ℤ) = 1 := by rw [zpow_natCast, hcN]
    calc c g = c g ^ (u * ((p ^ n : ℕ) : ℤ) + v * (N : ℤ)) := by rw [huv, zpow_one]
      _ = c g ^ (u * ((p ^ n : ℕ) : ℤ)) := by
        rw [zpow_add₀ hc1, mul_comm v, zpow_mul (c g) (N : ℤ) v, hN', one_zpow, mul_one]
  refine ⟨b1 ^ u, β, zpow_ne_zero _ hb10, hβN, hcg, ?_⟩
  intro w hw hwS
  refine exists_valuation_eq_pow_of_inertia_fixed hp hK hpN (zpow_ne_zero _ hb10) hβN w hw.1 ?_
  intro W hW hbW g hg
  have h1 : c g = 1 := hin W hW (by rw [hbW]; exact hwS) g hg
  rw [hcg g] at h1
  exact (div_eq_one_iff_eq hβne).mp h1

end KummerReductionSourceData
end G
end PadicSections
