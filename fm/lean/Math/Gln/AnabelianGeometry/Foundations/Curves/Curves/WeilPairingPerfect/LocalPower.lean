import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs

namespace PadicSections
namespace K

open B V

theorem exists_valuation_div_pow_eq_one₂ {k F : Type} [Field k] [Field F] [Algebra k F] (l : ℕ) (f : F)
    (D : HDiv k F) (hfD : IsDivOf k F f (l • D)) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (V : HPlace k F) : ∃ h : F, V.1.valuation (f / h ^ l) = 1 := by
  obtain ⟨t, ht⟩ := hU V
  have ht0 := Voc_unif_ne_zero _ ht
  refine ⟨t ^ D V, ?_⟩
  rw [map_div₀, map_pow, map_zpow₀, hfD _ t ht, Finsupp.smul_apply, nsmul_eq_mul,
    ← zpow_natCast, ← zpow_mul, mul_comm, div_self (zpow_ne_zero _ ht0)]

end K
end PadicSections
