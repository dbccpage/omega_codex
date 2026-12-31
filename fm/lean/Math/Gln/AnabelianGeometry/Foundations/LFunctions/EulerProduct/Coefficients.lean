import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProduct.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

namespace EulerProductIdeleCharacter

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem piE_prod {R : Type} [CommMonoid R] (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ) (E : B.HDiv ka K) :
    ch (piE pi E) = E.prod fun v z => ch (piE pi (Finsupp.single v 1)) ^ z := by
  induction E using Finsupp.induction with
  | zero => simp [piE_zero_eq_one]
  | single_add a b f ha hb ih =>
    rw [piE_add_eq_mul, map_mul, ih, piE_single_eq_zpow, map_zpow,
      Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
      Finsupp.prod_single_index (zpow_zero _)]

theorem char_uniformizerIdele_eq_prod_pow {R : Type} [CommMonoid R] (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ) (E : B.HDiv ka K)
    (hE : 0 ≤ E) : (ch (piE pi E) : R) = ∏ v ∈ E.support, (ch (piE pi (Finsupp.single v 1)) : R) ^ (E v).toNat := by
  rw [piE_prod, Finsupp.prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h0 : 0 ≤ E v := by simpa using Finsupp.le_def.1 hE v
  rw [← Int.toNat_of_nonneg h0, zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]

theorem cf_one_eq_sum_effective {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ) (Z : Finset (B.HPlace ka K)) (n : ℕ) :
    cf pi (fun _ => (1 : R)) ch Z (n : ℤ) =
      ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = (n : ℤ) ∧ ∀ v ∈ Z, E v = 0),
        ∏ v ∈ E.support, (ch (piE pi (Finsupp.single v 1)) : R) ^ (E v).toNat := by
  unfold cf
  refine finsum_congr fun E => finsum_congr fun hE => ?_
  rw [one_mul, char_uniformizerIdele_eq_prod_pow pi ch E hE.1]

theorem coeff_eulerProduct_eq_cf {I R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ)
    (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (dg : I → ℕ) (hdg : ∀ i, (e i).1.deg = dg i) (n : ℕ) :
    PowerSeries.coeff n (EulerProductAndPowerSums.EulerProductSeries dg fun i => (ch (piE pi (Finsupp.single (e i).1 1)) : R)) = cf pi (fun _ => (1 : R)) ch Z (n : ℤ) := by
  rw [cf_one_eq_sum_effective]
  exact EulerProductCoefficients.coeff_eulerProduct_eq_sum_effective Z e dg hdg (fun v => (ch (piE pi (Finsupp.single v 1)) : R)) n

end EulerProductIdeleCharacter
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
