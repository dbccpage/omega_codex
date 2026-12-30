import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace HeckePrincipalDivisor

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem piE_add (pi : B.HPlace ka K → Kˣ) (D E : B.HDiv ka K) :
    piE pi (D + E) = piE pi D * piE pi E := by
  apply Subtype.ext; funext v
  show pi v ^ (D + E) v = pi v ^ D v * pi v ^ E v
  rw [Finsupp.add_apply, zpow_add]

theorem piE_zero (pi : B.HPlace ka K → Kˣ) : piE pi (0 : B.HDiv ka K) = 1 := by
  apply Subtype.ext; funext v
  show pi v ^ (0 : B.HDiv ka K) v = 1
  simp

def cst (a : Kˣ) (D : B.HDiv ka K) (hpi : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hD : B.IsDivOf ka K (a : K) D) : Ide ka K :=
  ⟨fun _ => a, D.hasFiniteSupport.subset fun v hv => by
    by_contra h
    simp only [Function.mem_support, not_not] at h
    obtain ⟨t, ht⟩ := hpi v
    exact hv (by simp [hD v t ht, h])⟩

theorem unramifiedHecke_piE_principal_eq_one (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    {R : Type} [CommMonoid R] (ch : Ide ka K →* Rˣ) (hch : IsHecke (∅ : Finset (B.HPlace ka K)) ch)
    (D : B.HDiv ka K) (hD : D ∈ B.Prin ka K) : ch (piE pi D) = 1 := by
  obtain ⟨a, ha0, hDa⟩ := hD
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  set c := cst (Units.mk0 a ha0) D hu hDa
  have hc : ch c = 1 := hch.2.1 c ⟨Units.mk0 a ha0, fun _ => rfl⟩
  have hu1 : ch (piE pi D * c⁻¹) = 1 := by
    apply hch.2.2
    · intro v
      have e : ((piE pi D * c⁻¹ : Ide ka K) : B.HPlace ka K → Kˣ) v = pi v ^ D v * (Units.mk0 a ha0)⁻¹ := rfl
      rw [e, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, Units.val_inv_eq_inv_val,
        map_inv₀, Units.val_mk0, hDa v _ (hpi v)]
      have h0 : v.1.valuation (pi v : K) ^ D v ≠ 0 :=
        zpow_ne_zero _ (B.Voc_unif_ne_zero v (hpi v))
      exact mul_inv_cancel₀ h0
    · intro v hv; exact absurd hv (Finset.notMem_empty v)
  have : piE pi D = (piE pi D * c⁻¹) * c := by group
  rw [this, map_mul, hu1, hc, one_mul]

theorem hecke_ext (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hdv : ∀ x : Ide ka K, ∃ D : B.HDiv ka K, IsIdDiv x D)
    {R : Type} [CommMonoid R] (ch ch' : Ide ka K →* Rˣ) (hch : IsHecke (∅ : Finset (B.HPlace ka K)) ch)
    (hch' : IsHecke (∅ : Finset (B.HPlace ka K)) ch')
    (h : ∀ D, ch (piE pi D) = ch' (piE pi D)) : ch = ch' := by
  ext1 x
  obtain ⟨D, hD⟩ := hdv x
  have hunit : ∀ v : B.HPlace ka K,
      v.1.valuation ((((piE pi D)⁻¹ * x : Ide ka K) : B.HPlace ka K → Kˣ) v : K) = 1 := by
    intro v
    have e : (((piE pi D)⁻¹ * x : Ide ka K) : B.HPlace ka K → Kˣ) v =
        (pi v ^ D v)⁻¹ * (x : B.HPlace ka K → Kˣ) v := rfl
    rw [e, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, Units.val_zpow_eq_zpow_val,
      map_zpow₀, hD v _ (hpi v)]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero v (hpi v)))
  have e1 := hch.2.2 _ hunit (fun v hv => absurd hv (Finset.notMem_empty v))
  have e2 := hch'.2.2 _ hunit (fun v hv => absurd hv (Finset.notMem_empty v))
  have f1 : ch x = ch (piE pi D) * ch ((piE pi D)⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
  have f2 : ch' x = ch' (piE pi D) * ch' ((piE pi D)⁻¹ * x) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [f1, f2, e1, e2, h D]

end HeckePrincipalDivisor
end FunctionFieldLFunctionRoots
end G
end PadicSections
