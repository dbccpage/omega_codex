import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.CharacterTransport
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def DegreeOnePlaceOfFrobeniusFixes : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x0 : B.HPlace ka K), x0.deg = 1 →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
    (∀ F, IsFrobeniusOverPlace x0 F → F ∈ K1.fixingSubgroup) →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    ∃ x1 : B.HPlace ka1 K1, x1.deg = 1 ∧ PlaceLiesOver₄ x1 x0

def PullbackCharacterOrderDvd : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) →
  ∀ (ch : Ide ka K →* (PadicAlgCl l)ˣ) (ch1 : Ide ka1 K1 →* (PadicAlgCl l)ˣ), IsHecke ∅ ch1 →
    HasPullbackValues pi (∅ : Finset (B.HPlace ka1 K1)) ch (fun w => ch1 (piE pi1 (Finsupp.single w 1))) →
  ∀ (m : ℕ) (et : HE.GK K →* (PadicAlgCl l)ˣ), et.ker = K1.fixingSubgroup →
    GalOf pi ∅ ((powMonoidHom m).comp ch) et → ∀ x, ch1 x ^ m = 1

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem trivAt_of_isHecke_empty_commGroup (hB : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {R : Type} [CommGroup R]
    {ch : Ide ka K →* Rˣ} (hH : IsHecke ∅ ch) (x0 : B.HPlace ka K)
    (h1 : ch (piE pi (Finsupp.single x0 1)) = 1) : TrivAt x0 ch := by
  intro x hx
  obtain ⟨D, hD⟩ := hB _ ((x : B.HPlace ka K → Kˣ) x0).ne_zero
  have hy : ch (x * (piE pi (Finsupp.single x0 (D x0)))⁻¹) = 1 := by
    refine hH.2.2 _ (fun v => ?_) (fun v hv => absurd hv (Finset.notMem_empty v))
    by_cases hv : v = x0
    · subst hv
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, piE,
        Finsupp.single_eq_same, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        map_mul, map_inv₀, map_zpow₀]
      rw [hD v _ (hpi v)]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero v (hpi v)))
    · simp [piE, Finsupp.single_apply, Ne.symm hv, hx v hv]
  have e : x = (x * (piE pi (Finsupp.single x0 (D x0)))⁻¹) * piE pi (Finsupp.single x0 (D x0)) := by
    group
  rw [e, map_mul, hy, one_mul, piE_single_eq_zpow, map_zpow, h1, one_zpow]

end FunctionFieldLFunctionRoots
end G
end PadicSections
