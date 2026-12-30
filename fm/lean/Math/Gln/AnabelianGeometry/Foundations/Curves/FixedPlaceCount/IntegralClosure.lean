import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.ConstantExtension

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem valuationSubring_mem_of_isIntegral {Bf : Type} [Field Bf] (V : ValuationSubring Bf) (x : Bf)
    (hx : IsIntegral V x) : x ∈ V := by
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Bf)).mp hx
  rw [← hy]; exact y.2

theorem valuationSubring_comap_ne_top_of_isAlgebraic₄ {A Bf : Type} [Field A] [Field Bf] [Algebra A Bf]
    [Algebra.IsAlgebraic A Bf] (V : ValuationSubring Bf) (hV : V ≠ ⊤) :
    V.comap (algebraMap A Bf) ≠ ⊤ := by
  intro h
  apply hV
  rw [eq_top_iff]
  intro x _
  have hA : ∀ a : A, algebraMap A Bf a ∈ V := fun a => by
    have : a ∈ V.comap (algebraMap A Bf) := by rw [h]; trivial
    exact this
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := A) x
  let φ : A →+* V := (algebraMap A Bf).codRestrict V.toSubring hA
  refine valuationSubring_mem_of_isIntegral V x ⟨p.map φ, hpm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap V Bf).comp φ = algebraMap A Bf := by ext a; rfl
  rw [hc]; exact hp

end FunctionFieldLFunctionRoots
end G
end PadicSections
