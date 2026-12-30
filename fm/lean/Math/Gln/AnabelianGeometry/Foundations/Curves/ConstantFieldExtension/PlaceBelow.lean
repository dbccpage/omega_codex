import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem comap_valuationSubring_ne_top_of_isIntegral {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsIntegral K K']
    (V : ValuationSubring K') (hV : V ≠ ⊤) : V.comap (algebraMap K K') ≠ ⊤ := by
  intro htop
  apply hV
  rw [eq_top_iff]
  intro a _
  have hmem : ∀ c : K, algebraMap K K' c ∈ V := fun c => by
    have : c ∈ V.comap (algebraMap K K') := htop ▸ ValuationSubring.mem_top c
    exact this
  let g : K →+* V := (algebraMap K K').codRestrict V hmem
  have hg : (algebraMap V K').comp g = (RingHom.id K').comp (algebraMap K K') := by
    ext c; rfl
  have hi : IsIntegral V a := by
    simpa using IsIntegral.map_of_comp_eq g (RingHom.id K') hg (Algebra.IsIntegral.isIntegral (R := K) a)
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := K')).1 hi
  rw [← hb]; exact b.2

theorem exists_placeBelow_constantExtension (ka K ka' K' : Type) [Field ka] [Field K] [Algebra ka K] [Field ka'] [Field K']
    [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] [Algebra.IsIntegral K K']
    (hc : ∀ a, algebraMap K K' (algebraMap ka K a) = algebraMap ka' K' (algebraMap ka ka' a)) :
    ∃ bl : B.HPlace ka' K' → B.HPlace ka K, ∀ y, (bl y).1 = y.1.comap (algebraMap K K') :=
  ⟨fun y => ⟨y.1.comap (algebraMap K K'), fun c => by
      show algebraMap K K' (algebraMap ka K c) ∈ y.1
      rw [hc]; exact y.2.1 _, comap_valuationSubring_ne_top_of_isIntegral y.1 y.2.2⟩, fun _ => rfl⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
