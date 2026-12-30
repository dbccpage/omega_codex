import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.TrivialInertiaCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem trivial_inertia_iff_isUnif_preserved [IsAlgClosed k] (hF : IsFunField k L) (E : IntermediateField L A)
    [FiniteDimensional L E] [IsGalois L E] (W : ValuationSubring E) (hW : W ≠ ⊤)
    (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W) :
    galoisInertiaSet L E W = {1} ↔ ∀ V : HPlace k L, W.comap (algebraMap L E) = V.1 → ∀ t : L,
      IsUnif V t → W.valuation (algebraMap L E t) < 1 ∧
        ∀ a : E, W.valuation a < 1 → W.valuation a ≤ W.valuation (algebraMap L E t) := by
  letI : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Q : HPlace k E := ⟨W, hk, hW⟩
  rw [inertia_trivial_iff_forall_uniformizer hF Q]
  constructor
  · intro h V hV t ht
    have e : LNormA_res (F' := L) Q = V := Subtype.ext hV
    exact h t (e ▸ ht)
  · intro h t ht
    exact h _ rfl t ht

theorem unramifiedOff_iff_parameterOff_of_isGalois [IsAlgClosed k] (hF : IsFunField k L) (S : Set (HPlace k L))
    (E : IntermediateField L A) [FiniteDimensional L E] [IsGalois L E] :
    twUnramOff k L A S E ↔ twParamOff k L A S E := by
  constructor
  · intro h W hW hk hS
    exact (trivial_inertia_iff_isUnif_preserved hF E W hW hk).1 (h W hW hk hS)
  · intro h W hW hk hS
    exact (trivial_inertia_iff_isUnif_preserved hF E W hW hk).2 (h W hW hk hS)

end G
end PadicSections
