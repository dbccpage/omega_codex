import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ModelClosureEmbedding

open B FrattiniFrame UltralimitFunctionField CountableModels

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A]
  {k1 F1 : Type} [Field k1] [Field F1] [Algebra k1 K] [Algebra k1 F1] [Algebra F1 L]
  [Algebra k1 L] [IsScalarTower k1 K L] [IsScalarTower k1 F1 L]

def jMod (hA : IsAlgClosed A) : AlgebraicClosure F1 →+* A :=
  letI : Algebra F1 A := ((algebraMap L A).comp (algebraMap F1 L)).toAlgebra
  (IsAlgClosed.lift (R := F1) (S := AlgebraicClosure F1) (M := A)).toRingHom

theorem jMod_over (hA : IsAlgClosed A) (x : F1) :
    jMod (L := L) hA (algebraMap F1 (AlgebraicClosure F1) x) =
      algebraMap L A (algebraMap F1 L x) := by
  let _ : Algebra F1 A := ((algebraMap L A).comp (algebraMap F1 L)).toAlgebra
  exact (IsAlgClosed.lift (R := F1) (S := AlgebraicClosure F1) (M := A)).commutes x

def mkMod (hA : IsAlgClosed A) (hM : IsModel k1 K F1 L) (hc : Countable k1)
    (h1 : ∀ x : HPlace k1 F1, ∃! V : HPlace K L, Over x V) : Mod K L A where
  k1 := k1
  L1 := F1
  A1 := AlgebraicClosure F1
  model := hM
  cnt := hc
  clA := ⟨inferInstance, inferInstance⟩
  jA := jMod hA
  jOver := jMod_over hA
  e := fun x => (h1 x).exists.choose
  he := fun x => (h1 x).exists.choose_spec

theorem mkMod_e (hA : IsAlgClosed A) (hM : IsModel k1 K F1 L) (hc : Countable k1)
    (h1 : ∀ x : HPlace k1 F1, ∃! V : HPlace K L, Over x V) (x : HPlace k1 F1) (V : HPlace K L)
    (hV : Over x V) : (mkMod hA hM hc h1).e x = V :=
  (h1 x).unique (h1 x).exists.choose_spec hV

end ModelClosureEmbedding
end G
end PadicSections
