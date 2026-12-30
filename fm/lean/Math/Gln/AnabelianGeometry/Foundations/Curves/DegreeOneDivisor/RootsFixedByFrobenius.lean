import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem root_pow_card_pow_natDegree {ka : Type} [Field ka] [Finite ka] {f : ka[X]} (hf : Irreducible f)
    {E : Type} [Field E] [Algebra ka E] {r : E} (hr : aeval r f = 0) :
    r ^ (Nat.card ka ^ f.natDegree) = r := by
  haveI : Fact (Irreducible f) := ⟨hf⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  haveI : Module.Finite ka (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  haveI : Finite (AdjoinRoot f) := Module.finite_of_finite ka
  haveI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  have hfr : Module.finrank ka (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim]
  have hcardL : Nat.card (AdjoinRoot f) = Nat.card ka ^ f.natDegree := by
    rw [← hfr]; exact Module.natCard_eq_pow_finrank
  let ι : AdjoinRoot f →ₐ[ka] E := AdjoinRoot.liftAlgHom f (Algebra.ofId ka E) r hr
  have hι : ι (AdjoinRoot.root f) = r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have h1 : (AdjoinRoot.root f) ^ Nat.card (AdjoinRoot f) = AdjoinRoot.root f := by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
  rw [← hcardL, ← hι, ← map_pow, h1]

end FunctionFieldLFunctionRoots
end G
end PadicSections
