import ForkHeaders

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

/-- The restrictions may agree before the root witnesses agree. -/
def identityCode (x y : Value V) : Value V :=
  proposition (x.left = y.left) (x.right = y.right) (x.witness = y.witness)

theorem identity_forced (x y : Value V) : Member point (identityCode x y) ↔ x = y := by
  rw [identityCode, point_in_prop]
  exact ⟨fun ⟨l,r,w⟩ => Value.ext l r w, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

def eqBody : OpenTerm V where
  root ρ := identityCode (ρ 1) (ρ 0)
  leaf _ τ := truthVal (τ 1 = τ 0)
  restrict i _ := by cases i <;> rfl

def eqEnv := insertH Logic.recBasis eqH
def eqValue (C : Symbols (Value V)) := value C eqH 3 eqBody
def withEq (V : Type u) [SetTheory V] := replace (Logic.symbols V) eqH (eqValue (Logic.symbols V))

theorem eq_ordered : eqEnv.Ordered := addHeader_ordered (ci := eqH) Logic.recBasis_ordered rfl

theorem eq_model (V : Type u) [SetTheory V] : Satisfies operations (withEq V) eqEnv := by
  apply install_term Logic.recBasis_ordered (Logic.recBasis_meaning V) (h := eqH) (by rfl)
  intro vs _
  constructor
  · intro ρ _; exact prop_small _ _ _
  · intro i τ _
    change (truthVal (τ 1 = τ 0) : V) ∈ˢ univ 0
    rw [univ_zero]; exact truthVal_mem_univZero _

theorem eq_apply (C : Symbols (Value V)) {n A x y} (small : Member A (sort n))
    (hx : Member x A) (hy : Member y A) :
    applyFn (applyFn (applyFn (eqValue C [n]) A) x) y = identityCode x y :=
  value_beta (C := C) (h := eqH) (vs := [n]) (xs := [A,x,y]) eqBody (.cons small (.cons hx (.cons hy .nil)))

theorem eq_leaf_apply (C : Symbols (Value V)) (i : Bool) {n A x y} (small : A ∈ˢ univ n)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    app (app (app ((eqValue C [n]).leaf i) A) x) y = truthVal (x = y) :=
  value_leaf_beta (C := C) (h := eqH) (i := i) (vs := [n]) (xs := [A,x,y]) eqBody
    (.cons small (.cons hx (.cons hy .nil)))

def reflEnv := insertH eqEnv reflH
def withRefl (V : Type u) [SetTheory V] := replace (withEq V) reflH (fun _ => point)

theorem refl_ordered : reflEnv.Ordered := addHeader_ordered (ci := reflH) eq_ordered rfl

theorem refl_model (V : Type u) [SetTheory V] : Satisfies operations (withRefl V) reflEnv := by
  apply install_value eq_ordered (eq_model V) (h := reflH) (by rfl)
  intro vs _
  suffices h : PointAt (withEq V) vs [] reflH.type from h.root _ trivial
  iterate 2 apply checked_forall eq_ordered (eq_model V) 1 rfl rfl
  constructor
  · intro ρ h
    have small : Member (ρ 1) (sort ((VLevel.param 0).eval vs)) := h.1.2
    have hx : Member (ρ 0) (ρ 1) := h.2
    change Member point (applyFn (applyFn (applyFn (eqValue _ [((VLevel.param 0).eval vs)]) (ρ 1)) (ρ 0)) (ρ 0))
    rw [eq_apply _ small hx hx]
    exact (identity_forced _ _).mpr rfl
  · intro i τ h
    have small : τ 1 ∈ˢ univ ((VLevel.param 0).eval vs) := h.1.2
    have hx : τ 0 ∈ˢ τ 1 := h.2
    change pt ∈ˢ app (app (app ((eqValue _ [((VLevel.param 0).eval vs)]).leaf i) (τ 1)) (τ 0)) (τ 0)
    rw [eq_leaf_apply _ i small hx hx]
    exact pt_mem_truthVal rfl

#print axioms identity_forced
#print axioms eq_model
#print axioms eq_apply
#print axioms refl_model

end
end Owe200.ForkSets.Primitives
