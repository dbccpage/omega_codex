import ForkOpenTerms
import ForkIndependence

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]

deriving instance ToExpr for VConstVal

elab "primitiveHeader%" n:ident : term => do
  let c ← getConstInfo (← Elab.realizeGlobalConstNoOverloadWithInfo n)
  let some T := lower c.levelParams c.type | throwError "Cannot translate {c.name}"
  return toExpr (⟨⟨c.levelParams.length, T⟩, c.name⟩ : VConstVal)

def eqH : VConstVal := primitiveHeader% Eq
def reflH : VConstVal := primitiveHeader% Eq.refl
def iffH : VConstVal := primitiveHeader% Iff
def introH : VConstVal := primitiveHeader% Iff.intro
def extH : VConstVal := primitiveHeader% propext
def eqRecH : VConstVal := primitiveHeader% Eq.rec
def iffRecH : VConstVal := primitiveHeader% Iff.rec

def insertH (E : VEnv) (h : VConstVal) := (addHeader E h).getD .empty

def replace (C : Symbols (Value V)) (h : VConstVal) (val : List Nat → Value V) : Symbols (Value V) :=
  fun n vs => if n = h.name then val vs else C n vs

theorem header_facts {E F : VEnv} {h : VConstVal} (added : addHeader E h = some F) :
    E.IsType h.uvars [] h.type ∧ E.addConst h.name h.toVConstant = some F := by
  unfold addHeader at added
  cases found : inferredType E h.uvars [] h.type with
  | none => simp [found] at added
  | some T =>
    cases T <;> simp [found] at added
    exact ⟨⟨_, inferred_hasType found⟩, added⟩

omit [SetTheory V] in
theorem prior_symbols {E F : VEnv} {h : VConstVal} (added : addHeader E h = some F)
    (C : Symbols (Value V)) (val : List Nat → Value V) : Agrees E C (replace C h val) := by
  have step := (header_facts added).2
  have fresh : E.constants h.name = none := by
    cases q : E.constants h.name with
    | none => rfl
    | some ci => simp [VEnv.addConst, q] at step
  intro n ⟨ci, old⟩ vs
  have ne : n ≠ h.name := fun same => by rw [same, fresh] at old; contradiction
  exact if_neg ne

theorem install_value {E F : VEnv} {C : Symbols (Value V)} (ord : E.Ordered) (model : Satisfies operations C E)
    {h : VConstVal} (added : addHeader E h = some F) (val : List Nat → Value V)
    (meaning : ∀ vs : List Nat, vs.length = h.uvars → Member (val vs) (eval operations C vs (fun _ => sort 0) h.type)) :
    Satisfies operations (replace C h val) F := by
  obtain ⟨⟨_, formed⟩, step⟩ := header_facts added
  have same := prior_symbols added C val
  apply (model.change ord same).add_header step
  intro vs arity
  rw [eval_symbols same vs _ (supported_typed (Γ := []) ord trivial formed)]
  change Member (replace C h val h.name vs) (eval operations C vs (fun _ => sort 0) h.type)
  rw [replace, if_pos rfl]
  exact meaning vs arity

noncomputable def value (C : Symbols (Value V)) (h : VConstVal) (n : Nat) (t : OpenTerm V) (vs : List Nat) : Value V :=
  (OpenTerm.close C vs t n h.type).root (fun _ => sort 0)

theorem install_term {E F : VEnv} {C : Symbols (Value V)} (ord : E.Ordered) (model : Satisfies operations C E)
    {h : VConstVal} (added : addHeader E h = some F) (n : Nat) (t : OpenTerm V)
    (body : ∀ vs : List Nat, vs.length = h.uvars →
      let δ := OpenTerm.telescope n [] h.type
      OpenTerm.Typed C vs δ.1 t δ.2) : Satisfies operations (replace C h (value C h n t)) F := by
  apply install_value ord model added
  intro vs size
  exact (OpenTerm.close_typed ord model t n (Γ := []) trivial (header_facts added).1 (body vs size)).root _ trivial

/-- A telescope of actual arguments, each at the dependent type obtained
    after interpreting the older arguments. This includes arbitrary motives. -/
inductive Arguments (C : Symbols (Value V)) (vs : List Nat) :
    Values (Value V) → List (Value V) → VExpr → Prop where
  | nil : Arguments C vs ρ [] T
  | cons : Member x (eval operations C vs ρ A) → Arguments C vs (push x ρ) xs B →
    Arguments C vs ρ (x::xs) (.forallE A B)

inductive LeafArguments (C : Symbols (Value V)) (vs : List Nat) (i : Bool) :
    Values V → List V → VExpr → Prop where
  | nil : LeafArguments C vs i τ [] T
  | cons : x ∈ˢ eval ClassicalSets.operations (leafSymbols i C) vs τ A → LeafArguments C vs i (push x τ) xs B →
    LeafArguments C vs i τ (x::xs) (.forallE A B)

def fill {D : Type u} (ρ : Values D) (xs : List D) := xs.foldl (fun τ x => push x τ) ρ

theorem apply_closed {C : Symbols (Value V)} {vs ρ xs T} (t : OpenTerm V) (args : Arguments C vs ρ xs T) :
    xs.foldl applyFn ((OpenTerm.close C vs t xs.length T).root ρ) = t.root (fill ρ xs) := by
  induction args with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.length_cons, OpenTerm.close, List.foldl_cons]
    rw [OpenTerm.abstract_beta _ _ hx]
    exact ih

theorem apply_closed_leaf {C : Symbols (Value V)} {vs i τ xs T} (t : OpenTerm V) (args : LeafArguments C vs i τ xs T) :
    xs.foldl app ((OpenTerm.close C vs t xs.length T).leaf i τ) = t.leaf i (fill τ xs) := by
  induction args with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.length_cons, OpenTerm.close, List.foldl_cons]
    rw [OpenTerm.abstract_leaf_beta _ _ hx]
    exact ih

theorem value_beta {C : Symbols (Value V)} {h : VConstVal} {vs xs} (t : OpenTerm V)
    (args : Arguments C vs (fun _ => sort 0) xs h.type) :
    xs.foldl applyFn (value C h xs.length t vs) = t.root (fill (fun _ => sort 0) xs) := apply_closed t args

theorem value_leaf_beta {C : Symbols (Value V)} {h : VConstVal} {vs i xs} (t : OpenTerm V)
    (args : LeafArguments C vs i (fun _ => univ 0) xs h.type) :
    xs.foldl app ((value C h xs.length t vs).leaf i) = t.leaf i (fill (fun _ => univ 0) xs) := by
  unfold value
  rw [OpenTerm.restrict]
  have base : leafValues i (fun _ => sort (V := V) 0) = fun _ => univ 0 := by cases i <;> rfl
  rw [base]
  exact apply_closed_leaf t args

#print axioms install_term
#print axioms value_beta
#print axioms value_leaf_beta

end Owe200.ForkSets.Primitives
