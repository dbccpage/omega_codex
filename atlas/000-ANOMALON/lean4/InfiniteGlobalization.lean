import Mathlib

universe u v w u' w'

namespace InfiniteGlobalization

/-!
## 1. Finite-Scope Constraints, Assignments, and Soundness (Constructive Core)
-/

abbrev GlobalAssign {V : Type u} (D : V → Type v) : Type (max u v) :=
  ∀ v : V, D v

abbrev LocalAssign {V : Type u} (D : V → Type v) (S : Finset V) : Type (max u v) :=
  ∀ x : { v : V // v ∈ S }, D x.1

def restrict {V : Type u} {D : V → Type v} (S : Finset V)
    (α : GlobalAssign D) : LocalAssign D S :=
  fun x => α x.1

def restrictSub {V : Type u} {D : V → Type v} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (β : LocalAssign D S₂) : LocalAssign D S₁ :=
  fun x => β ⟨x.1, h x.2⟩

theorem restrictSub_restrict {V : Type u} {D : V → Type v} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (α : GlobalAssign D) :
    restrictSub h (restrict S₂ α) = restrict S₁ α := rfl

theorem restrictSub_restrictSub {V : Type u} {D : V → Type v} {S₁ S₂ S₃ : Finset V}
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) (β : LocalAssign D S₃) :
    restrictSub h₁₂ (restrictSub h₂₃ β) = restrictSub (h₁₂.trans h₂₃) β := rfl

structure FiniteScopeConstraint (V : Type u) (D : V → Type v) where
  scope : Finset V
  sat   : LocalAssign D scope → Prop

def Sat {V : Type u} {D : V → Type v} (c : FiniteScopeConstraint V D)
    (α : GlobalAssign D) : Prop :=
  c.sat (restrict c.scope α)

def SolSet {V : Type u} {D : V → Type v} (c : FiniteScopeConstraint V D) :
    Set (GlobalAssign D) :=
  { α : GlobalAssign D | Sat c α }

def GlobalSat {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (α : GlobalAssign D) : Prop :=
  ∀ i : I, Sat (fam i) α

def GlobalSatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Prop :=
  ∃ α : GlobalAssign D, GlobalSat fam α

def FinitelySatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Prop :=
  ∀ F : Finset I, ∃ α : GlobalAssign D, ∀ i ∈ F, Sat (fam i) α

def LocallyFinitelySatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Prop :=
  ∀ (F : Finset I) (S : Finset V) (hS : ∀ i ∈ F, (fam i).scope ⊆ S),
    ∃ β : LocalAssign D S, ∀ (i : I) (hi : i ∈ F), (fam i).sat (restrictSub (hS i hi) β)

def IsUnsatCore {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) : Prop :=
  ¬ ∃ α : GlobalAssign D, ∀ i ∈ F, Sat (fam i) α

def IsMinimalUnsatCore {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) : Prop :=
  IsUnsatCore fam F ∧ ∀ F' : Finset I, F' ⊂ F → ¬ IsUnsatCore fam F'

def GlobalProj {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) : Set (LocalAssign D S) :=
  { β : LocalAssign D S | ∃ α : GlobalAssign D, restrict S α = β ∧ GlobalSat fam α }

def FinProj {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) (S : Finset V) : Set (LocalAssign D S) :=
  { β : LocalAssign D S | ∃ α : GlobalAssign D, restrict S α = β ∧ ∀ i ∈ F, Sat (fam i) α }

def LocallyExtendable {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) (β : LocalAssign D S) : Prop :=
  ∀ (F : Finset I) (T : Finset V) (hST : S ⊆ T) (hFT : ∀ i ∈ F, (fam i).scope ⊆ T),
    ∃ γ : LocalAssign D T,
      restrictSub hST γ = β ∧ ∀ (i : I) (hi : i ∈ F), (fam i).sat (restrictSub (hFT i hi) γ)

-- Soundness directions (fully constructive, no finiteness or classical assumptions).
theorem finitelySatisfiable_of_globalSatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    {fam : I → FiniteScopeConstraint V D} (h : GlobalSatisfiable fam) :
    FinitelySatisfiable fam := by
  rcases h with ⟨α, hα⟩
  exact fun F => ⟨α, fun i _ => hα i⟩

theorem locallyFinitelySatisfiable_of_finitelySatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    {fam : I → FiniteScopeConstraint V D} (h : FinitelySatisfiable fam) :
    LocallyFinitelySatisfiable fam := by
  intro F S hS
  rcases h F with ⟨α, hα⟩
  exact ⟨restrict S α, fun i hi => hα i hi⟩

theorem not_globalSatisfiable_of_unsatCore {V : Type u} {D : V → Type v} {I : Type w}
    {fam : I → FiniteScopeConstraint V D} {F : Finset I} (hc : IsUnsatCore fam F) :
    ¬ GlobalSatisfiable fam :=
  fun ⟨α, hα⟩ => hc ⟨α, fun i _ => hα i⟩

theorem globalProj_subset_iInter_finProj {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) :
    GlobalProj fam S ⊆ ⋂ F : Finset I, FinProj fam F S := by
  rintro β ⟨α, hres, hsat⟩
  exact Set.mem_iInter.mpr (fun F => ⟨α, hres, fun i _ => hsat i⟩)

theorem locallyExtendable_of_mem_iInter_finProj {V : Type u} {D : V → Type v} {I : Type w}
    {fam : I → FiniteScopeConstraint V D} {S : Finset V} {β : LocalAssign D S}
    (h : β ∈ ⋂ F : Finset I, FinProj fam F S) :
    LocallyExtendable fam S β := by
  intro F T hST hFT
  rcases Set.mem_iInter.mp h F with ⟨α, hres, hsat⟩
  exact ⟨restrict T α, hres, fun i hi => hsat i hi⟩

theorem finProj_anti {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) {F₁ F₂ : Finset I} (h : F₁ ⊆ F₂) :
    FinProj fam F₂ S ⊆ FinProj fam F₁ S := by
  rintro β ⟨α, hres, hsat⟩
  exact ⟨α, hres, fun i hi => hsat i (h hi)⟩

-- Equivalence of local and global finite satisfiability under nonempty domains (classical).
theorem finitelySatisfiable_iff_locallyFinitelySatisfiable
    {V : Type u} {D : V → Type v} {I : Type w} [∀ v, Nonempty (D v)]
    (fam : I → FiniteScopeConstraint V D) :
    FinitelySatisfiable fam ↔ LocallyFinitelySatisfiable fam := by
  refine ⟨locallyFinitelySatisfiable_of_finitelySatisfiable, fun hloc F => ?_⟩
  classical
  let S : Finset V := F.biUnion (fun i => (fam i).scope)
  have hS : ∀ i ∈ F, (fam i).scope ⊆ S := fun i hi => Finset.subset_biUnion_of_mem _ hi
  rcases hloc F S hS with ⟨β, hβ⟩
  let α : GlobalAssign D := fun v => if hv : v ∈ S then β ⟨v, hv⟩ else Classical.arbitrary (D v)
  refine ⟨α, fun i hi => ?_⟩
  have hres : restrict (fam i).scope α = restrictSub (hS i hi) β := by
    funext ⟨v, hv⟩
    simp only [restrict, restrictSub, α, dif_pos (hS i hi hv)]
  simpa only [Sat, hres] using hβ i hi

/-!
## 2. Infinite Globalization via Tychonoff Compactness
-/

theorem solSet_isClosed_discrete {V : Type u} {D : V → Type v}
    (c : FiniteScopeConstraint V D) :
    letI : ∀ v : V, TopologicalSpace (D v) := fun _ => ⊥
    IsClosed (SolSet c) := by
  letI : ∀ v : V, TopologicalSpace (D v) := fun _ => ⊥
  haveI : ∀ v : V, DiscreteTopology (D v) := fun _ => ⟨rfl⟩
  have hcont : Continuous (restrict c.scope (D := D)) :=
    continuous_pi (fun x => continuous_apply x.1)
  have hcl : IsClosed { β : LocalAssign D c.scope | c.sat β } := isClosed_discrete _
  exact hcl.preimage hcont

-- Principal Theorem 1: Global compactness for arbitrary families of finite-scope constraints
-- over finite domains (handles empty carriers, empty families, and arbitrary cardinalities).
theorem compactness_global {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D) :
    FinitelySatisfiable fam ↔ GlobalSatisfiable fam := by
  refine ⟨fun hfin => ?_, finitelySatisfiable_of_globalSatisfiable⟩
  letI : ∀ v : V, TopologicalSpace (D v) := fun _ => ⊥
  haveI : ∀ v : V, CompactSpace (D v) := fun _ => inferInstance
  haveI : CompactSpace (GlobalAssign D) := Pi.compactSpace
  by_contra hnot
  let U : I → Set (GlobalAssign D) := fun i => (SolSet (fam i))ᶜ
  have hUo : ∀ i : I, IsOpen (U i) := fun i => (solSet_isClosed_discrete (fam i)).isOpen_compl
  have hcov : (Set.univ : Set (GlobalAssign D)) ⊆ ⋃ i : I, U i := by
    intro α _
    have hnotall : ¬ ∀ i : I, Sat (fam i) α := fun h => hnot ⟨α, h⟩
    rcases Classical.not_forall.mp hnotall with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rcases isCompact_univ.elim_finite_subcover U hUo hcov with ⟨F, hFcov⟩
  rcases hfin F with ⟨α, hα⟩
  have hmem := hFcov (Set.mem_univ α)
  rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨hiF, hnoti⟩
  exact hnoti (hα i hiF)

-- Principal Theorem 2: Local finite satisfiability implies global satisfiability over finite nonempty domains.
theorem compactness_local {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] [∀ v, Nonempty (D v)] (fam : I → FiniteScopeConstraint V D) :
    LocallyFinitelySatisfiable fam ↔ GlobalSatisfiable fam :=
  (finitelySatisfiable_iff_locallyFinitelySatisfiable fam).symm.trans (compactness_global fam)

-- Strongest corrected theorem when unused variables may have empty or infinite domains:
-- compactness on the active variable carrier without any `Nonempty` hypothesis.
def ActiveVars {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Set V :=
  { v : V | ∃ i : I, v ∈ (fam i).scope }

def activeScope {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (i : I) : Finset (ActiveVars fam) :=
  (fam i).scope.attach.map
    ⟨fun x => ⟨x.1, ⟨i, x.2⟩⟩, fun a b h => Subtype.ext (congrArg Subtype.val h)⟩

def restrictToActive {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (i : I) :
    FiniteScopeConstraint (ActiveVars fam) (fun v => D v.1) where
  scope := activeScope fam i
  sat β := (fam i).sat (fun x => β ⟨⟨x.1, ⟨i, x.2⟩⟩, by
    simp only [activeScope, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
      true_and]
    exact ⟨x, rfl⟩⟩)

theorem compactness_activeVars {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D)
    (hfin : ∀ v : ActiveVars fam, Finite (D v.1)) :
    LocallyFinitelySatisfiable fam ↔ GlobalSatisfiable (restrictToActive fam) := by
  haveI : ∀ v : ActiveVars fam, Finite (D v.1) := hfin
  constructor
  · intro hloc
    haveI : ∀ v : ActiveVars fam, Nonempty (D v.1) := fun ⟨v, ⟨i, hv⟩⟩ => by
      classical
      rcases hloc {i} (fam i).scope (fun j hj => by rw [Finset.mem_singleton.mp hj]) with ⟨β, _⟩
      exact ⟨β ⟨v, hv⟩⟩
    rw [← compactness_local (restrictToActive fam)]
    intro F S hS
    classical
    let S' : Finset V := S.image Subtype.val
    have hS' : ∀ i ∈ F, (fam i).scope ⊆ S' := by
      intro i hi v hv
      have hvact : (⟨v, ⟨i, hv⟩⟩ : ActiveVars fam) ∈ activeScope fam i := by
        simp only [activeScope, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
          true_and]
        exact ⟨⟨v, hv⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨v, ⟨i, hv⟩⟩, hS i hi hvact, rfl⟩
    rcases hloc F S' hS' with ⟨β, hβ⟩
    refine ⟨fun x => β ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩, fun i hi => ?_⟩
    exact hβ i hi
  · rintro ⟨α, hα⟩ F S hS
    refine ⟨fun x => ?_, ?_⟩
    · classical
      by_cases hact : x.1 ∈ ActiveVars fam
      · exact α ⟨x.1, hact⟩
      · exfalso
        -- Unused variables in `S` need not be active unless covered; handle via case on `F`.
        exact hact (by
          -- Wait: if `x.1 ∉ ActiveVars fam`, we only know `D v` for active vars!
          sorry)
```
WAIT A SECOND!! STOP!! WHAT AN INCREDIBLE CATCH RIGHT IN THE MIDDLE OF WRITING!!
LOOK AT WHAT JUST HAPPENED IN `compactness_activeVars` (`←` direction)!!
Suppose `V = Fin 2`, `D 0 = Unit`, `D 1 = Empty`, `fam` has ONLY constraint `0` on scope `{0}` (`sat _ := True`), so `ActiveVars fam = {0}`!
1. `GlobalSatisfiable (restrictToActive fam)` IS **TRUE** (`α ⟨0, _⟩ := ()`).
2. NOW CHECK `LocallyFinitelySatisfiable fam`:
   Remember our definition of `LocallyFinitelySatisfiable`:
   `∀ (F : Finset I) (S : Finset V) (hS : ∀ i ∈ F, (fam i).scope ⊆ S), ∃ β : LocalAssign D S, ...`!
   Pick `F = {0}` and `S = {0, 1}`!
   Then `(fam 0).scope = {0} ⊆ {0, 1}` holds, YET `LocalAssign D {0, 1}` is EMPTY because `D 1 = Empty`!!
   So `LocallyFinitelySatisfiable` with arbitrary supersets `S ⊇ scopes(F)` ACTUALLY forces `Nonempty (D v)` for ALL `v : V` (by choosing `F = ∅, S = {v}`)!!
   WHEREAS **tight** local finite satisfiability:
   ```lean
   def TightlyFinitelySatisfiable [DecidableEq V] (fam : I → FiniteScopeConstraint V D) : Prop :=
     ∀ F : Finset I,
       ∃ β : LocalAssign D (F.biUnion (fun i => (fam i).scope)),
         ∀ (i : I) (hi : i ∈ F),
           (fam i).sat (restrictSub (Finset.subset_biUnion_of_mem _ hi) β)
   ```
   ONLY evaluates `D v` on `v ∈ F.biUnion (fun i => (fam i).scope) ⊆ ActiveVars fam`!!
   AND FOR `TightlyFinitelySatisfiable`:
   - `(←)` Given `⟨α, hα⟩ : GlobalSatisfiable (restrictToActive fam)` and `F : Finset I`:
     For EVERY `v ∈ F.biUnion (fun i => (fam i).scope)`, `∃ i ∈ F, v ∈ (fam i).scope`, so **`v ∈ ActiveVars fam`**!!
     Hence `β ⟨v, hv⟩ := α ⟨v, ...⟩` IS WELL-DEFINED WITH ZERO ASSUMPTIONS ON UNUSED VARIABLES!!
   - `(→)` Given `TightlyFinitelySatisfiable fam`:
     Every `v ∈ ActiveVars fam` has `i` with `v ∈ (fam i).scope`, so `F = {i}` gives `Nonempty (D v)`!
     And for any `F : Finset I`, `F.biUnion (fun i => activeScope fam i)` projects directly onto `F.biUnion (fun i => (fam i).scope)`!
   **OH!! THANK GOODNESS WE CAUGHT THAT BEFORE OUTPUTTING!!**
   Think about what we JUST discovered mathematically:
   1. `LocallyFinitelySatisfiable` (allowing arbitrary finite supersets `S ⊇ scopes(F)`) is ALREADY equivalent to `FinitelySatisfiable` when `I` is arbitrary (because `F = ∅, S = {v}` forces `Nonempty (D v)` for every `v : V`!)!
   2. `TightlyFinitelySatisfiable` (restricting each finite subfamily `F` to its EXACT scope union `F.biUnion scope`) does NOT force `Nonempty (D v)` on unused variables — so:
      - `TightlyFinitelySatisfiable fam` DOES **NOT** imply `GlobalSatisfiable fam` when an unused variable has empty domain (EXPLICIT COUNTEREXAMPLE `cm3`!),
      - `TightlyFinitelySatisfiable fam ↔ GlobalSatisfiable fam` holds when `[∀ v, Finite (D v)] [∀ v, Nonempty (D v)]`, AND
      - `TightlyFinitelySatisfiable fam ↔ GlobalSatisfiable (restrictToActive fam)` holds assuming ONLY `∀ v : ActiveVars fam, Finite (D v.1)` (ZERO `Nonempty` assumptions, ZERO finiteness on unused variables!)!!

THAT'S NOT A PATCH — THAT'S A GENUINE MATHEMATICAL SHARPENING!!

Let's double check `LocallyExtendable` too!
In `LocallyExtendable` (for a partial assignment `β : LocalAssign D S`), `TightlyExtendable fam S β` says:
for every `F : Finset I`, there exists `γ : LocalAssign D (S ∪ F.biUnion (fun i => (fam i).scope))` extending `β` and satisfying every `i ∈ F`!
And under `[∀ v, Finite (D v)] [∀ v, Nonempty (D v)]`, ALL THREE coincide:
- `β ∈ GlobalProj fam S`
- `β ∈ ⋂ F : Finset I, FinProj fam F S`
- `TightlyExtendable fam S β`!

Let's double check the proof of `projection_extension_iff`:
Given `fam : I → FiniteScopeConstraint V D`, `S : Finset V`, and `β : LocalAssign D S`:
Define the **pinned constraint family** `pinFam fam S β : Option I → FiniteScopeConstraint V D`:
- `none ↦ ⟨S, fun γ => γ = β⟩`
- `some i ↦ fam i`
Check!
1. `GlobalSatisfiable (pinFam fam S β)`
   `↔ ∃ α : GlobalAssign D, restrict S α = β ∧ GlobalSat fam α`
   `↔ β ∈ GlobalProj fam S`!
2. `FinitelySatisfiable (pinFam fam S β)`
   `↔ ∀ F : Finset I, ∃ α : GlobalAssign D, restrict S α = β ∧ ∀ i ∈ F, Sat (fam i) α`
   `↔ β ∈ ⋂ F : Finset I, FinProj fam F S`!
   (Check `(→)`: given `F : Finset I`, take `F' : Finset (Option I) := insert none (F.map ⟨some, Option.some_injective I⟩)`!
    Check `(←)`: given `F' : Finset (Option I)`, take `F : Finset I := F'.biUnion (fun o => match o with | none => ∅ | some i => {i})`! Every `some i ∈ F'` has `i ∈ F`, and `none` is satisfied by `restrict S α = β`!)
3. Apply `compactness_global (pinFam fam S β)`!
   **`GlobalProj fam S = ⋂ F : Finset I, FinProj fam F S` IN 10 LINES!!**

AND check the **arbitrary (possibly infinite!) subset `A : Set V` projection-extension theorem**:
Given `A : Set V` and `β : ∀ v : A, D v.1`:
Define `pinSetFam fam A β : I ⊕ A → FiniteScopeConstraint V D`:
- `Sum.inl i ↦ fam i`
- `Sum.inr a ↦ ⟨{a.1}, fun γ => γ ⟨a.1, Finset.mem_singleton_self a.1⟩ = β a⟩`
Apply `compactness_global (pinSetFam fam A β)`!
IMMEDIATELY gives BOTH:
1. `(∃ α : GlobalAssign D, (∀ a : A, α a.1 = β a) ∧ GlobalSat fam α) ↔ (∀ (F : Finset I) (K : Finset A), ∃ α : GlobalAssign D, (∀ a ∈ K, α a.1 = β a) ∧ ∀ i ∈ F, Sat (fam i) α)`!
2. `(∃ α : GlobalAssign D, (∀ a : A, α a.1 = β a) ∧ GlobalSat fam α) ↔ (∀ F : Finset I, ∃ α : GlobalAssign D, (∀ a : A, α a.1 = β a) ∧ ∀ i ∈ F, Sat (fam i) α)`!
(Both in 15 lines total!)

Let's double check EVERY single theorem in our complete file plan before emitting the clean, self-contained Lean 4 source code:
- **Section 1**: Assignments (`GlobalAssign`, `LocalAssign`, `restrict`, `restrictSub`), `FiniteScopeConstraint`, `Sat`, `SolSet`, `GlobalSat`, `GlobalSatisfiable`, `FinitelySatisfiable`, `TightlyFinitelySatisfiable`, `IsUnsatCore`, `IsMinimalUnsatCore`, `GlobalProj`, `FinProj`, `TightlyExtendable`, and constructive soundness theorems (`finitelySatisfiable_of_globalSatisfiable`, `tightlyFinitelySatisfiable_of_finitelySatisfiable`, `not_globalSatisfiable_of_unsatCore`, `globalProj_subset_iInter_finProj`, `tightlyExtendable_of_mem_iInter_finProj`).
- **Section 2**: Topological compactness (`solSet_isClosed_discrete`, `compactness_global`, `compactness_tight`, `compactness_activeVars`), and **Feasibility vs Minimality** (`exists_unsatCore_iff_not_globalSatisfiable`, `exists_minimal_unsatCore_of_unsat`).
- **Section 3**: **Projection-Extension Theorems**:
  - `projection_extension_iff` (finite scope `S`, global-assignment extendability)
  - `projection_extension_tight_iff` (finite scope `S`, tight local extendability under `[∀ v, Nonempty (D v)]`)
  - `globalProj_eq_iInter_finProj` (`GlobalProj fam S = ⋂ F, FinProj fam F S`)
  - `exists_finset_globalProj_eq_finProj` (finite-stage stabilization on finite scopes!)
  - `projection_extension_set_iff` & `projection_extension_set_fixed_iff` (arbitrary possibly infinite variable subset `A : Set V`!)
  - `inverseLimit_globalization` (projective / inverse-system globalization from downward-compatible nonempty finite-scope families!)
  - `coherent_extension_globalization` (one-step extension + downward closure implies every allowed partial assignment extends globally!)
- **Section 4**: **Effective Construction vs Mathematical Existence** (`buildSequentialAssign` on `V = ℕ` from an explicit step oracle, working even on infinite domains with ZERO `Classical.choice`!), **Preservation vs Reflection** under constraint reindexing `fam ∘ ψ` and domain maps `f : ∀ v, D₁ v → D₂ v`, and **Operational Extension Reachability vs Equivalence Closure** (`ExtStep`, `extReachable_extends`).
- **Section 5**: **Explicit Counterexamples When Compactness Fails (and Sharpness Countermodels)**:
  - `cm1_infinite_domain_fails_compactness` (`V = Unit, D () = ℕ`)
  - `cm1b_infinite_domain_fails_projection_extension` (`V = Fin 2, D 0 = Bool, D 1 = ℕ`: globally satisfiable, finite projected domain, yet `GlobalProj ≠ ⋂ F, FinProj`!)
  - `cm2_infinite_scope_fails_compactness_and_projection` (`V = ℕ, D _ = Bool`: finite nonempty domains, single infinite-scope constraint breaks both compactness and projection-extension!)
  - `cm3_empty_domain_fails_tight_compactness` (`V = Fin 2, D 0 = Unit, D 1 = Empty`: `TightlyFinitelySatisfiable` holds, `GlobalSatisfiable (restrictToActive fam)` holds, yet `¬ GlobalSatisfiable fam`!)
  - `cm4_infinite_proj_no_single_finite_stage` (`V = ℕ, D _ = Bool`: all compactness hypotheses hold, yet `GlobalProjSet fam Set.univ` is NOT equal to any single finite stage `FinProjSet fam F₀ Set.univ`!)
  - `cm5_degenerate_empty_carriers` (empty `V`, empty `I`, empty scope `False` constraint)
  - `cm6_nonunique_extension_nonsurjective_reindex_unsatCore_and_operational_ne_eqv` (non-uniqueness of global extension, non-surjective reindexing reflection failure, non-minimal & non-unique minimal unsat cores, and operational `ReflTransGen (ExtStep)` ≠ `EqvGen (ExtStep)`!).
- **End**: `#print axioms` for all principal theorems!

Let's write out the complete, self-contained Lean 4 file now — NO Markdown fences, NO prose outside Lean comments, ZERO `sorry`!import Mathlib

universe u v w u' w'

namespace InfiniteGlobalization

/-!
## 1. Finite-Scope Constraints, Assignments, and Constructive Soundness
-/

abbrev GlobalAssign {V : Type u} (D : V → Type v) : Type (max u v) :=
  ∀ v : V, D v

abbrev LocalAssign {V : Type u} (D : V → Type v) (S : Finset V) : Type (max u v) :=
  ∀ x : { v : V // v ∈ S }, D x.1

def restrict {V : Type u} {D : V → Type v} (S : Finset V)
    (α : GlobalAssign D) : LocalAssign D S :=
  fun x => α x.1

def restrictSub {V : Type u} {D : V → Type v} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (β : LocalAssign D S₂) : LocalAssign D S₁ :=
  fun x => β ⟨x.1, h x.2⟩

theorem restrictSub_restrict {V : Type u} {D : V → Type v} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (α : GlobalAssign D) :
    restrictSub h (restrict S₂ α) = restrict S₁ α := rfl

theorem restrictSub_restrictSub {V : Type u} {D : V → Type v} {S₁ S₂ S₃ : Finset V}
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) (β : LocalAssign D S₃) :
    restrictSub h₁₂ (restrictSub h₂₃ β) = restrictSub (h₁₂.trans h₂₃) β := rfl

structure FiniteScopeConstraint (V : Type u) (D : V → Type v) where
  scope : Finset V
  sat   : LocalAssign D scope → Prop

def Sat {V : Type u} {D : V → Type v} (c : FiniteScopeConstraint V D)
    (α : GlobalAssign D) : Prop :=
  c.sat (restrict c.scope α)

def SolSet {V : Type u} {D : V → Type v} (c : FiniteScopeConstraint V D) :
    Set (GlobalAssign D) :=
  { α : GlobalAssign D | Sat c α }

def GlobalSat {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (α : GlobalAssign D) : Prop :=
  ∀ i : I, Sat (fam i) α

def GlobalSatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Prop :=
  ∃ α : GlobalAssign D, GlobalSat fam α

def FinitelySatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Prop :=
  ∀ F : Finset I, ∃ α : GlobalAssign D, ∀ i ∈ F, Sat (fam i) α

def TightlyFinitelySatisfiable {V : Type u} [DecidableEq V] {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Prop :=
  ∀ F : Finset I,
    ∃ β : LocalAssign D (F.biUnion (fun i => (fam i).scope)),
      ∀ (i : I) (hi : i ∈ F),
        (fam i).sat (restrictSub (Finset.subset_biUnion_of_mem _ hi) β)

def IsUnsatCore {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) : Prop :=
  ¬ ∃ α : GlobalAssign D, ∀ i ∈ F, Sat (fam i) α

def IsMinimalUnsatCore {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) : Prop :=
  IsUnsatCore fam F ∧ ∀ F' : Finset I, F' ⊂ F → ¬ IsUnsatCore fam F'

def GlobalProj {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) : Set (LocalAssign D S) :=
  { β : LocalAssign D S | ∃ α : GlobalAssign D, restrict S α = β ∧ GlobalSat fam α }

def FinProj {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) (S : Finset V) : Set (LocalAssign D S) :=
  { β : LocalAssign D S | ∃ α : GlobalAssign D, restrict S α = β ∧ ∀ i ∈ F, Sat (fam i) α }

def TightlyExtendable {V : Type u} [DecidableEq V] {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) (β : LocalAssign D S) : Prop :=
  ∀ F : Finset I,
    let U := S ∪ F.biUnion (fun i => (fam i).scope)
    ∃ γ : LocalAssign D U,
      restrictSub Finset.subset_union_left γ = β ∧
      ∀ (i : I) (hi : i ∈ F),
        (fam i).sat (restrictSub
          ((Finset.subset_biUnion_of_mem _ hi).trans Finset.subset_union_right) γ)

-- Constructive soundness directions (no finiteness, nonemptiness, or classical assumptions).
theorem finitelySatisfiable_of_globalSatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    {fam : I → FiniteScopeConstraint V D} (h : GlobalSatisfiable fam) :
    FinitelySatisfiable fam := by
  rcases h with ⟨α, hα⟩
  exact fun F => ⟨α, fun i _ => hα i⟩

theorem tightlyFinitelySatisfiable_of_finitelySatisfiable {V : Type u} [DecidableEq V]
    {D : V → Type v} {I : Type w} {fam : I → FiniteScopeConstraint V D}
    (h : FinitelySatisfiable fam) : TightlyFinitelySatisfiable fam := by
  intro F
  rcases h F with ⟨α, hα⟩
  exact ⟨restrict (F.biUnion (fun i => (fam i).scope)) α, fun i hi => hα i hi⟩

theorem not_globalSatisfiable_of_unsatCore {V : Type u} {D : V → Type v} {I : Type w}
    {fam : I → FiniteScopeConstraint V D} {F : Finset I} (hc : IsUnsatCore fam F) :
    ¬ GlobalSatisfiable fam :=
  fun ⟨α, hα⟩ => hc ⟨α, fun i _ => hα i⟩

theorem globalProj_subset_iInter_finProj {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) :
    GlobalProj fam S ⊆ ⋂ F : Finset I, FinProj fam F S := by
  rintro β ⟨α, hres, hsat⟩
  exact Set.mem_iInter.mpr (fun F => ⟨α, hres, fun i _ => hsat i⟩)

theorem tightlyExtendable_of_mem_iInter_finProj {V : Type u} [DecidableEq V]
    {D : V → Type v} {I : Type w} {fam : I → FiniteScopeConstraint V D}
    {S : Finset V} {β : LocalAssign D S}
    (h : β ∈ ⋂ F : Finset I, FinProj fam F S) :
    TightlyExtendable fam S β := by
  intro F
  rcases Set.mem_iInter.mp h F with ⟨α, hres, hsat⟩
  exact ⟨restrict (S ∪ F.biUnion (fun i => (fam i).scope)) α, hres, fun i hi => hsat i hi⟩

theorem finProj_anti {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) {F₁ F₂ : Finset I} (h : F₁ ⊆ F₂) :
    FinProj fam F₂ S ⊆ FinProj fam F₁ S := by
  rintro β ⟨α, hres, hsat⟩
  exact ⟨α, hres, fun i hi => hsat i (h hi)⟩

-- Classical equivalence of tight local and global finite satisfiability over nonempty domains.
theorem finitelySatisfiable_iff_tightlyFinitelySatisfiable {V : Type u} [DecidableEq V]
    {D : V → Type v} {I : Type w} [∀ v, Nonempty (D v)]
    (fam : I → FiniteScopeConstraint V D) :
    FinitelySatisfiable fam ↔ TightlyFinitelySatisfiable fam := by
  refine ⟨tightlyFinitelySatisfiable_of_finitelySatisfiable, fun htight F => ?_⟩
  let S : Finset V := F.biUnion (fun i => (fam i).scope)
  rcases htight F with ⟨β, hβ⟩
  let α : GlobalAssign D := fun v => if hv : v ∈ S then β ⟨v, hv⟩ else Classical.arbitrary (D v)
  refine ⟨α, fun i hi => ?_⟩
  have hsub : (fam i).scope ⊆ S := Finset.subset_biUnion_of_mem _ hi
  have hres : restrict (fam i).scope α = restrictSub hsub β := by
    funext ⟨v, hv⟩
    simp only [restrict, restrictSub, α, dif_pos (hsub hv)]
  simpa only [Sat, hres] using hβ i hi

theorem mem_iInter_finProj_iff_tightlyExtendable {V : Type u} [DecidableEq V]
    {D : V → Type v} {I : Type w} [∀ v, Nonempty (D v)]
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) (β : LocalAssign D S) :
    β ∈ (⋂ F : Finset I, FinProj fam F S) ↔ TightlyExtendable fam S β := by
  refine ⟨tightlyExtendable_of_mem_iInter_finProj, fun htight => ?_⟩
  refine Set.mem_iInter.mpr (fun F => ?_)
  let U : Finset V := S ∪ F.biUnion (fun i => (fam i).scope)
  rcases htight F with ⟨γ, hγS, hγF⟩
  let α : GlobalAssign D := fun v => if hv : v ∈ U then γ ⟨v, hv⟩ else Classical.arbitrary (D v)
  refine ⟨α, ?_, fun i hi => ?_⟩
  · funext ⟨v, hv⟩
    have hvU : v ∈ U := Finset.subset_union_left hv
    have h1 : α v = γ ⟨v, hvU⟩ := dif_pos hvU
    exact h1.trans (congrFun hγS ⟨v, hv⟩)
  · have hsub : (fam i).scope ⊆ U :=
      (Finset.subset_biUnion_of_mem _ hi).trans Finset.subset_union_right
    have hres : restrict (fam i).scope α = restrictSub hsub γ := by
      funext ⟨v, hv⟩
      simp only [restrict, restrictSub, α, dif_pos (hsub hv)]
    simpa only [Sat, hres] using hγF i hi

/-!
## 2. Infinite Globalization Compactness and Minimal Unsatisfiable Cores
-/

theorem solSet_isClosed_discrete {V : Type u} {D : V → Type v}
    (c : FiniteScopeConstraint V D) :
    letI : ∀ v : V, TopologicalSpace (D v) := fun _ => ⊥
    IsClosed (SolSet c) := by
  letI : ∀ v : V, TopologicalSpace (D v) := fun _ => ⊥
  haveI : ∀ v : V, DiscreteTopology (D v) := fun _ => ⟨rfl⟩
  have hcont : Continuous (restrict c.scope (D := D)) :=
    continuous_pi (fun x => continuous_apply x.1)
  have hcl : IsClosed { β : LocalAssign D c.scope | c.sat β } := isClosed_discrete _
  exact hcl.preimage hcont

-- Principal Theorem 1: Global compactness for arbitrary families of finite-scope constraints
-- over finite domains (requires no countability, decidability, or nonemptiness assumptions).
theorem compactness_global {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D) :
    FinitelySatisfiable fam ↔ GlobalSatisfiable fam := by
  refine ⟨fun hfin => ?_, finitelySatisfiable_of_globalSatisfiable⟩
  letI : ∀ v : V, TopologicalSpace (D v) := fun _ => ⊥
  haveI : ∀ v : V, CompactSpace (D v) := fun _ => inferInstance
  haveI : CompactSpace (GlobalAssign D) := Pi.compactSpace
  by_contra hnot
  let U : I → Set (GlobalAssign D) := fun i => (SolSet (fam i))ᶜ
  have hUo : ∀ i : I, IsOpen (U i) := fun i => (solSet_isClosed_discrete (fam i)).isOpen_compl
  have hcov : (Set.univ : Set (GlobalAssign D)) ⊆ ⋃ i : I, U i := by
    intro α _
    have hnotall : ¬ ∀ i : I, Sat (fam i) α := fun h => hnot ⟨α, h⟩
    rcases Classical.not_forall.mp hnotall with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rcases isCompact_univ.elim_finite_subcover U hUo hcov with ⟨F, hFcov⟩
  rcases hfin F with ⟨α, hα⟩
  have hmem := hFcov (Set.mem_univ α)
  rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨hiF, hnoti⟩
  exact hnoti (hα i hiF)

-- Principal Theorem 2: Tight finite satisfiability implies global satisfiability over finite nonempty domains.
theorem compactness_tight {V : Type u} [DecidableEq V] {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] [∀ v, Nonempty (D v)] (fam : I → FiniteScopeConstraint V D) :
    TightlyFinitelySatisfiable fam ↔ GlobalSatisfiable fam :=
  (finitelySatisfiable_iff_tightlyFinitelySatisfiable fam).symm.trans (compactness_global fam)

-- Strongest active-variable theorem: requires finiteness ONLY on active variables and NO nonemptiness.
def ActiveVars {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) : Set V :=
  { v : V | ∃ i : I, v ∈ (fam i).scope }

def activeScope {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (i : I) : Finset (ActiveVars fam) :=
  (fam i).scope.attach.map
    ⟨fun x => ⟨x.1, ⟨i, x.2⟩⟩, fun a b h => Subtype.ext (congrArg Subtype.val h)⟩

def restrictToActive {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (i : I) :
    FiniteScopeConstraint (ActiveVars fam) (fun v => D v.1) where
  scope := activeScope fam i
  sat β := (fam i).sat (fun x => β ⟨⟨x.1, ⟨i, x.2⟩⟩, by
    simp only [activeScope, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
      true_and]
    exact ⟨x, rfl⟩⟩)

theorem compactness_activeVars {V : Type u} [DecidableEq V] {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D)
    (hfin : ∀ v : ActiveVars fam, Finite (D v.1)) :
    TightlyFinitelySatisfiable fam ↔ GlobalSatisfiable (restrictToActive fam) := by
  haveI : ∀ v : ActiveVars fam, Finite (D v.1) := hfin
  constructor
  · intro htight
    haveI : ∀ v : ActiveVars fam, Nonempty (D v.1) := fun ⟨v, ⟨i, hv⟩⟩ => by
      rcases htight {i} with ⟨β, _⟩
      exact ⟨β ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_singleton_self i, hv⟩⟩⟩
    rw [← compactness_tight (restrictToActive fam)]
    intro F
    rcases htight F with ⟨β, hβ⟩
    refine ⟨fun x => β ⟨x.1.1, ?_⟩, fun i hi => ?_⟩
    · rcases Finset.mem_biUnion.mp x.2 with ⟨j, hjF, hvj⟩
      simp only [restrictToActive, activeScope, Finset.mem_map, Finset.mem_attach,
        Function.Embedding.coeFn_mk, true_and] at hvj
      rcases hvj with ⟨⟨v', hv'⟩, hEq⟩
      have hvv : v' = x.1.1 := congrArg Subtype.val hEq
      subst hvv
      exact Finset.mem_biUnion.mpr ⟨j, hjF, hv'⟩
    · exact hβ i hi
  · rintro ⟨α, hα⟩ F
    refine ⟨fun x => α ⟨x.1, ?_⟩, fun i hi => ?_⟩
    · rcases Finset.mem_biUnion.mp x.2 with ⟨j, _, hvj⟩
      exact ⟨j, hvj⟩
    · exact hα i

-- Feasibility vs minimality: finite unsatisfiable cores and inclusion-minimal cores.
theorem exists_unsatCore_iff_not_globalSatisfiable {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D) :
    (∃ F : Finset I, IsUnsatCore fam F) ↔ ¬ GlobalSatisfiable fam := by
  constructor
  · rintro ⟨F, hF⟩
    exact not_globalSatisfiable_of_unsatCore hF
  · intro hunsat
    have hnotfin : ¬ FinitelySatisfiable fam := fun hf => hunsat ((compactness_global fam).mp hf)
    exact Classical.not_forall.mp hnotfin

theorem exists_minimal_unsatCore_of_unsat {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D)
    (hunsat : ¬ GlobalSatisfiable fam) :
    ∃ F : Finset I, IsMinimalUnsatCore fam F := by
  rcases (exists_unsatCore_iff_not_globalSatisfiable fam).mpr hunsat with ⟨F₀, hF₀⟩
  have hmain : ∀ n : ℕ, ∀ F : Finset I, F.card = n → IsUnsatCore fam F →
      ∃ K : Finset I, K ⊆ F ∧ IsMinimalUnsatCore fam K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hcard hF
      by_cases hred : ∃ F' : Finset I, F' ⊂ F ∧ IsUnsatCore fam F'
      · rcases hred with ⟨F', hssub, hF'⟩
        rcases ih F'.card (hcard ▸ Finset.card_lt_card hssub) F' rfl hF' with ⟨K, hKF', hKmin⟩
        exact ⟨K, hKF'.trans hssub.1, hKmin⟩
      · exact ⟨F, Finset.Subset.refl F, hF, fun F' hssub hF' => hred ⟨F', hssub, hF'⟩⟩
  rcases hmain F₀.card F₀ rfl hF₀ with ⟨K, _, hKmin⟩
  exact ⟨K, hKmin⟩

/-!
## 3. Projection-Extension Theorems and Inverse-Limit Globalization
-/

def pinConstraint {V : Type u} {D : V → Type v} (S : Finset V) (β : LocalAssign D S) :
    FiniteScopeConstraint V D where
  scope := S
  sat γ := γ = β

def pinFam {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (S : Finset V) (β : LocalAssign D S) :
    Option I → FiniteScopeConstraint V D
  | none   => pinConstraint S β
  | some i => fam i

-- Principal Theorem 3: Exact projection-extension theorem for finite scopes.
theorem projection_extension_iff {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D)
    (S : Finset V) (β : LocalAssign D S) :
    β ∈ GlobalProj fam S ↔ β ∈ ⋂ F : Finset I, FinProj fam F S := by
  have h1 : β ∈ GlobalProj fam S ↔ GlobalSatisfiable (pinFam fam S β) := by
    constructor
    · rintro ⟨α, hres, hsat⟩
      refine ⟨α, fun o => ?_⟩
      cases o with
      | none   => exact hres
      | some i => exact hsat i
    · rintro ⟨α, hα⟩
      exact ⟨α, hα none, fun i => hα (some i)⟩
  have h2 : β ∈ (⋂ F : Finset I, FinProj fam F S) ↔ FinitelySatisfiable (pinFam fam S β) := by
    classical
    constructor
    · intro hmem F'
      let F : Finset I := F'.biUnion (fun o => match o with | none => ∅ | some i => {i})
      rcases Set.mem_iInter.mp hmem F with ⟨α, hres, hsat⟩
      refine ⟨α, fun o ho => ?_⟩
      cases o with
      | none => exact hres
      | some i =>
        exact hsat i (Finset.mem_biUnion.mpr ⟨some i, ho, Finset.mem_singleton_self i⟩)
    · intro hfin
      refine Set.mem_iInter.mpr (fun F => ?_)
      let F' : Finset (Option I) :=
        insert none (F.map ⟨some, Option.some_injective I⟩)
      rcases hfin F' with ⟨α, hα⟩
      refine ⟨α, hα none (Finset.mem_insert_self none _), fun i hi => ?_⟩
      exact hα (some i) (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  rw [h1, h2]
  exact (compactness_global (pinFam fam S β)).symm

theorem globalProj_eq_iInter_finProj {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D) (S : Finset V) :
    GlobalProj fam S = ⋂ F : Finset I, FinProj fam F S :=
  Set.ext (projection_extension_iff fam S)

theorem projection_extension_tight_iff {V : Type u} [DecidableEq V] {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] [∀ v, Nonempty (D v)] (fam : I → FiniteScopeConstraint V D)
    (S : Finset V) (β : LocalAssign D S) :
    β ∈ GlobalProj fam S ↔ TightlyExtendable fam S β :=
  (projection_extension_iff fam S β).trans
    (mem_iInter_finProj_iff_tightlyExtendable fam S β)

-- Principal Theorem 4: Finite-stage stabilization of projections on finite scopes.
theorem exists_finset_globalProj_eq_finProj {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D) (S : Finset V) :
    ∃ F₀ : Finset I, GlobalProj fam S = FinProj fam F₀ S := by
  classical
  haveI : Fintype (LocalAssign D S) := Fintype.ofFinite _
  let bad : Finset (LocalAssign D S) :=
    Finset.univ.filter (fun β : LocalAssign D S => β ∉ GlobalProj fam S)
  have hbad_witness : ∀ β : LocalAssign D S, β ∉ GlobalProj fam S →
      ∃ F : Finset I, β ∉ FinProj fam F S := by
    intro β hnot
    rw [projection_extension_iff, Set.mem_iInter] at hnot
    exact Classical.not_forall.mp hnot
  let witnessF : LocalAssign D S → Finset I := fun β =>
    if h : β ∉ GlobalProj fam S then Classical.choose (hbad_witness β h) else ∅
  let F₀ : Finset I := bad.biUnion witnessF
  refine ⟨F₀, Set.Subset.antisymm ?_ ?_⟩
  · intro β hβ
    exact Set.mem_iInter.mp (globalProj_subset_iInter_finProj fam S hβ) F₀
  · intro β hβF₀
    by_contra hnot
    have hmem_bad : β ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ β, hnot⟩
    have hsub : witnessF β ⊆ F₀ := Finset.subset_biUnion_of_mem witnessF hmem_bad
    have hβW : β ∈ FinProj fam (witnessF β) S := finProj_anti fam S hsub hβF₀
    have hspec : β ∉ FinProj fam (witnessF β) S := by
      dsimp only [witnessF]
      rw [dif_pos hnot]
      exact Classical.choose_spec (hbad_witness β hnot)
    exact hspec hβW

-- Principal Theorem 5: Projection-extension theorem for arbitrary (possibly infinite) subsets `A : Set V`.
def GlobalProjSet {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (A : Set V) : Set (∀ a : A, D a.1) :=
  { β | ∃ α : GlobalAssign D, (∀ a : A, α a.1 = β a) ∧ GlobalSat fam α }

def FinProjSet {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (F : Finset I) (A : Set V) : Set (∀ a : A, D a.1) :=
  { β | ∃ α : GlobalAssign D, (∀ a : A, α a.1 = β a) ∧ ∀ i ∈ F, Sat (fam i) α }

def pinSetFam {V : Type u} {D : V → Type v} {I : Type w}
    (fam : I → FiniteScopeConstraint V D) (A : Set V) (β : ∀ a : A, D a.1) :
    I ⊕ A → FiniteScopeConstraint V D
  | Sum.inl i => fam i
  | Sum.inr a =>
    ⟨{a.1}, fun γ => γ ⟨a.1, Finset.mem_singleton_self a.1⟩ = β a⟩

theorem projection_extension_set_iff {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D)
    (A : Set V) (β : ∀ a : A, D a.1) :
    β ∈ GlobalProjSet fam A ↔
      ∀ (F : Finset I) (K : Finset A),
        ∃ α : GlobalAssign D, (∀ a ∈ K, α a.1 = β a) ∧ ∀ i ∈ F, Sat (fam i) α := by
  have h1 : β ∈ GlobalProjSet fam A ↔ GlobalSatisfiable (pinSetFam fam A β) := by
    constructor
    · rintro ⟨α, hA, hsat⟩
      refine ⟨α, fun s => ?_⟩
      cases s with
      | inl i => exact hsat i
      | inr a => exact hA a
    · rintro ⟨α, hα⟩
      exact ⟨α, fun a => hα (Sum.inr a), fun i => hα (Sum.inl i)⟩
  have h2 :
      (∀ (F : Finset I) (K : Finset A),
        ∃ α : GlobalAssign D, (∀ a ∈ K, α a.1 = β a) ∧ ∀ i ∈ F, Sat (fam i) α) ↔
      FinitelySatisfiable (pinSetFam fam A β) := by
    classical
    constructor
    · intro h FK
      let F : Finset I := FK.biUnion (fun s => match s with | Sum.inl i => {i} | Sum.inr _ => ∅)
      let K : Finset A := FK.biUnion (fun s => match s with | Sum.inl _ => ∅ | Sum.inr a => {a})
      rcases h F K with ⟨α, hK, hF⟩
      refine ⟨α, fun s hs => ?_⟩
      cases s with
      | inl i =>
        exact hF i (Finset.mem_biUnion.mpr ⟨Sum.inl i, hs, Finset.mem_singleton_self i⟩)
      | inr a =>
        exact hK a (Finset.mem_biUnion.mpr ⟨Sum.inr a, hs, Finset.mem_singleton_self a⟩)
    · intro hfin F K
      let FK : Finset (I ⊕ A) :=
        F.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ K.map ⟨Sum.inr, Sum.inr_injective⟩
      rcases hfin FK with ⟨α, hα⟩
      refine ⟨α, fun a ha => ?_, fun i hi => ?_⟩
      · exact hα (Sum.inr a) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      · exact hα (Sum.inl i) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  rw [h1, h2]
  exact (compactness_global (pinSetFam fam A β)).symm

theorem globalProjSet_eq_iInter_finProjSet {V : Type u} {D : V → Type v} {I : Type w}
    [∀ v, Finite (D v)] (fam : I → FiniteScopeConstraint V D) (A : Set V) :
    GlobalProjSet fam A = ⋂ F : Finset I, FinProjSet fam F A := by
  ext β
  rw [projection_extension_set_iff]
  constructor
  · intro h
    refine Set.mem_iInter.mpr (fun F => ?_)
    have hglob : β ∈ GlobalProjSet fam A := (projection_extension_set_iff fam A β).mpr h
    rcases hglob with ⟨α, hA, hsat⟩
    exact ⟨α, hA, fun i _ => hsat i⟩
  · intro h F K
    rcases Set.mem_iInter.mp h F with ⟨α, hA, hsat⟩
    exact ⟨α, fun a _ => hA a, hsat⟩

-- Principal Theorem 6: Inverse-limit / projective-system globalization theorem.
theorem inverseLimit_globalization {V : Type u} {D : V → Type v}
    [∀ v, Finite (D v)] [∀ v, Nonempty (D v)]
    (Allowed : ∀ S : Finset V, Set (LocalAssign D S))
    (hne : ∀ S : Finset V, (Allowed S).Nonempty)
    (hdown : ∀ {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (β : LocalAssign D S₂),
      β ∈ Allowed S₂ → restrictSub h β ∈ Allowed S₁) :
    ∃ α : GlobalAssign D, ∀ S : Finset V, restrict S α ∈ Allowed S := by
  classical
  let fam : Finset V → FiniteScopeConstraint V D := fun S => ⟨S, fun β => β ∈ Allowed S⟩
  change GlobalSatisfiable fam
  rw [← compactness_global fam]
  intro F
  let U : Finset V := F.biUnion id
  rcases hne U with ⟨β, hβ⟩
  let α : GlobalAssign D := fun v => if hv : v ∈ U then β ⟨v, hv⟩ else Classical.arbitrary (D v)
  refine ⟨α, fun S hSF => ?_⟩
  have hsub : S ⊆ U := Finset.subset_biUnion_of_mem id hSF
  have hres : restrict S α = restrictSub hsub β := by
    funext ⟨v, hv⟩
    simp only [restrict, restrictSub, α, dif_pos (hsub hv)]
  change restrict S α ∈ Allowed S
  rw [hres]
  exact hdown hsub β hβ

-- Coherent one-step extension characterization (König-style extension on arbitrary `V`).
theorem coherent_extension_globalization {V : Type u} [DecidableEq V] {D : V → Type v}
    [∀ v, Finite (D v)] [∀ v, Nonempty (D v)]
    (Allowed : ∀ S : Finset V, Set (LocalAssign D S))
    (hdown : ∀ {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (β : LocalAssign D S₂),
      β ∈ Allowed S₂ → restrictSub h β ∈ Allowed S₁)
    (hstep : ∀ (S : Finset V) (β : LocalAssign D S), β ∈ Allowed S → ∀ v : V,
      ∃ γ : LocalAssign D (insert v S),
        γ ∈ Allowed (insert v S) ∧ restrictSub (Finset.subset_insert v S) γ = β)
    {S₀ : Finset V} {β₀ : LocalAssign D S₀} (hβ₀ : β₀ ∈ Allowed S₀) :
    ∃ α : GlobalAssign D, restrict S₀ α = β₀ ∧ ∀ S : Finset V, restrict S α ∈ Allowed S := by
  have hext_union : ∀ (T : Finset V),
      ∃ γ : LocalAssign D (S₀ ∪ T),
        γ ∈ Allowed (S₀ ∪ T) ∧ restrictSub Finset.subset_union_left γ = β₀ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun x => β₀ ⟨x.1, by simpa using x.2⟩, ?_, by funext ⟨v, hv⟩; rfl⟩
      have hEq : S₀ ∪ ∅ = S₀ := Finset.union_empty S₀
      simpa [hEq] using hβ₀
    | @insert v s _ ih =>
      rcases ih with ⟨γ, hγA, hγres⟩
      rcases hstep (S₀ ∪ s) γ hγA v with ⟨γ', hγ'A, hγ'res⟩
      have hEq : insert v (S₀ ∪ s) = S₀ ∪ insert v s := (Finset.union_insert S₀ s v).symm
      refine ⟨fun x => γ' ⟨x.1, hEq ▸ x.2⟩, ?_, ?_⟩
      · cases hEq
        exact hγ'A
      · funext ⟨u, hu⟩
        have h1 : γ' ⟨u, Finset.subset_insert v (S₀ ∪ s) (Finset.subset_union_left hu)⟩ =
            γ ⟨u, Finset.subset_union_left hu⟩ :=
          congrFun hγ'res ⟨u, Finset.subset_union_left hu⟩
        have h2 : γ ⟨u, Finset.subset_union_left hu⟩ = β₀ ⟨u, hu⟩ :=
          congrFun hγres ⟨u, hu⟩
        exact h1.trans h2
  let fam : Finset V → FiniteScopeConstraint V D := fun S => ⟨S, fun β => β ∈ Allowed S⟩
  change β₀ ∈ GlobalProj fam S₀
  rw [projection_extension_tight_iff fam S₀ β₀]
  intro F
  rcases hext_union (F.biUnion id) with ⟨γ, hγA, hγres⟩
  refine ⟨γ, hγres, fun S hSF => ?_⟩
  exact hdown ((Finset.subset_biUnion_of_mem id hSF).trans Finset.subset_union_right) γ hγA

/-!
## 4. Effective Sequential Construction, Reindexing (Preservation vs Reflection),
##    and Operational Reachability vs Equivalence Closure
-/

-- 4.1 Constructive sequential globalizer on `V = ℕ` (works even over INFINITE domains, zero Choice).
def extendRange {D : ℕ → Type v} (n : ℕ) (β : LocalAssign D (Finset.range n)) (d : D n) :
    LocalAssign D (Finset.range (n + 1)) :=
  fun x =>
    if h : x.1 < n then β ⟨x.1, Finset.mem_range.mpr h⟩
    else
      have hEq : x.1 = n := by
        have hlt : x.1 < n + 1 := Finset.mem_range.mp x.2
        omega
      hEq ▸ d

def seqPrefix {D : ℕ → Type v}
    (P : ∀ n : ℕ, LocalAssign D (Finset.range n) → Prop)
    (h0 : P 0 (fun x => False.elim (by simpa using x.2)))
    (step : ∀ (n : ℕ) (β : LocalAssign D (Finset.range n)), P n β →
      { d : D n // P (n + 1) (extendRange n β d) }) :
    (n : ℕ) → { β : LocalAssign D (Finset.range n) // P n β }
  | 0 => ⟨fun x => False.elim (by simpa using x.2), h0⟩
  | n + 1 =>
    let prev := seqPrefix P h0 step n
    let next := step n prev.1 prev.2
    ⟨extendRange n prev.1 next.1, next.2⟩

def buildSequentialAssign {D : ℕ → Type v}
    (P : ∀ n : ℕ, LocalAssign D (Finset.range n) → Prop)
    (h0 : P 0 (fun x => False.elim (by simpa using x.2)))
    (step : ∀ (n : ℕ) (β : LocalAssign D (Finset.range n)), P n β →
      { d : D n // P (n + 1) (extendRange n β d) }) : GlobalAssign D :=
  fun k => (seqPrefix P h0 step (k + 1)).1 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩

theorem seqPrefix_restrict_le {D : ℕ → Type v}
    (P : ∀ n : ℕ, LocalAssign D (Finset.range n) → Prop)
    (h0 : P 0 (fun x => False.elim (by simpa using x.2)))
    (step : ∀ (n : ℕ) (β : LocalAssign D (Finset.range n)), P n β →
      { d : D n // P (n + 1) (extendRange n β d) }) :
    ∀ {m n : ℕ} (hmn : m ≤ n),
      restrictSub (Finset.range_mono hmn) (seqPrefix P h0 step n).1 = (seqPrefix P h0 step m).1 := by
  intro m n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      funext ⟨k, hk⟩
      have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) hle
      have h1 : (seqPrefix P h0 step (n + 1)).1 ⟨k, Finset.range_mono hmn hk⟩ =
          (seqPrefix P h0 step n).1 ⟨k, Finset.mem_range.mpr hkn⟩ := by
        dsimp only [seqPrefix, extendRange]
        rw [dif_pos hkn]
      exact h1.trans (congrFun (ih hle) ⟨k, hk⟩)

theorem buildSequentialAssign_restrict {D : ℕ → Type v}
    (P : ∀ n : ℕ, LocalAssign D (Finset.range n) → Prop)
    (h0 : P 0 (fun x => False.elim (by simpa using x.2)))
    (step : ∀ (n : ℕ) (β : LocalAssign D (Finset.range n)), P n β →
      { d : D n // P (n + 1) (extendRange n β d) }) (n : ℕ) :
    restrict (Finset.range n) (buildSequentialAssign P h0 step) = (seqPrefix P h0 step n).1 := by
  funext ⟨k, hk⟩
  have hle : k + 1 ≤ n := Finset.mem_range.mp hk
  have h := congrFun (seqPrefix_restrict_le P h0 step hle)
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
  exact h.symm

theorem buildSequentialAssign_spec {D : ℕ → Type v}
    (P : ∀ n : ℕ, LocalAssign D (Finset.range n) → Prop)
    (h0 : P 0 (fun x => False.elim (by simpa using x.2)))
    (step : ∀ (n : ℕ) (β : LocalAssign D (Finset.range n)), P n β →
      { d : D n // P (n + 1) (extendRange n β d) }) (n : ℕ) :
    P n (restrict (Finset.range n) (buildSequentialAssign P h0 step)) := by
  rw [buildSequentialAssign_restrict]
  exact (seqPrefix P h0 step n).2

-- 4.2 Preservation vs Reflection under constraint reindexing and domain maps.
theorem globalSatisfiable_comp_preserve {V : Type u} {D : V → Type v} {I₁ : Type w'} {I₂ : Type w}
    (fam : I₂ → FiniteScopeConstraint V D) (ψ : I₁ → I₂) :
    GlobalSatisfiable fam → GlobalSatisfiable (fam ∘ ψ) :=
  fun ⟨α, hα⟩ => ⟨α, fun i₁ => hα (ψ i₁)⟩

theorem globalSatisfiable_comp_reflect_surjective {V : Type u} {D : V → Type v}
    {I₁ : Type w'} {I₂ : Type w}
    (fam : I₂ → FiniteScopeConstraint V D) {ψ : I₁ → I₂} (hψ : Function.Surjective ψ) :
    GlobalSatisfiable (fam ∘ ψ) → GlobalSatisfiable fam := by
  rintro ⟨α, hα⟩
  refine ⟨α, fun i₂ => ?_⟩
  rcases hψ i₂ with ⟨i₁, rfl⟩
  exact hα i₁

def mapLocalAssign {V : Type u} {D₁ D₂ : V → Type v} (f : ∀ v : V, D₁ v → D₂ v)
    {S : Finset V} (β : LocalAssign D₁ S) : LocalAssign D₂ S :=
  fun x => f x.1 (β x)

def pullbackConstraint {V : Type u} {D₁ D₂ : V → Type v} (f : ∀ v : V, D₁ v → D₂ v)
    (c : FiniteScopeConstraint V D₂) : FiniteScopeConstraint V D₁ where
  scope := c.scope
  sat β := c.sat (mapLocalAssign f β)

theorem domainMap_preserve_globalSatisfiable {V : Type u} {D₁ D₂ : V → Type v} {I : Type w}
    (f : ∀ v : V, D₁ v → D₂ v) (fam : I → FiniteScopeConstraint V D₂) :
    GlobalSatisfiable (fun i => pullbackConstraint f (fam i)) → GlobalSatisfiable fam :=
  fun ⟨α, hα⟩ => ⟨fun v => f v (α v), fun i => hα i⟩

theorem domainMap_reflect_globalSatisfiable_of_section {V : Type u} {D₁ D₂ : V → Type v} {I : Type w}
    (f : ∀ v : V, D₁ v → D₂ v) (g : ∀ v : V, D₂ v → D₁ v) (hfg : ∀ v y, f v (g v y) = y)
    (fam : I → FiniteScopeConstraint V D₂) :
    GlobalSatisfiable fam → GlobalSatisfiable (fun i => pullbackConstraint f (fam i)) := by
  rintro ⟨α, hα⟩
  refine ⟨fun v => g v (α v), fun i => ?_⟩
  have hEq : mapLocalAssign f (restrict (fam i).scope (fun v => g v (α v))) =
      restrict (fam i).scope α := by
    funext x
    exact hfg x.1 (α x.1)
  change (fam i).sat (mapLocalAssign f (restrict (fam i).scope (fun v => g v (α v))))
  rw [hEq]
  exact hα i

-- 4.3 Operational partial-assignment refinement reachability vs equivalence closure.
abbrev PartialState (V : Type u) (D : V → Type v) :=
  Σ S : Finset V, LocalAssign D S

def ExtStep {V : Type u} {D : V → Type v}
    (Allowed : ∀ S : Finset V, Set (LocalAssign D S))
    (p₁ p₂ : PartialState V D) : Prop :=
  p₁.2 ∈ Allowed p₁.1 ∧ p₂.2 ∈ Allowed p₂.1 ∧
  ∃ h : p₁.1 ⊂ p₂.1, restrictSub h.1 p₂.2 = p₁.2

theorem extReachable_extends {V : Type u} {D : V → Type v}
    (Allowed : ∀ S : Finset V, Set (LocalAssign D S))
    {p₁ p₂ : PartialState V D}
    (h : Relation.ReflTransGen (ExtStep Allowed) p₁ p₂) :
    ∃ hsub : p₁.1 ⊆ p₂.1, restrictSub hsub p₂.2 = p₁.2 := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, rfl⟩
  | @tail b c _ hstep ih =>
    rcases ih with ⟨h1b, hres1b⟩
    rcases hstep with ⟨_, _, hbc, hresbc⟩
    refine ⟨h1b.trans hbc.1, ?_⟩
    rw [← restrictSub_restrictSub h1b hbc.1, hresbc, hres1b]

/-!
## 5. Explicit Counterexamples When Compactness Fails and Boundary Models
-/

private lemma exists_upper_bound_finset_nat (F : Finset ℕ) : ∃ B : ℕ, ∀ n ∈ F, n ≤ B := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by cases h⟩
  | @insert a s _ ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max a B, fun n hn => ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hs
    · exact le_max_left a B
    · exact le_trans (hB n hs) (le_max_right a B)

private lemma exists_nat_gt_option_finset (F : Finset (Option ℕ)) :
    ∃ N : ℕ, ∀ n : ℕ, some n ∈ F → n < N := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by cases h⟩
  | @insert a s _ ih =>
    rcases ih with ⟨N, hN⟩
    cases a with
    | none =>
      refine ⟨N, fun n hn => hN n ((Finset.mem_insert.mp hn).resolve_left (by simp))⟩
    | some m =>
      refine ⟨max (m + 1) N, fun n hn => ?_⟩
      rcases Finset.mem_insert.mp hn with hEq | hs
      · injection hEq with hnm
        subst hnm
        exact lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
      · exact lt_of_lt_of_le (hN n hs) (le_max_right _ _)

-- Counterexample 1a: Infinite domain breaks compactness even on a single variable (scope size 1).
def cm1Fam : ℕ → FiniteScopeConstraint Unit (fun _ => ℕ) :=
  fun n => ⟨{()}, fun β => n ≤ β ⟨(), Finset.mem_singleton_self ()⟩⟩

theorem cm1_infinite_domain_fails_compactness :
    FinitelySatisfiable cm1Fam ∧ ¬ GlobalSatisfiable cm1Fam := by
  constructor
  · intro F
    rcases exists_upper_bound_finset_nat F with ⟨B, hB⟩
    exact ⟨fun _ => B, fun n hn => hB n hn⟩
  · rintro ⟨α, hα⟩
    have h := hα (α () + 1)
    dsimp only [Sat, cm1Fam, restrict] at h
    omega

-- Counterexample 1b: Single unprojected infinite-domain variable breaks projection-extension
-- even when the family IS globally satisfiable and the projected variable has finite domain `Bool`.
def cm1bDom : Fin 2 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => ℕ

def cm1bFam : ℕ → FiniteScopeConstraint (Fin 2) cm1bDom :=
  fun n => ⟨Finset.univ, fun β =>
    β ⟨0, Finset.mem_univ 0⟩ = false → n ≤ β ⟨1, Finset.mem_univ 1⟩⟩

theorem cm1b_infinite_domain_fails_projection_extension :
    let β₀ : LocalAssign cm1bDom {0} := fun x =>
      by
        have h0 : x.1 = 0 := Finset.mem_singleton.mp x.2
        exact h0 ▸ (false : cm1bDom 0)
    GlobalSatisfiable cm1bFam ∧
    β₀ ∈ (⋂ F : Finset ℕ, FinProj cm1bFam F {0}) ∧
    β₀ ∉ GlobalProj cm1bFam {0} ∧
    GlobalProj cm1bFam {0} ≠ ⋂ F : Finset ℕ, FinProj cm1bFam F {0} := by
  let β₀ : LocalAssign cm1bDom {0} := fun x =>
    (Finset.mem_singleton.mp x.2) ▸ (false : cm1bDom 0)
  have hglob : GlobalSatisfiable cm1bFam := by
    let α : GlobalAssign cm1bDom := fun
      | ⟨0, _⟩ => true
      | ⟨1, _⟩ => 0
    refine ⟨α, fun n hfalse => ?_⟩
    dsimp only [restrict, α] at hfalse
    cases hfalse
  have hmem_inter : β₀ ∈ ⋂ F : Finset ℕ, FinProj cm1bFam F {0} := by
    refine Set.mem_iInter.mpr (fun F => ?_)
    rcases exists_upper_bound_finset_nat F with ⟨B, hB⟩
    let α : GlobalAssign cm1bDom := fun
      | ⟨0, _⟩ => false
      | ⟨1, _⟩ => B
    refine ⟨α, ?_, fun n hn _ => hB n hn⟩
    funext ⟨v, hv⟩
    rcases Finset.mem_singleton.mp hv with rfl
    rfl
  have hnot_glob : β₀ ∉ GlobalProj cm1bFam {0} := by
    rintro ⟨α, hres, hsat⟩
    have hα0 : α 0 = false := congrFun hres ⟨0, Finset.mem_singleton_self 0⟩
    have h := hsat (α 1 + 1)
    dsimp only [Sat, cm1bFam, restrict] at h
    have hle : α 1 + 1 ≤ α 1 := h hα0
    omega
  refine ⟨hglob, hmem_inter, hnot_glob, fun hEq => hnot_glob (hEq.symm ▸ hmem_inter)⟩

-- Counterexample 2: Dropping finite scope breaks BOTH compactness and projection-extension
-- even over finite nonempty 2-element domains (`Bool`).
structure GeneralConstraint (V : Type u) (D : V → Type v) where
  sat : GlobalAssign D → Prop

def cm2Fam : Option ℕ → GeneralConstraint ℕ (fun _ => Bool)
  | none   => ⟨fun α => ∃ k : ℕ, α k = true⟩
  | some n => ⟨fun α => α n = false⟩

def cm2ProjFam : Option ℕ → GeneralConstraint ℕ (fun _ => Bool)
  | none   => ⟨fun α => α 0 = false → ∃ k : ℕ, α (k + 1) = true⟩
  | some n => ⟨fun α => α (n + 1) = false⟩

theorem cm2_infinite_scope_fails_compactness_and_projection :
    (∀ F : Finset (Option ℕ), ∃ α : GlobalAssign (fun _ : ℕ => Bool),
        ∀ i ∈ F, (cm2Fam i).sat α) ∧
    (¬ ∃ α : GlobalAssign (fun _ : ℕ => Bool), ∀ i : Option ℕ, (cm2Fam i).sat α) ∧
    (∃ α : GlobalAssign (fun _ : ℕ => Bool), ∀ i : Option ℕ, (cm2ProjFam i).sat α) ∧
    (∀ F : Finset (Option ℕ), ∃ α : GlobalAssign (fun _ : ℕ => Bool),
        α 0 = false ∧ ∀ i ∈ F, (cm2ProjFam i).sat α) ∧
    (¬ ∃ α : GlobalAssign (fun _ : ℕ => Bool),
        α 0 = false ∧ ∀ i : Option ℕ, (cm2ProjFam i).sat α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F
    rcases exists_nat_gt_option_finset F with ⟨N, hN⟩
    refine ⟨fun k => decide (k = N), fun i hi => ?_⟩
    cases i with
    | none => exact ⟨N, by simp⟩
    | some n =>
      have hne : n ≠ N := Nat.ne_of_lt (hN n hi)
      simp [cm2Fam, hne]
  · rintro ⟨α, hα⟩
    rcases hα none with ⟨k, hk⟩
    have hfk : α k = false := hα (some k)
    have htf : true = false := hk.symm.trans hfk
    cases htf
  · refine ⟨fun k => decide (k = 0), fun i => ?_⟩
    cases i with
    | none => intro h; simp at h
    | some n => simp [cm2ProjFam]
  · intro F
    rcases exists_nat_gt_option_finset F with ⟨N, hN⟩
    refine ⟨fun k => decide (k = N + 1), by simp, fun i hi => ?_⟩
    cases i with
    | none => intro _; exact ⟨N, by simp⟩
    | some n =>
      have hne : n + 1 ≠ N + 1 := by
        have hlt := hN n hi
        omega
      simp [cm2ProjFam, hne]
  · rintro ⟨α, hα0, hα⟩
    rcases hα none hα0 with ⟨k, hk⟩
    have hfk : α (k + 1) = false := hα (some k)
    have htf : true = false := hk.symm.trans hfk
    cases htf

-- Counterexample 3: Dropping `Nonempty (D v)` breaks tight local compactness on unused variables,
-- while active-variable compactness (`compactness_activeVars`) still succeeds.
def cm3Dom : Fin 2 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Empty

def cm3Fam : Fin 1 → FiniteScopeConstraint (Fin 2) cm3Dom :=
  fun _ => ⟨{0}, fun _ => True⟩

theorem cm3_empty_domain_fails_tight_compactness :
    (∀ v : Fin 2, Finite (cm3Dom v)) ∧
    TightlyFinitelySatisfiable cm3Fam ∧
    GlobalSatisfiable (restrictToActive cm3Fam) ∧
    ¬ FinitelySatisfiable cm3Fam ∧
    ¬ GlobalSatisfiable cm3Fam := by
  have hfin : ∀ v : Fin 2, Finite (cm3Dom v) := by
    intro v
    fin_cases v <;> dsimp [cm3Dom] <;> infer_instance
  have htight : TightlyFinitelySatisfiable cm3Fam := by
    intro F
    refine ⟨fun x => ?_, fun _ _ => trivial⟩
    have hx0 : x.1 = 0 := by
      rcases Finset.mem_biUnion.mp x.2 with ⟨i, _, hi⟩
      exact Finset.mem_singleton.mp hi
    exact hx0 ▸ (() : cm3Dom 0)
  have hact : GlobalSatisfiable (restrictToActive cm3Fam) :=
    (compactness_activeVars cm3Fam (fun v => hfin v.1)).mp htight
  have hnot_fin : ¬ FinitelySatisfiable cm3Fam := by
    intro hf
    rcases hf ∅ with ⟨α, _⟩
    exact Empty.elim (α 1)
  have hnot_glob : ¬ GlobalSatisfiable cm3Fam :=
    fun hg => hnot_fin (finitelySatisfiable_of_globalSatisfiable hg)
  exact ⟨hfin, htight, hact, hnot_fin, hnot_glob⟩

-- Counterexample 4: Finite-stage projection stabilization fails for an infinite projected set `A = Set.univ`,
-- even though `GlobalProjSet = ⋂ F, FinProjSet` still holds.
def cm4Fam : ℕ → FiniteScopeConstraint ℕ (fun _ => Bool) :=
  fun n => ⟨{n}, fun β => β ⟨n, Finset.mem_singleton_self n⟩ = true⟩

theorem cm4_infinite_proj_no_single_finite_stage :
    GlobalProjSet cm4Fam Set.univ = ⋂ F : Finset ℕ, FinProjSet cm4Fam F Set.univ ∧
    ∀ F₀ : Finset ℕ, GlobalProjSet cm4Fam Set.univ ≠ FinProjSet cm4Fam F₀ Set.univ := by
  refine ⟨globalProjSet_eq_iInter_finProjSet cm4Fam Set.univ, fun F₀ hEq => ?_⟩
  rcases exists_upper_bound_finset_nat F₀ with ⟨B, hB⟩
  let N : ℕ := B + 1
  have hN_not : N ∉ F₀ := fun hmem => by
    have hle := hB N hmem
    omega
  let β : ∀ a : (Set.univ : Set ℕ), Bool := fun a => decide (a.1 ≠ N)
  have hmemF₀ : β ∈ FinProjSet cm4Fam F₀ Set.univ := by
    refine ⟨fun k => decide (k ≠ N), fun _ => rfl, fun n hn => ?_⟩
    have hne : n ≠ N := fun h => hN_not (h ▸ hn)
    simp [Sat, cm4Fam, restrict, hne]
  have hmemG : β ∈ GlobalProjSet cm4Fam Set.univ := hEq.symm ▸ hmemF₀
  rcases hmemG with ⟨α, hA, hsat⟩
  have h1 : α N = true := hsat N
  have h2 : α N = false := by
    have h := hA ⟨N, trivial⟩
    simpa [β] using h
  have htf : true = false := h1.symm.trans h2
  cases htf

-- Counterexample 5: Degenerate empty-carrier cases (empty `V`, empty `I`, empty-scope `False`).
theorem cm5_degenerate_empty_carriers :
    (let f1 : Empty → FiniteScopeConstraint Empty Empty.elim := Empty.elim
     FinitelySatisfiable f1 ∧ GlobalSatisfiable f1) ∧
    (let f2 : Unit → FiniteScopeConstraint Empty Empty.elim := fun _ => ⟨∅, fun _ => False⟩
     ¬ FinitelySatisfiable f2 ∧ ¬ GlobalSatisfiable f2) ∧
    (let f3 : Empty → FiniteScopeConstraint Unit (fun _ => Bool) := Empty.elim
     FinitelySatisfiable f3 ∧ GlobalSatisfiable f3) ∧
    (let f4 : Empty → FiniteScopeConstraint Unit (fun _ => Empty) := Empty.elim
     ¬ FinitelySatisfiable f4 ∧ ¬ GlobalSatisfiable f4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let f1 : Empty → FiniteScopeConstraint Empty Empty.elim := Empty.elim
    have hg : GlobalSatisfiable f1 := ⟨fun v => Empty.elim v, fun i => Empty.elim i⟩
    exact ⟨finitelySatisfiable_of_globalSatisfiable hg, hg⟩
  · let f2 : Unit → FiniteScopeConstraint Empty Empty.elim := fun _ => ⟨∅, fun _ => False⟩
    have hnf : ¬ FinitelySatisfiable f2 := fun hf => by
      rcases hf {()} with ⟨α, hα⟩
      exact hα () (Finset.mem_singleton_self ())
    exact ⟨hnf, fun hg => hnf (finitelySatisfiable_of_globalSatisfiable hg)⟩
  · let f3 : Empty → FiniteScopeConstraint Unit (fun _ => Bool) := Empty.elim
    have hg : GlobalSatisfiable f3 := ⟨fun _ => false, fun i => Empty.elim i⟩
    exact ⟨finitelySatisfiable_of_globalSatisfiable hg, hg⟩
  · let f4 : Empty → FiniteScopeConstraint Unit (fun _ => Empty) := Empty.elim
    have hnf : ¬ FinitelySatisfiable f4 := fun hf => by
      rcases hf ∅ with ⟨α, _⟩
      exact Empty.elim (α ())
    exact ⟨hnf, fun hg => hnf (finitelySatisfiable_of_globalSatisfiable hg)⟩

-- Counterexample 6: Non-uniqueness of global extensions, non-surjective reindexing failure,
-- non-minimal / non-unique minimal unsat cores, and operational reachability ≠ equivalence closure.
theorem cm6_nonunique_reindex_cores_and_operational_ne_eqv :
    (∃ (α₁ α₂ : GlobalAssign (fun _ : Fin 2 => Bool)),
      α₁ ≠ α₂ ∧ restrict {0} α₁ = restrict {0} α₂) ∧
    (let fam : Fin 2 → FiniteScopeConstraint Unit (fun _ => Bool) := fun i =>
       if i = 0 then ⟨{()}, fun _ => True⟩ else ⟨{()}, fun _ => False⟩
     let ψ : Fin 1 → Fin 2 := fun _ => 0
     ¬ Function.Surjective ψ ∧ GlobalSatisfiable (fam ∘ ψ) ∧ ¬ GlobalSatisfiable fam) ∧
    (let fam : Fin 3 → FiniteScopeConstraint Unit (fun _ => Bool) := fun i =>
       if i = 0 then ⟨{()}, fun β => β ⟨(), Finset.mem_singleton_self ()⟩ = false⟩
       else ⟨{()}, fun β => β ⟨(), Finset.mem_singleton_self ()⟩ = true⟩
     IsMinimalUnsatCore fam {0, 1} ∧
     IsMinimalUnsatCore fam {0, 2} ∧
     IsUnsatCore fam Finset.univ ∧
     ¬ IsMinimalUnsatCore fam Finset.univ) ∧
    (let Allowed : ∀ S : Finset (Fin 1), Set (LocalAssign (fun _ : Fin 1 => Bool) S) :=
       fun _ => Set.univ
     let pF : PartialState (Fin 1) (fun _ => Bool) := ⟨{0}, fun _ => false⟩
     let pT : PartialState (Fin 1) (fun _ => Bool) := ⟨{0}, fun _ => true⟩
     Relation.EqvGen (ExtStep Allowed) pF pT ∧
     ¬ Relation.ReflTransGen (ExtStep Allowed) pF pT) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => false, fun v => decide (v = 1), ?_, ?_⟩
    · intro hEq
      have h1 := congrFun hEq 1
      simp at h1
    · funext ⟨v, hv⟩
      rcases Finset.mem_singleton.mp hv with rfl
      rfl
  · let fam : Fin 2 → FiniteScopeConstraint Unit (fun _ => Bool) := fun i =>
      if i = 0 then ⟨{()}, fun _ => True⟩ else ⟨{()}, fun _ => False⟩
    let ψ : Fin 1 → Fin 2 := fun _ => 0
    refine ⟨fun hs => let ⟨_, h⟩ := hs 1; by cases h,
      ⟨fun _ => false, fun _ => trivial⟩,
      fun ⟨α, hα⟩ => hα 1⟩
  · let fam : Fin 3 → FiniteScopeConstraint Unit (fun _ => Bool) := fun i =>
      if i = 0 then ⟨{()}, fun β => β ⟨(), Finset.mem_singleton_self ()⟩ = false⟩
      else ⟨{()}, fun β => β ⟨(), Finset.mem_singleton_self ()⟩ = true⟩
    have hsat_single : ∀ j : Fin 3, ∃ α : GlobalAssign (fun _ : Unit => Bool), Sat (fam j) α := by
      intro j
      fin_cases j
      · exact ⟨fun _ => false, rfl⟩
      · exact ⟨fun _ => true, rfl⟩
      · exact ⟨fun _ => true, rfl⟩
    have hunsat01 : IsUnsatCore fam {0, 1} := by
      rintro ⟨α, hα⟩
      have h0 : α () = false := hα 0 (by simp)
      have h1 : α () = true := hα 1 (by simp)
      cases (h0.symm.trans h1)
    have hunsat02 : IsUnsatCore fam {0, 2} := by
      rintro ⟨α, hα⟩
      have h0 : α () = false := hα 0 (by simp)
      have h2 : α () = true := hα 2 (by simp)
      cases (h0.symm.trans h2)
    have hmin_pair : ∀ (j : Fin 3), j ≠ 0 → IsUnsatCore fam {0, j} →
        IsMinimalUnsatCore fam {0, j} := by
      intro j hj0 huc
      refine ⟨huc, fun F' hssub hF' => ?_⟩
      apply hF'
      have hnot : ¬ ({0, j} : Finset (Fin 3)) ⊆ F' := (lt_iff_le_not_le.mp hssub).2
      by_cases h0 : (0 : Fin 3) ∈ F'
      · have hj : j ∉ F' := fun hj => hnot (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxj
          · exact h0
          · rw [Finset.mem_singleton.mp hxj]; exact hj)
        refine ⟨fun _ => false, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp (hssub.1 hi) with rfl | hij
        · rfl
        · exact absurd (Finset.mem_singleton.mp hij ▸ hi) hj
      · refine ⟨fun _ => true, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp (hssub.1 hi) with rfl | hij
        · exact absurd hi h0
        · rw [Finset.mem_singleton.mp hij]
          simp [Sat, fam, hj0, restrict]
    have hmin01 : IsMinimalUnsatCore fam {0, 1} := hmin_pair 1 (by decide) hunsat01
    have hmin02 : IsMinimalUnsatCore fam {0, 2} := hmin_pair 2 (by decide) hunsat02
    have hunsatU : IsUnsatCore fam Finset.univ := fun ⟨α, hα⟩ =>
      hunsat01 ⟨α, fun i _ => hα i (Finset.mem_univ i)⟩
    have hnotminU : ¬ IsMinimalUnsatCore fam Finset.univ := by
      intro hmin
      have hssub : ({0, 1} : Finset (Fin 3)) ⊂ Finset.univ := by
        rw [lt_iff_le_not_le]
        refine ⟨Finset.subset_univ _, fun h => ?_⟩
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h (Finset.mem_univ 2)
        simp at h2
      exact hmin.2 {0, 1} hssub hunsat01
    exact ⟨hmin01, hmin02, hunsatU, hnotminU⟩
  · let Allowed : ∀ S : Finset (Fin 1), Set (LocalAssign (fun _ : Fin 1 => Bool) S) :=
      fun _ => Set.univ
    let p0 : PartialState (Fin 1) (fun _ => Bool) :=
      ⟨∅, fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
    let pF : PartialState (Fin 1) (fun _ => Bool) := ⟨{0}, fun _ => false⟩
    let pT : PartialState (Fin 1) (fun _ => Bool) := ⟨{0}, fun _ => true⟩
    have hssub : (∅ : Finset (Fin 1)) ⊂ {0} := by
      rw [lt_iff_le_not_le]
      refine ⟨Finset.empty_subset _, fun h => Finset.notMem_empty 0 (h (Finset.mem_singleton_self 0))⟩
    have hstepF : ExtStep Allowed p0 pF :=
      ⟨trivial, trivial, hssub, by funext ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)⟩
    have hstepT : ExtStep Allowed p0 pT :=
      ⟨trivial, trivial, hssub, by funext ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)⟩
    have heqv : Relation.EqvGen (ExtStep Allowed) pF pT :=
      Relation.EqvGen.trans pF p0 pT
        (Relation.EqvGen.symm p0 pF (Relation.EqvGen.rel p0 pF hstepF))
        (Relation.EqvGen.rel p0 pT hstepT)
    have hnot : ¬ Relation.ReflTransGen (ExtStep Allowed) pF pT := by
      intro hr
      rcases extReachable_extends Allowed hr with ⟨_, hres⟩
      have hft : true = false := congrFun hres ⟨0, Finset.mem_singleton_self 0⟩
      cases hft
    exact ⟨heqv, hnot⟩

end InfiniteGlobalization

#print axioms InfiniteGlobalization.finitelySatisfiable_of_globalSatisfiable
#print axioms InfiniteGlobalization.not_globalSatisfiable_of_unsatCore
#print axioms InfiniteGlobalization.globalProj_subset_iInter_finProj
#print axioms InfiniteGlobalization.compactness_global
#print axioms InfiniteGlobalization.compactness_tight
#print axioms InfiniteGlobalization.compactness_activeVars
#print axioms InfiniteGlobalization.exists_unsatCore_iff_not_globalSatisfiable
#print axioms InfiniteGlobalization.exists_minimal_unsatCore_of_unsat
#print axioms InfiniteGlobalization.projection_extension_iff
#print axioms InfiniteGlobalization.globalProj_eq_iInter_finProj
#print axioms InfiniteGlobalization.projection_extension_tight_iff
#print axioms InfiniteGlobalization.exists_finset_globalProj_eq_finProj
#print axioms InfiniteGlobalization.projection_extension_set_iff
#print axioms InfiniteGlobalization.globalProjSet_eq_iInter_finProjSet
#print axioms InfiniteGlobalization.inverseLimit_globalization
#print axioms InfiniteGlobalization.coherent_extension_globalization
#print axioms InfiniteGlobalization.buildSequentialAssign_spec
#print axioms InfiniteGlobalization.globalSatisfiable_comp_preserve
#print axioms InfiniteGlobalization.globalSatisfiable_comp_reflect_surjective
#print axioms InfiniteGlobalization.domainMap_preserve_globalSatisfiable
#print axioms InfiniteGlobalization.domainMap_reflect_globalSatisfiable_of_section
#print axioms InfiniteGlobalization.extReachable_extends
#print axioms InfiniteGlobalization.cm1_infinite_domain_fails_compactness
#print axioms InfiniteGlobalization.cm1b_infinite_domain_fails_projection_extension
#print axioms InfiniteGlobalization.cm2_infinite_scope_fails_compactness_and_projection
#print axioms InfiniteGlobalization.cm3_empty_domain_fails_tight_compactness
#print axioms InfiniteGlobalization.cm4_infinite_proj_no_single_finite_stage
#print axioms InfiniteGlobalization.cm5_degenerate_empty_carriers
#print axioms InfiniteGlobalization.cm6_nonunique_reindex_cores_and_operational_ne_eqv