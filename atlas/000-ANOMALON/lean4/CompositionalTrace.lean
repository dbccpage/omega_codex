import Mathlib

/-!
# 011 — Faithful compositional trace representation

Faithful compositional representations of finite categories via:
1. The slice-fiber (Yoneda-style) representation `F(x) = Σ a, Hom(a, x)` and exact
   cardinality bounds.
2. The local-identity obstruction to the naive arrow-semigroup-with-zero construction
   and the sharp distinction between hom-set faithfulness and total-arrow injectivity.
3. Exact characterization of finite-monoid representability: a finite category admits
   a faithful functor into a finite one-object category iff it is Dedekind-finite
   (every split monomorphism is an isomorphism), separated from infinite-monoid
   representability by the 2-object, 5-arrow split-idempotent category.
4. Exact minimum cardinality and uniqueness up to isomorphism of a faithful
   compositional trace monoid for connected finite groupoids, contrasted with a
   disconnected finite groupoid countermodel via Lagrange's theorem on units.
-/

namespace CompositionalTrace

universe u v w z

/-! ## Section 1: Small categories, functors, faithfulness, and one-object monoid categories -/

/-- A small category with composition written in standard left-to-right-applied order `g ∘ f`. -/
structure SmallCategory where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (x : Obj) → Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C : SmallCategory.{u, v}) (D : SmallCategory.{w, z}) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Hom-set faithfulness of a functor. -/
def Faithful {C : SmallCategory.{u, v}} {D : SmallCategory.{w, z}}
    (G : CatFunctor C D) : Prop :=
  ∀ {x y : C.Obj} {f g : C.Hom x y}, G.map f = G.map g → f = g

/-- Total set of all arrows of `C`. -/
def TotalArrow (C : SmallCategory.{u, v}) : Type (max u v) :=
  Σ (x : C.Obj) (y : C.Obj), C.Hom x y

instance instFintypeTotalArrow (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] : Fintype (TotalArrow C) :=
  inferInstanceAs (Fintype (Σ (x : C.Obj) (y : C.Obj), C.Hom x y))

/-- The one-object category associated with a monoid `M`. -/
def oneObjCat (M : Type w) [Monoid M] : SmallCategory.{0, w} where
  Obj := PUnit
  Hom _ _ := M
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  comp_assoc := mul_assoc

/-- Injectivity of a monoid-valued functor on the total set of arrows (distinct from hom-set faithfulness). -/
def TotalArrowInjective {C : SmallCategory.{u, v}} {M : Type w} [Monoid M]
    (G : CatFunctor C (oneObjCat M)) : Prop :=
  Function.Injective (fun a : TotalArrow C => (G.map (x := a.1) (y := a.2.1) a.2.2 : M))

/-- Isomorphisms in a small category. -/
def IsIso (C : SmallCategory.{u, v}) {x y : C.Obj} (f : C.Hom x y) : Prop :=
  ∃ g : C.Hom y x, C.comp g f = C.id x ∧ C.comp f g = C.id y

/-- A category is Dedekind-finite when every retraction / split monomorphism is an isomorphism. -/
def DedekindFinite (C : SmallCategory.{u, v}) : Prop :=
  ∀ {x y : C.Obj} (f : C.Hom x y) (g : C.Hom y x),
    C.comp g f = C.id x → C.comp f g = C.id y

/-- Endomorphism monoid on a type `α` with multiplication `f ∘ g`. -/
structure EndMonoid (α : Type u) where
  toFun : α → α

theorem EndMonoid.ext {α : Type u} {f g : EndMonoid α}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

instance (α : Type u) : Monoid (EndMonoid α) where
  mul f g := ⟨fun x => f.toFun (g.toFun x)⟩
  one := ⟨id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def endMonoidEquiv (α : Type u) : EndMonoid α ≃ (α → α) where
  toFun := EndMonoid.toFun
  invFun := EndMonoid.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (α : Type u) [Fintype α] [DecidableEq α] : Fintype (EndMonoid α) :=
  Fintype.ofEquiv (α → α) (endMonoidEquiv α).symm

/-! ## Section 2: The slice-fiber representation `F(x) = Σ a, Hom(a, x)` (Requirements 1–5) -/

/-- The slice fiber `F(x) = Σ a : Ob(C), Hom(a, x)`. -/
def SliceFiber (C : SmallCategory.{u, v}) (x : C.Obj) : Type (max u v) :=
  Σ a : C.Obj, C.Hom a x

/-- The action of a morphism `f : x → y` on slice fibers: `F(f)(a, g) = (a, f ∘ g)`. -/
def sliceMap (C : SmallCategory.{u, v}) {x y : C.Obj} (f : C.Hom x y) :
    SliceFiber C x → SliceFiber C y :=
  fun ⟨a, g⟩ => ⟨a, C.comp f g⟩

/-- Requirement 1: `F` preserves identities (constructive). -/
theorem sliceMap_id (C : SmallCategory.{u, v}) (x : C.Obj) :
    sliceMap C (C.id x) = id := by
  funext ⟨a, g⟩
  change (⟨a, C.comp (C.id x) g⟩ : SliceFiber C x) = ⟨a, g⟩
  rw [C.id_comp]

/-- Requirement 2: `F` preserves composition (constructive). -/
theorem sliceMap_comp (C : SmallCategory.{u, v}) {x y z : C.Obj}
    (f₂ : C.Hom y z) (f₁ : C.Hom x y) :
    sliceMap C (C.comp f₂ f₁) = sliceMap C f₂ ∘ sliceMap C f₁ := by
  funext ⟨a, g⟩
  change (⟨a, C.comp (C.comp f₂ f₁) g⟩ : SliceFiber C z) = ⟨a, C.comp f₂ (C.comp f₁ g)⟩
  rw [C.comp_assoc]

/-- Requirement 3: `F` is faithful on every hom-set (constructive). -/
theorem sliceMap_faithful (C : SmallCategory.{u, v}) {x y : C.Obj}
    {f₁ f₂ : C.Hom x y} (h : sliceMap C f₁ = sliceMap C f₂) :
    f₁ = f₂ := by
  have hx := congrFun h ⟨x, C.id x⟩
  change (⟨x, C.comp f₁ (C.id x)⟩ : SliceFiber C y) = ⟨x, C.comp f₂ (C.id x)⟩ at hx
  rw [C.comp_id, C.comp_id] at hx
  exact eq_of_heq (Sigma.mk.inj hx).2

/-- Requirement 4: Each `F(x)` is constructively finite when `Ob(C)` and all hom-sets are finite. -/
instance instFintypeSliceFiber (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Fintype (SliceFiber C x) :=
  inferInstanceAs (Fintype (Σ a : C.Obj, C.Hom a x))

/-- Requirement 5a (exact formula): `|F(x)| = ∑ a, |Hom(a, x)|`. -/
theorem card_sliceFiber_eq_sum (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Fintype.card (SliceFiber C x) = ∑ a : C.Obj, Fintype.card (C.Hom a x) :=
  Fintype.card_sigma

/-- Requirement 5b (lower bounds): `1 ≤ |Hom(x, x)| ≤ |F(x)|`. -/
theorem card_sliceFiber_lower_bounds (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    1 ≤ Fintype.card (C.Hom x x) ∧ Fintype.card (C.Hom x x) ≤ Fintype.card (SliceFiber C x) := by
  constructor
  · haveI : Nonempty (C.Hom x x) := ⟨C.id x⟩
    exact Fintype.card_pos
  · rw [card_sliceFiber_eq_sum]
    exact Finset.single_le_sum (f := fun a => Fintype.card (C.Hom a x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

/-- Requirement 5c (uniform hom-set upper bound): if every `|Hom(a, x)| ≤ H`, then
    `|F(x)| ≤ |Ob(C)| * H`. -/
theorem card_sliceFiber_le_mul (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) (H : ℕ)
    (hH : ∀ a : C.Obj, Fintype.card (C.Hom a x) ≤ H) :
    Fintype.card (SliceFiber C x) ≤ Fintype.card C.Obj * H := by
  rw [card_sliceFiber_eq_sum]
  calc ∑ a : C.Obj, Fintype.card (C.Hom a x)
      ≤ ∑ _a : C.Obj, H := Finset.sum_le_sum fun a _ => hH a
    _ = Fintype.card C.Obj * H := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- Requirement 5d (global sum and total-arrow bound):
    `∑ x, |F(x)| = |TotalArrow C|` and `|F(x)| ≤ |TotalArrow C|`. -/
theorem sum_card_sliceFiber_eq_totalArrow (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] :
    (∑ x : C.Obj, Fintype.card (SliceFiber C x)) = Fintype.card (TotalArrow C) := by
  have h1 : (∑ x : C.Obj, Fintype.card (SliceFiber C x)) =
      ∑ x : C.Obj, ∑ a : C.Obj, Fintype.card (C.Hom a x) :=
    Finset.sum_congr rfl fun x _ => card_sliceFiber_eq_sum C x
  rw [h1, Finset.sum_comm]
  change (∑ a : C.Obj, ∑ x : C.Obj, Fintype.card (C.Hom a x)) =
      Fintype.card (Σ a : C.Obj, Σ x : C.Obj, C.Hom a x)
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun a _ => (Fintype.card_sigma).symm

theorem card_sliceFiber_le_totalArrow (C : SmallCategory.{u, v})
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Fintype.card (SliceFiber C x) ≤ Fintype.card (TotalArrow C) := by
  rw [← sum_card_sliceFiber_eq_totalArrow C]
  exact Finset.single_le_sum (f := fun x => Fintype.card (SliceFiber C x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

/-! ## Section 3: Local-identity obstruction and hom-set faithfulness vs. total-arrow injectivity -/

/-- Naive arrow multiplication with absorbing zero `none`. -/
def arrowMul0 {C : SmallCategory.{u, v}} [DecidableEq C.Obj] :
    Option (TotalArrow C) → Option (TotalArrow C) → Option (TotalArrow C)
  | some ⟨y, z, g⟩, some ⟨x, y', f⟩ =>
      if h : y' = y then some ⟨x, z, C.comp g (h ▸ f)⟩ else none
  | _, _ => none

theorem arrowMul0_none_left {C : SmallCategory.{u, v}} [DecidableEq C.Obj]
    (a : Option (TotalArrow C)) : arrowMul0 none a = none := rfl

theorem arrowMul0_none_right {C : SmallCategory.{u, v}} [DecidableEq C.Obj]
    (a : Option (TotalArrow C)) : arrowMul0 a none = none := by
  cases a <;> rfl

/-- Associativity of the naive arrow semigroup with zero (constructive). -/
theorem arrowMul0_assoc {C : SmallCategory.{u, v}} [DecidableEq C.Obj]
    (a b c : Option (TotalArrow C)) :
    arrowMul0 (arrowMul0 a b) c = arrowMul0 a (arrowMul0 b c) := by
  cases a with
  | none => rfl
  | some u =>
    cases b with
    | none => rfl
    | some v =>
      cases c with
      | none => rw [arrowMul0_none_right, arrowMul0_none_right, arrowMul0_none_right]
      | some w =>
        rcases u with ⟨z₁, z₂, h⟩
        rcases v with ⟨y₁, y₂, g⟩
        rcases w with ⟨x₁, x₂, f⟩
        dsimp only [arrowMul0]
        by_cases h1 : y₂ = z₁
        · subst h1
          by_cases h2 : x₂ = y₁
          · subst h2
            simp only [↓reduceDIte, C.comp_assoc]
          · simp only [↓reduceDIte, h2]
        · by_cases h2 : x₂ = y₁
          · subst h2
            simp only [↓reduceDIte, h1]
          · simp only [h1, h2, ↓reduceDIte]

/-- Local-identity obstruction (left): when `C` has two distinct objects, the naive
    arrow semigroup with zero admits no left identity element (constructive). -/
theorem arrowMul0_no_left_id {C : SmallCategory.{u, v}} [DecidableEq C.Obj]
    {x y : C.Obj} (hne : x ≠ y) :
    ¬ ∃ u : Option (TotalArrow C), ∀ a : Option (TotalArrow C), arrowMul0 u a = a := by
  rintro ⟨u, hu⟩
  cases u with
  | none =>
    have hx := hu (some ⟨x, x, C.id x⟩)
    exact (by first | cases hx | exact absurd hx (by simp))
  | some t =>
    rcases t with ⟨a, b, h⟩
    have hx := hu (some ⟨x, x, C.id x⟩)
    have hy := hu (some ⟨y, y, C.id y⟩)
    dsimp only [arrowMul0] at hx hy
    have hxa : x = a := by
      by_cases h1 : x = a
      · exact h1
      · simp only [h1, ↓reduceDIte] at hx
        exact (by first | cases hx | exact absurd hx (by simp))
    have hya : y = a := by
      by_cases h2 : y = a
      · exact h2
      · simp only [h2, ↓reduceDIte] at hy
        exact (by first | cases hy | exact absurd hy (by simp))
    exact hne (hxa.trans hya.symm)

/-- Local-identity obstruction (right): when `C` has two distinct objects, the naive
    arrow semigroup with zero admits no right identity element (constructive). -/
theorem arrowMul0_no_right_id {C : SmallCategory.{u, v}} [DecidableEq C.Obj]
    {x y : C.Obj} (hne : x ≠ y) :
    ¬ ∃ u : Option (TotalArrow C), ∀ a : Option (TotalArrow C), arrowMul0 a u = a := by
  rintro ⟨u, hu⟩
  cases u with
  | none =>
    have hx := hu (some ⟨x, x, C.id x⟩)
    rw [arrowMul0_none_right] at hx
    exact (by first | cases hx | exact absurd hx (by simp))
  | some t =>
    rcases t with ⟨a, b, h⟩
    have hx := hu (some ⟨x, x, C.id x⟩)
    have hy := hu (some ⟨y, y, C.id y⟩)
    dsimp only [arrowMul0] at hx hy
    have hbx : b = x := by
      by_cases h1 : b = x
      · exact h1
      · simp only [h1, ↓reduceDIte] at hx
        exact (by first | cases hx | exact absurd hx (by simp))
    have hby : b = y := by
      by_cases h2 : b = y
      · exact h2
      · simp only [h2, ↓reduceDIte] at hy
        exact (by first | cases hy | exact absurd hy (by simp))
    exact hne (hbx.symm.trans hby)

/-- Adjoining a fresh global unit `none` to the naive arrow semigroup with zero yields a
    monoid, whose canonical arrow embedding is total-arrow injective and preserves composable
    products, yet fails to preserve any local identity arrow. -/
structure ArrowMonoidWithZero (C : SmallCategory.{u, v}) where
  val : Option (Option (TotalArrow C))

def arrowMonoidMul {C : SmallCategory.{u, v}} [DecidableEq C.Obj] :
    ArrowMonoidWithZero C → ArrowMonoidWithZero C → ArrowMonoidWithZero C
  | ⟨none⟩, b => b
  | a, ⟨none⟩ => a
  | ⟨some u⟩, ⟨some v⟩ => ⟨some (arrowMul0 u v)⟩

instance instMonoidArrowMonoidWithZero (C : SmallCategory.{u, v}) [DecidableEq C.Obj] :
    Monoid (ArrowMonoidWithZero C) where
  mul := arrowMonoidMul
  one := ⟨none⟩
  one_mul _ := rfl
  mul_one a := by cases a with | mk o => cases o <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨oa⟩
    rcases b with ⟨ob⟩
    rcases c with ⟨oc⟩
    cases oa <;> cases ob <;> cases oc <;> first
      | rfl
      | exact congrArg (fun t => ArrowMonoidWithZero.mk (some t)) (arrowMul0_assoc _ _ _)

def arrowEmbed {C : SmallCategory.{u, v}} (a : TotalArrow C) : ArrowMonoidWithZero C :=
  ⟨some (some a)⟩

theorem arrowEmbed_injective (C : SmallCategory.{u, v}) :
    Function.Injective (arrowEmbed (C := C)) := by
  intro a b h
  exact Option.some.inj (Option.some.inj (congrArg ArrowMonoidWithZero.val h))

theorem arrowEmbed_comp {C : SmallCategory.{u, v}} [DecidableEq C.Obj]
    {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) :
    arrowEmbed ⟨x, z, C.comp g f⟩ = arrowEmbed ⟨y, z, g⟩ * arrowEmbed ⟨x, y, f⟩ := by
  show ArrowMonoidWithZero.mk (some (some ⟨x, z, C.comp g f⟩)) =
    ArrowMonoidWithZero.mk (some (arrowMul0 (some ⟨y, z, g⟩) (some ⟨x, y, f⟩)))
  simp only [arrowMul0, ↓reduceDIte]

/-- Obstruction: adjoining a fresh unit breaks identity preservation for every object. -/
theorem arrowEmbed_ne_one {C : SmallCategory.{u, v}} [DecidableEq C.Obj] (x : C.Obj) :
    arrowEmbed ⟨x, x, C.id x⟩ ≠ (1 : ArrowMonoidWithZero C) := by
  intro h
  exact (by first | cases (congrArg ArrowMonoidWithZero.val h) | exact absurd (congrArg ArrowMonoidWithZero.val h) (by simp))

/-- Every functor into a one-object monoid category collapses all local identities to `1`. -/
theorem functor_to_monoid_collapses_identities {C : SmallCategory.{u, v}}
    {M : Type w} [Monoid M] (G : CatFunctor C (oneObjCat M)) (x y : C.Obj) :
    G.map (C.id x) = G.map (C.id y) := by
  rw [G.map_id x, G.map_id y]
  rfl

/-- Distinction theorem: whenever `C` has two distinct objects, NO functor into ANY
    one-object monoid category can be injective on the total set of arrows. -/
theorem not_totalArrowInjective_of_two_objects {C : SmallCategory.{u, v}}
    {M : Type w} [Monoid M] (G : CatFunctor C (oneObjCat M))
    {x y : C.Obj} (hne : x ≠ y) :
    ¬ TotalArrowInjective G := by
  intro hinj
  unfold TotalArrowInjective at hinj
  have heq : (⟨x, x, C.id x⟩ : TotalArrow C) = ⟨y, y, C.id y⟩ :=
    hinj (functor_to_monoid_collapses_identities G x y)
  exact hne (Sigma.mk.inj heq).1

/-- On a subsingleton-object category, hom-set faithfulness and total-arrow injectivity coincide. -/
theorem totalArrowInjective_iff_faithful_of_subsingleton {C : SmallCategory.{u, v}}
    [Subsingleton C.Obj] {M : Type w} [Monoid M] (G : CatFunctor C (oneObjCat M)) :
    TotalArrowInjective G ↔ Faithful G := by
  unfold TotalArrowInjective
  constructor
  · intro hinj x y f g hfg
    have heq := @hinj ⟨x, y, f⟩ ⟨x, y, g⟩ hfg
    have h2 : (⟨y, f⟩ : Σ y', C.Hom x y') = ⟨y, g⟩ := eq_of_heq (Sigma.mk.inj heq).2
    exact eq_of_heq (Sigma.mk.inj h2).2
  · intro hfaith ⟨x₁, y₁, f₁⟩ ⟨x₂, y₂, f₂⟩ hmap
    have hx : x₁ = x₂ := Subsingleton.elim x₁ x₂
    have hy : y₁ = y₂ := Subsingleton.elim y₁ y₂
    subst hx; subst hy
    have hf : f₁ = f₂ := hfaith hmap
    subst hf
    rfl

/-! ## Section 4: Dedekind-finiteness obstruction and minimal finite counterexample -/

private theorem pow_mul_pow_eq_one {M : Type w} [Monoid M] {a b : M}
    (hba : b * a = 1) : ∀ n : ℕ, b ^ n * a ^ n = 1
  | 0 => by simp
  | n + 1 => by
      calc b ^ (n + 1) * a ^ (n + 1)
          = (b ^ n * b) * (a * a ^ n) := by rw [pow_succ, pow_succ']
        _ = b ^ n * ((b * a) * a ^ n) := by rw [mul_assoc, mul_assoc]
        _ = b ^ n * a ^ n := by rw [hba, one_mul]
        _ = 1 := pow_mul_pow_eq_one hba n

/-- Every finite monoid is Dedekind-finite: `b * a = 1 → a * b = 1` (constructive via Pigeonhole). -/
theorem finite_monoid_dedekind_finite {M : Type w} [Monoid M] [Fintype M]
    {a b : M} (hba : b * a = 1) : a * b = 1 := by
  have hlt : Fintype.card M < Fintype.card (Fin (Fintype.card M + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card M + 1) => a ^ k.val) hlt
  have hord : ∃ p q : ℕ, p < q ∧ a ^ p = a ^ q := by
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
    · exact ⟨i.val, j.val, hlt', hij⟩
    · exact ⟨j.val, i.val, hgt', hij.symm⟩
  rcases hord with ⟨p, q, hpq, hapq⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q = p + (m + 1) := ⟨q - p - 1, by omega⟩
  have hpow1 : a ^ (m + 1) = 1 := by
    calc a ^ (m + 1)
        = 1 * a ^ (m + 1) := (one_mul _).symm
      _ = (b ^ p * a ^ p) * a ^ (m + 1) := by rw [pow_mul_pow_eq_one hba p]
      _ = b ^ p * (a ^ p * a ^ (m + 1)) := mul_assoc _ _ _
      _ = b ^ p * a ^ (p + (m + 1)) := by rw [pow_add a p (m + 1)]
      _ = b ^ p * a ^ q := by rw [← hm]
      _ = b ^ p * a ^ p := by rw [← hapq]
      _ = 1 := pow_mul_pow_eq_one hba p
  have hbm : b = a ^ m := by
    calc b = b * 1 := (mul_one b).symm
      _ = b * a ^ (m + 1) := by rw [hpow1]
      _ = b * (a * a ^ m) := by rw [pow_succ']
      _ = (b * a) * a ^ m := (mul_assoc _ _ _).symm
      _ = a ^ m := by rw [hba, one_mul]
  calc a * b = a * a ^ m := by rw [hbm]
    _ = a ^ (m + 1) := (pow_succ' a m).symm
    _ = 1 := hpow1

/-- General necessity theorem: any category admitting a faithful functor into a
    Dedekind-finite monoid must itself be Dedekind-finite (constructive). -/
theorem dedekindFinite_of_faithful_to_dedekindFinite_monoid {C : SmallCategory.{u, v}}
    {M : Type w} [Monoid M] (hM : ∀ a b : M, b * a = 1 → a * b = 1)
    (G : CatFunctor C (oneObjCat M)) (hG : Faithful G) :
    DedekindFinite C := by
  intro x y f g hgf
  let mf : M := G.map f
  let mg : M := G.map g
  have hba : mg * mf = 1 :=
    (G.map_comp g f).symm.trans ((congrArg (fun t => (G.map t : M)) hgf).trans (G.map_id x))
  have hab : mf * mg = 1 := hM mf mg hba
  exact hG ((G.map_comp f g).trans (Eq.trans hab (G.map_id y).symm))

/-- Corollary: any category admitting a faithful functor into a finite monoid
    must be Dedekind-finite (constructive). -/
theorem dedekindFinite_of_faithful_to_finite_monoid {C : SmallCategory.{u, v}}
    {M : Type w} [Monoid M] [Fintype M]
    (G : CatFunctor C (oneObjCat M)) (hG : Faithful G) :
    DedekindFinite C :=
  dedekindFinite_of_faithful_to_dedekindFinite_monoid
    (fun _ _ h => finite_monoid_dedekind_finite h) G hG

/- Minimal finite counterexample (2 objects, 5 arrows): the split-idempotent category.
    Objects: `false` (retract), `true` (ambient).
    Arrows: `id_false`, `sec : false → true`, `ret : true → false`, `id_true`, `idem = sec ∘ ret`. -/
namespace SplitIdemCat

def SplitHom : Bool → Bool → Type
  | false, false => Unit
  | false, true  => Unit
  | true,  false => Unit
  | true,  true  => Bool

def splitId : (x : Bool) → SplitHom x x
  | false => ()
  | true  => true

def splitComp : ∀ {x y z : Bool}, SplitHom y z → SplitHom x y → SplitHom x z
  | false, _, false, _, _ => ()
  | false, _, true,  _, _ => ()
  | true,  _, false, _, _ => ()
  | true,  false, true, (), () => false
  | true,  true,  true, b₂, b₁ => b₂ && b₁

def cat : SmallCategory.{0, 0} where
  Obj := Bool
  Hom := SplitHom
  id := splitId
  comp := splitComp
  id_comp := by intro x y f; cases x <;> cases y <;> cases f <;> rfl
  comp_id := by intro x y f; cases x <;> cases y <;> cases f <;> rfl
  comp_assoc := by
    intro w x y z h g f
    cases w <;> cases x <;> cases y <;> cases z <;> cases h <;> cases g <;> cases f <;> rfl

instance : Fintype cat.Obj := inferInstanceAs (Fintype Bool)

instance instFintypeSplitHom (x y : cat.Obj) : Fintype (cat.Hom x y) := by
  cases x <;> cases y <;> dsimp [cat, SplitHom] <;> infer_instance

theorem card_totalArrows : Fintype.card (TotalArrow cat) = 5 := by
  rfl

theorem not_dedekindFinite : ¬ DedekindFinite cat := by
  intro hDF
  let s : cat.Hom false true := ()
  let r : cat.Hom true false := ()
  have h : cat.comp s r = cat.id true := hDF s r rfl
  exact Bool.false_ne_true h

/-- Impossibility theorem: `SplitIdemCat.cat` is a finite category admitting NO faithful
    functor into ANY finite one-object monoid category. -/
theorem no_faithful_to_finite_monoid (M : Type w) [Monoid M] [Fintype M] :
    ¬ ∃ G : CatFunctor cat (oneObjCat M), Faithful G := by
  rintro ⟨G, hG⟩
  exact not_dedekindFinite (dedekindFinite_of_faithful_to_finite_monoid G hG)

/-- Sharp separation from infinite monoids: `SplitIdemCat.cat` DOES admit a faithful
    functor into the infinite monoid `EndMonoid ℕ` via `Nat.succ` and `Nat.pred`. -/
def toEndNat : CatFunctor cat (oneObjCat (EndMonoid ℕ)) where
  obj _ := PUnit.unit
  map := fun {x y} f =>
    match x, y, f with
    | false, false, () => ⟨id⟩
    | false, true,  () => ⟨Nat.succ⟩
    | true,  false, () => ⟨Nat.pred⟩
    | true,  true,  true => ⟨id⟩
    | true,  true,  false => ⟨fun n => Nat.succ (Nat.pred n)⟩
  map_id := by
    intro x
    cases x <;> rfl
  map_comp := by
    intro x y z g f
    cases x <;> cases y <;> cases z <;> cases g <;> cases f <;>
      apply EndMonoid.ext <;> intro n <;> cases n <;> rfl

theorem toEndNat_faithful : Faithful toEndNat := by
  intro x y f g h
  cases x <;> cases y <;> cases f <;> cases g
  · rfl
  · rfl
  · rfl
  · rfl
  · have h0 := congrFun (congrArg EndMonoid.toFun h) 0
    exact (by first | cases h0 | exact absurd h0 (by simp))
  · have h0 := congrFun (congrArg EndMonoid.toFun h) 0
    exact (by first | cases h0 | exact absurd h0 (by simp))
  · rfl

end SplitIdemCat

/-! ## Section 5: Exact characterization — every Dedekind-finite finite category embeds in a finite monoid -/

section DedekindFiniteSufficiency

variable (C : SmallCategory.{u, v})

theorem isIso_id (x : C.Obj) : IsIso C (C.id x) :=
  ⟨C.id x, C.id_comp _, C.id_comp _⟩

theorem isIso_comp {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y z}
    (hf : IsIso C f) (hg : IsIso C g) : IsIso C (C.comp g f) := by
  rcases hf with ⟨f', hff', hf'f⟩
  rcases hg with ⟨g', hgg', hg'g⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · calc C.comp (C.comp f' g') (C.comp g f)
        = C.comp f' (C.comp (C.comp g' g) f) := by rw [C.comp_assoc, ← C.comp_assoc g' g f]
      _ = C.comp f' f := by rw [hgg', C.id_comp]
      _ = C.id x := hff'
  · calc C.comp (C.comp g f) (C.comp f' g')
        = C.comp g (C.comp (C.comp f f') g') := by rw [C.comp_assoc, ← C.comp_assoc f f' g']
      _ = C.comp g g' := by rw [hf'f, C.id_comp]
      _ = C.id z := hg'g

/-- In a Dedekind-finite category, non-isomorphisms form a two-sided ideal:
    if `g ∘ f` is an isomorphism, then both `f` and `g` are isomorphisms. -/
theorem isIso_left_of_comp_isIso (hDF : DedekindFinite C)
    {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y z}
    (hcomp : IsIso C (C.comp g f)) : IsIso C f := by
  rcases hcomp with ⟨h, hleft, _⟩
  have hret : C.comp (C.comp h g) f = C.id x := by
    rw [C.comp_assoc]
    exact hleft
  exact ⟨C.comp h g, hret, hDF f (C.comp h g) hret⟩

theorem isIso_right_of_comp_isIso (hDF : DedekindFinite C)
    {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y z}
    (hcomp : IsIso C (C.comp g f)) : IsIso C g := by
  rcases hcomp with ⟨h, _, hright⟩
  have hsec : C.comp g (C.comp f h) = C.id z := by
    rw [← C.comp_assoc]
    exact hright
  exact ⟨C.comp f h, hDF (C.comp f h) g hsec, hsec⟩

theorem sliceFiber_card_eq_of_isIso
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    {x y : C.Obj} {f : C.Hom x y} (hf : IsIso C f) :
    Fintype.card (SliceFiber C x) = Fintype.card (SliceFiber C y) := by
  rcases hf with ⟨g, hgf, hfg⟩
  refine Fintype.card_congr
    { toFun := sliceMap C f
      invFun := sliceMap C g
      left_inv := fun u => by
        have h := congrFun (sliceMap_comp C g f) u
        rw [hgf, sliceMap_id] at h
        exact h.symm
      right_inv := fun v => by
        have h := congrFun (sliceMap_comp C f g) v
        rw [hfg, sliceMap_id] at h
        exact h.symm }

/-- Uniform padded target cardinality `N = 1 + sup_x |F(x)|` (handles empty `Ob(C)` with `N = 1`). -/
def paddedTargetCard [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] : ℕ :=
  1 + Finset.univ.sup (fun x : C.Obj => Fintype.card (SliceFiber C x))

theorem card_sliceFiber_lt_paddedTargetCard
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Fintype.card (SliceFiber C x) < paddedTargetCard C := by
  have hle : Fintype.card (SliceFiber C x) ≤
      Finset.univ.sup (fun z : C.Obj => Fintype.card (SliceFiber C z)) :=
    Finset.le_sup (f := fun z : C.Obj => Fintype.card (SliceFiber C z)) (Finset.mem_univ x)
  unfold paddedTargetCard
  omega

theorem paddedExtra_pos
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    0 < paddedTargetCard C - Fintype.card (SliceFiber C x) := by
  have := card_sliceFiber_lt_paddedTargetCard C x
  omega

def PaddedFiber [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Type (max u v) :=
  SliceFiber C x ⊕ Fin (paddedTargetCard C - Fintype.card (SliceFiber C x))

instance instFintypePaddedFiber
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Fintype (PaddedFiber C x) :=
  inferInstanceAs (Fintype (SliceFiber C x ⊕ Fin (paddedTargetCard C - Fintype.card (SliceFiber C x))))

theorem card_paddedFiber
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    Fintype.card (PaddedFiber C x) = paddedTargetCard C := by
  change Fintype.card (SliceFiber C x ⊕ Fin (paddedTargetCard C - Fintype.card (SliceFiber C x))) =
    paddedTargetCard C
  rw [Fintype.card_sum, Fintype.card_fin]
  have := card_sliceFiber_lt_paddedTargetCard C x
  omega

section ClassicalPadding
open Classical

/-- Action of morphisms on uniform-cardinality padded slice fibers:
    isomorphisms transport the padding identically; non-isomorphisms collapse padding
    to the distinguished sink `0`. Classical decidability of `IsIso` is used explicitly. -/
noncomputable def paddedMap [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    {x y : C.Obj} (f : C.Hom x y) : PaddedFiber C x → PaddedFiber C y
  | Sum.inl u => Sum.inl (sliceMap C f u)
  | Sum.inr p =>
      if hf : IsIso C f then
        Sum.inr (Fin.cast (congrArg (fun m => paddedTargetCard C - m)
          (sliceFiber_card_eq_of_isIso C hf)) p)
      else
        Sum.inr ⟨0, paddedExtra_pos C y⟩

theorem paddedMap_inr_of_isIso [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    {x y : C.Obj} {f : C.Hom x y} (hf : IsIso C f)
    (p : Fin (paddedTargetCard C - Fintype.card (SliceFiber C x))) :
    paddedMap C f (Sum.inr p) = Sum.inr (Fin.cast (congrArg (fun m => paddedTargetCard C - m)
      (sliceFiber_card_eq_of_isIso C hf)) p) := dif_pos hf

theorem paddedMap_inr_of_not_isIso [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    {x y : C.Obj} {f : C.Hom x y} (hf : ¬ IsIso C f)
    (p : Fin (paddedTargetCard C - Fintype.card (SliceFiber C x))) :
    paddedMap C f (Sum.inr p) = Sum.inr ⟨0, paddedExtra_pos C y⟩ := dif_neg hf

theorem paddedMap_id [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    paddedMap C (C.id x) = id := by
  funext u
  cases u with
  | inl a =>
    change Sum.inl (sliceMap C (C.id x) a) = Sum.inl a
    rw [sliceMap_id]
    rfl
  | inr p =>
    exact paddedMap_inr_of_isIso C (isIso_id C x) p

theorem paddedMap_comp [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    (hDF : DedekindFinite C) {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) :
    paddedMap C (C.comp g f) = paddedMap C g ∘ paddedMap C f := by
  funext u
  cases u with
  | inl a =>
    change Sum.inl (sliceMap C (C.comp g f) a) = Sum.inl (sliceMap C g (sliceMap C f a))
    rw [sliceMap_comp]
    rfl
  | inr p =>
    change paddedMap C (C.comp g f) (Sum.inr p) = paddedMap C g (paddedMap C f (Sum.inr p))
    by_cases hf : IsIso C f
    · by_cases hg : IsIso C g
      · have hgf : IsIso C (C.comp g f) := isIso_comp C hf hg
        rw [paddedMap_inr_of_isIso C hf, paddedMap_inr_of_isIso C hg, paddedMap_inr_of_isIso C hgf]
        rfl
      · have hgf : ¬ IsIso C (C.comp g f) :=
          fun h => hg (isIso_right_of_comp_isIso C hDF h)
        rw [paddedMap_inr_of_isIso C hf, paddedMap_inr_of_not_isIso C hg, paddedMap_inr_of_not_isIso C hgf]
    · by_cases hg : IsIso C g
      · have hgf : ¬ IsIso C (C.comp g f) :=
          fun h => hf (isIso_left_of_comp_isIso C hDF h)
        rw [paddedMap_inr_of_not_isIso C hf, paddedMap_inr_of_isIso C hg, paddedMap_inr_of_not_isIso C hgf]
        rfl
      · have hgf : ¬ IsIso C (C.comp g f) :=
          fun h => hf (isIso_left_of_comp_isIso C hDF h)
        rw [paddedMap_inr_of_not_isIso C hf, paddedMap_inr_of_not_isIso C hg, paddedMap_inr_of_not_isIso C hgf]

theorem paddedMap_faithful [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    {x y : C.Obj} {f₁ f₂ : C.Hom x y} (h : paddedMap C f₁ = paddedMap C f₂) :
    f₁ = f₂ := by
  apply sliceMap_faithful C
  funext u
  have hu := congrFun h (Sum.inl u)
  exact Sum.inl.inj hu

noncomputable def padEquiv [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] (x : C.Obj) :
    PaddedFiber C x ≃ Fin (paddedTargetCard C) :=
  Fintype.equivFinOfCardEq (card_paddedFiber C x)

/-- Faithful functor from any Dedekind-finite finite category into the finite monoid
    `EndMonoid (Fin (paddedTargetCard C))` of cardinality `N^N`. -/
noncomputable def monoidFunctorOfDedekindFinite
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    (hDF : DedekindFinite C) :
    CatFunctor C (oneObjCat (EndMonoid (Fin (paddedTargetCard C)))) where
  obj _ := PUnit.unit
  map := fun {x y} f =>
    ⟨fun k => padEquiv C y (paddedMap C f ((padEquiv C x).symm k))⟩
  map_id := by
    intro x
    apply EndMonoid.ext
    intro k
    change padEquiv C x (paddedMap C (C.id x) ((padEquiv C x).symm k)) = k
    rw [paddedMap_id]
    exact (padEquiv C x).apply_symm_apply k
  map_comp := by
    intro x y z g f
    apply EndMonoid.ext
    intro k
    change padEquiv C z (paddedMap C (C.comp g f) ((padEquiv C x).symm k)) =
      padEquiv C z (paddedMap C g ((padEquiv C y).symm
        (padEquiv C y (paddedMap C f ((padEquiv C x).symm k)))))
    rw [(padEquiv C y).symm_apply_apply, paddedMap_comp C hDF]
    rfl

theorem monoidFunctorOfDedekindFinite_faithful
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)]
    (hDF : DedekindFinite C) :
    Faithful (monoidFunctorOfDedekindFinite C hDF) := by
  intro x y f₁ f₂ h
  apply paddedMap_faithful C
  funext u
  have hk := congrFun (congrArg EndMonoid.toFun h) (padEquiv C x u)
  change padEquiv C y (paddedMap C f₁ ((padEquiv C x).symm (padEquiv C x u))) =
    padEquiv C y (paddedMap C f₂ ((padEquiv C x).symm (padEquiv C x u))) at hk
  rw [(padEquiv C x).symm_apply_apply] at hk
  exact (padEquiv C y).injective hk

end ClassicalPadding

/-- Main characterization theorem: a finite category admits a faithful functor into a
    finite one-object monoid category iff it is Dedekind-finite. -/
theorem exists_faithful_finite_monoid_iff_dedekindFinite
    [Fintype C.Obj] [∀ a b : C.Obj, Fintype (C.Hom a b)] :
    (∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (G : CatFunctor C (oneObjCat M)), Faithful G) ↔
      DedekindFinite C := by
  constructor
  · rintro ⟨M, _, _, G, hG⟩
    exact dedekindFinite_of_faithful_to_finite_monoid G hG
  · intro hDF
    exact ⟨EndMonoid (Fin (paddedTargetCard C)), inferInstance, inferInstance,
      monoidFunctorOfDedekindFinite C hDF, monoidFunctorOfDedekindFinite_faithful C hDF⟩

end DedekindFiniteSufficiency

/-! ## Section 6: Connected finite groupoids — exact minimum trace monoid cardinality and uniqueness -/

/-- A small groupoid: a small category with explicit inverses. -/
structure SmallGroupoid extends SmallCategory.{u, v} where
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- Connectedness of a groupoid: every hom-set is nonempty. -/
def Connected (G : SmallGroupoid.{u, v}) : Prop :=
  ∀ x y : G.Obj, Nonempty (G.Hom x y)

/-- The vertex group `Aut_G(x₀) = Hom_G(x₀, x₀)` at a basepoint `x₀`. -/
structure VertexGroup (G : SmallGroupoid.{u, v}) (x₀ : G.Obj) where
  hom : G.Hom x₀ x₀

theorem VertexGroup.ext {G : SmallGroupoid.{u, v}} {x₀ : G.Obj}
    {a b : VertexGroup G x₀} (h : a.hom = b.hom) : a = b := by
  cases a; cases b; cases h; rfl

def vertexGroupEquiv (G : SmallGroupoid.{u, v}) (x₀ : G.Obj) :
    VertexGroup G x₀ ≃ G.Hom x₀ x₀ where
  toFun := VertexGroup.hom
  invFun := VertexGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeVertexGroup (G : SmallGroupoid.{u, v}) (x₀ : G.Obj)
    [Fintype (G.Hom x₀ x₀)] : Fintype (VertexGroup G x₀) :=
  Fintype.ofEquiv (G.Hom x₀ x₀) (vertexGroupEquiv G x₀).symm

theorem card_vertexGroup (G : SmallGroupoid.{u, v}) (x₀ : G.Obj)
    [Fintype (G.Hom x₀ x₀)] :
    Fintype.card (VertexGroup G x₀) = Fintype.card (G.Hom x₀ x₀) :=
  Fintype.card_congr (vertexGroupEquiv G x₀)

instance instGroupVertexGroup (G : SmallGroupoid.{u, v}) (x₀ : G.Obj) :
    Group (VertexGroup G x₀) where
  mul a b := ⟨G.comp a.hom b.hom⟩
  one := ⟨G.id x₀⟩
  inv a := ⟨G.inv a.hom⟩
  mul_assoc a b c := VertexGroup.ext (G.comp_assoc a.hom b.hom c.hom)
  one_mul a := VertexGroup.ext (G.id_comp a.hom)
  mul_one a := VertexGroup.ext (G.comp_id a.hom)
  inv_mul_cancel a := VertexGroup.ext (G.inv_comp a.hom)

/-- Constructive faithful (in fact hom-set bijective) functor `G → oneObjCat (VertexGroup G x₀)`
    given an explicit trivialization `α : ∀ x, Hom(x₀, x)`. -/
def groupoidTraceFunctor (G : SmallGroupoid.{u, v}) (x₀ : G.Obj)
    (α : ∀ x : G.Obj, G.Hom x₀ x) :
    CatFunctor G.toSmallCategory (oneObjCat (VertexGroup G x₀)) where
  obj _ := PUnit.unit
  map := fun {x y} f => ⟨G.comp (G.inv (α y)) (G.comp f (α x))⟩
  map_id := by
    intro x
    apply VertexGroup.ext
    change G.comp (G.inv (α x)) (G.comp (G.id x) (α x)) = G.id x₀
    rw [G.id_comp, G.inv_comp]
  map_comp := by
    intro x y z g f
    apply VertexGroup.ext
    change G.comp (G.inv (α z)) (G.comp (G.comp g f) (α x)) =
      G.comp (G.comp (G.inv (α z)) (G.comp g (α y)))
        (G.comp (G.inv (α y)) (G.comp f (α x)))
    calc G.comp (G.inv (α z)) (G.comp (G.comp g f) (α x))
        = G.comp (G.inv (α z)) (G.comp g (G.comp (G.id y) (G.comp f (α x)))) := by
            rw [G.id_comp, G.comp_assoc]
      _ = G.comp (G.inv (α z)) (G.comp g (G.comp (G.comp (α y) (G.inv (α y))) (G.comp f (α x)))) := by
            rw [G.comp_inv]
      _ = G.comp (G.comp (G.inv (α z)) (G.comp g (α y)))
            (G.comp (G.inv (α y)) (G.comp f (α x))) := by
            rw [G.comp_assoc (α y), ← G.comp_assoc g (α y), ← G.comp_assoc (G.inv (α z))]

theorem groupoidTraceFunctor_faithful (G : SmallGroupoid.{u, v}) (x₀ : G.Obj)
    (α : ∀ x : G.Obj, G.Hom x₀ x) :
    Faithful (groupoidTraceFunctor G x₀ α) := by
  intro x y f₁ f₂ h
  have hhom : G.comp (G.inv (α y)) (G.comp f₁ (α x)) =
      G.comp (G.inv (α y)) (G.comp f₂ (α x)) := congrArg VertexGroup.hom h
  have hleft : G.comp f₁ (α x) = G.comp f₂ (α x) := by
    calc G.comp f₁ (α x)
        = G.comp (G.id y) (G.comp f₁ (α x)) := (G.id_comp _).symm
      _ = G.comp (G.comp (α y) (G.inv (α y))) (G.comp f₁ (α x)) := by rw [G.comp_inv]
      _ = G.comp (α y) (G.comp (G.inv (α y)) (G.comp f₁ (α x))) := G.comp_assoc _ _ _
      _ = G.comp (α y) (G.comp (G.inv (α y)) (G.comp f₂ (α x))) := by rw [hhom]
      _ = G.comp (G.comp (α y) (G.inv (α y))) (G.comp f₂ (α x)) := (G.comp_assoc _ _ _).symm
      _ = G.comp f₂ (α x) := by rw [G.comp_inv, G.id_comp]
  calc f₁ = G.comp f₁ (G.id x) := (G.comp_id _).symm
    _ = G.comp f₁ (G.comp (α x) (G.inv (α x))) := by rw [G.comp_inv]
    _ = G.comp (G.comp f₁ (α x)) (G.inv (α x)) := (G.comp_assoc _ _ _).symm
    _ = G.comp (G.comp f₂ (α x)) (G.inv (α x)) := by rw [hleft]
    _ = G.comp f₂ (G.comp (α x) (G.inv (α x))) := G.comp_assoc _ _ _
    _ = f₂ := by rw [G.comp_inv, G.comp_id]

/-- Classical existence of a faithful trace functor onto `VertexGroup G x₀` for any
    connected groupoid `G` with basepoint `x₀`. -/
theorem exists_faithful_to_vertexGroup (G : SmallGroupoid.{u, v})
    (hconn : Connected G) (x₀ : G.Obj) :
    ∃ Φ : CatFunctor G.toSmallCategory (oneObjCat (VertexGroup G x₀)), Faithful Φ := by
  let α : ∀ x : G.Obj, G.Hom x₀ x := fun x => Classical.choice (hconn x₀ x)
  exact ⟨groupoidTraceFunctor G x₀ α, groupoidTraceFunctor_faithful G x₀ α⟩

/-- Induced monoid homomorphism `VertexGroup G x₀ →* M` from any functor `G → oneObjCat M`. -/
def vertexGroupHom {G : SmallGroupoid.{u, v}} {M : Type w} [Monoid M]
    (Φ : CatFunctor G.toSmallCategory (oneObjCat M)) (x₀ : G.Obj) :
    VertexGroup G x₀ →* M where
  toFun a := Φ.map a.hom
  map_one' := Φ.map_id x₀
  map_mul' a b := Φ.map_comp a.hom b.hom

theorem vertexGroupHom_injective {G : SmallGroupoid.{u, v}} {M : Type w} [Monoid M]
    {Φ : CatFunctor G.toSmallCategory (oneObjCat M)} (hΦ : Faithful Φ) (x₀ : G.Obj) :
    Function.Injective (vertexGroupHom Φ x₀) := by
  intro a b h
  exact VertexGroup.ext (hΦ h)

/-- Lower bound: every finite monoid admitting a faithful functor from `G` has cardinality
    at least `|Hom_G(x₀, x₀)|` (constructive). -/
theorem card_vertexGroup_le_of_faithful {G : SmallGroupoid.{u, v}} {M : Type w}
    [Monoid M] [Fintype M] (x₀ : G.Obj) [Fintype (G.Hom x₀ x₀)]
    (Φ : CatFunctor G.toSmallCategory (oneObjCat M)) (hΦ : Faithful Φ) :
    Fintype.card (G.Hom x₀ x₀) ≤ Fintype.card M := by
  rw [← card_vertexGroup G x₀]
  exact Fintype.card_le_of_injective (vertexGroupHom Φ x₀) (vertexGroupHom_injective hΦ x₀)

/-- Induced group homomorphism `VertexGroup G x₀ →* Mˣ` into the group of units of `M`. -/
def vertexGroupUnitsHom {G : SmallGroupoid.{u, v}} {M : Type w} [Monoid M]
    (Φ : CatFunctor G.toSmallCategory (oneObjCat M)) (x₀ : G.Obj) :
    VertexGroup G x₀ →* Mˣ where
  toFun a :=
    { val := Φ.map a.hom
      inv := Φ.map (G.inv a.hom)
      val_inv := (Φ.map_comp _ _).symm.trans
        ((congrArg (fun t => (Φ.map t : M)) (G.comp_inv a.hom)).trans (Φ.map_id x₀))
      inv_val := (Φ.map_comp _ _).symm.trans
        ((congrArg (fun t => (Φ.map t : M)) (G.inv_comp a.hom)).trans (Φ.map_id x₀)) }
  map_one' := Units.ext (Φ.map_id x₀)
  map_mul' a b := Units.ext (Φ.map_comp a.hom b.hom)

theorem vertexGroupUnitsHom_injective {G : SmallGroupoid.{u, v}} {M : Type w} [Monoid M]
    {Φ : CatFunctor G.toSmallCategory (oneObjCat M)} (hΦ : Faithful Φ) (x₀ : G.Obj) :
    Function.Injective (vertexGroupUnitsHom Φ x₀) := by
  intro a b h
  exact VertexGroup.ext (hΦ (congrArg Units.val h))

/-- Sharper Lagrange divisibility bound: `|Aut_G(x₀)|` divides `|Mˣ|` and `|Mˣ| ≤ |M|`. -/
theorem card_vertexGroup_dvd_card_units {G : SmallGroupoid.{u, v}} {M : Type w}
    [Monoid M] [Fintype M] [DecidableEq M] (x₀ : G.Obj) [Fintype (G.Hom x₀ x₀)]
    (Φ : CatFunctor G.toSmallCategory (oneObjCat M)) (hΦ : Faithful Φ) :
    Fintype.card (G.Hom x₀ x₀) ∣ Fintype.card Mˣ ∧ Fintype.card Mˣ ≤ Fintype.card M := by
  let φ := vertexGroupUnitsHom Φ x₀
  have hinj : Function.Injective φ := vertexGroupUnitsHom_injective hΦ x₀
  haveI : Fintype φ.range := Fintype.ofFinite φ.range
  have heq : Fintype.card (VertexGroup G x₀) = Fintype.card φ.range := by
    refine Fintype.card_congr (Equiv.ofBijective (fun a => ⟨φ a, a, rfl⟩) ?_)
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨?_, Fintype.card_le_of_injective Units.val Units.val_injective⟩
  rw [← card_vertexGroup G x₀, heq]
  simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card φ.range

/-- Exact minimum cardinality of a faithful compositional trace monoid for a connected
    finite groupoid with basepoint `x₀`: attained at `|Hom_G(x₀, x₀)|` by `VertexGroup G x₀`. -/
theorem connected_groupoid_min_trace_monoid_card (G : SmallGroupoid.{u, v})
    (hconn : Connected G) (x₀ : G.Obj) [Fintype (G.Hom x₀ x₀)] :
    (∃ (M : Type v) (_ : Monoid M) (_ : Fintype M)
        (Φ : CatFunctor G.toSmallCategory (oneObjCat M)),
      Faithful Φ ∧ Fintype.card M = Fintype.card (G.Hom x₀ x₀)) ∧
    (∀ (M : Type w) [Monoid M] [Fintype M]
        (Φ : CatFunctor G.toSmallCategory (oneObjCat M)),
      Faithful Φ → Fintype.card (G.Hom x₀ x₀) ≤ Fintype.card M) := by
  constructor
  · obtain ⟨Φ, hΦ⟩ := exists_faithful_to_vertexGroup G hconn x₀
    exact ⟨VertexGroup G x₀, inferInstance, inferInstance, Φ, hΦ, card_vertexGroup G x₀⟩
  · intro M _ _ Φ hΦ
    exact card_vertexGroup_le_of_faithful x₀ Φ hΦ

/-- Uniqueness up to monoid isomorphism: every minimum-cardinality faithful trace monoid
    for a connected finite groupoid is isomorphic (as a monoid, hence a group) to `VertexGroup G x₀`. -/
noncomputable def minimal_trace_monoid_equiv_vertexGroup {G : SmallGroupoid.{u, v}}
    {M : Type w} [Monoid M] [Fintype M] (x₀ : G.Obj) [Fintype (G.Hom x₀ x₀)]
    (Φ : CatFunctor G.toSmallCategory (oneObjCat M)) (hΦ : Faithful Φ)
    (hmin : Fintype.card M = Fintype.card (G.Hom x₀ x₀)) :
    VertexGroup G x₀ ≃* M := by
  have hcard : Fintype.card (VertexGroup G x₀) = Fintype.card M :=
    (card_vertexGroup G x₀).trans hmin.symm
  have hbij : Function.Bijective (vertexGroupHom Φ x₀) :=
    (Fintype.bijective_iff_injective_and_card (vertexGroupHom Φ x₀)).mpr
      ⟨vertexGroupHom_injective hΦ x₀, hcard⟩
  exact MulEquiv.ofBijective (vertexGroupHom Φ x₀) hbij

/-- Degenerate case (empty groupoid): the trivial 1-element monoid `PUnit` attains
    the minimum cardinality `1`. -/
theorem empty_groupoid_min_trace_monoid_card (G : SmallGroupoid.{u, v}) [IsEmpty G.Obj] :
    (∃ (Φ : CatFunctor G.toSmallCategory (oneObjCat PUnit)),
      Faithful Φ ∧ Fintype.card PUnit = 1) ∧
    (∀ (M : Type w) [Monoid M] [Fintype M], 1 ≤ Fintype.card M) := by
  refine ⟨⟨{ obj := fun x => isEmptyElim x
             map := fun {x} => isEmptyElim x
             map_id := fun x => isEmptyElim x
             map_comp := fun {x} => isEmptyElim x },
           fun {x _ _ _} _ => (IsEmpty.false x).elim, Fintype.card_punit⟩, ?_⟩
  intro M _ _
  haveI : Nonempty M := ⟨1⟩
  exact Fintype.card_pos

/-! ## Section 7: Countermodels separating connected vs. disconnected groupoids and hom-set vs. total-arrow injectivity -/

/- Indiscrete 2-object groupoid `I₂` (2 objects, 4 total arrows, trivial vertex group):
    admits a faithful functor into the 1-element monoid `PUnit`, yet admits NO
    total-arrow-injective functor into ANY monoid. -/
namespace IndiscreteGroupoid2

def grp : SmallGroupoid.{0, 0} where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

theorem connected : Connected grp := fun _ _ => ⟨()⟩

def toUnit : CatFunctor grp.toSmallCategory (oneObjCat PUnit) where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toUnit_faithful : Faithful toUnit := fun _ => rfl

theorem no_totalArrowInjective (M : Type w) [Monoid M]
    (G : CatFunctor grp.toSmallCategory (oneObjCat M)) :
    ¬ TotalArrowInjective G :=
  not_totalArrowInjective_of_two_objects G (show (false : Bool) ≠ true by decide)

end IndiscreteGroupoid2

/- Disconnected finite groupoid `B(C₂) ⊔ B(C₃)`:
    maximum vertex-group cardinality is `3`, yet Lagrange's theorem on `Mˣ` forces
    `6 ≤ |M|` for every faithful finite trace monoid `M` (attained by `C₂ × C₃`). -/
namespace DisconnectedGroupoidZ2Z3

structure Cyc2 where
  val : Bool
deriving DecidableEq

instance : Fintype Cyc2 :=
  Fintype.ofEquiv Bool ⟨Cyc2.mk, Cyc2.val, fun _ => rfl, fun _ => rfl⟩

instance : Group Cyc2 where
  mul a b := ⟨xor a.val b.val⟩
  one := ⟨false⟩
  inv a := a
  mul_assoc a b c := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by rcases a with ⟨a⟩; cases a <;> rfl
  mul_one a := by rcases a with ⟨a⟩; cases a <;> rfl
  inv_mul_cancel a := by rcases a with ⟨a⟩; cases a <;> rfl

structure Cyc3 where
  val : Fin 3
deriving DecidableEq

instance : Fintype Cyc3 :=
  Fintype.ofEquiv (Fin 3) ⟨Cyc3.mk, Cyc3.val, fun _ => rfl, fun _ => rfl⟩

private theorem fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) hn)

instance : Group Cyc3 where
  mul a b := ⟨⟨(a.val.val + b.val.val) % 3, Nat.mod_lt _ (by decide)⟩⟩
  one := ⟨⟨0, by decide⟩⟩
  inv a := ⟨⟨(3 - a.val.val) % 3, Nat.mod_lt _ (by decide)⟩⟩
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;> rfl
  one_mul a := by
    rcases a with ⟨a⟩; rcases fin3_cases a with rfl | rfl | rfl <;> rfl
  mul_one a := by
    rcases a with ⟨a⟩; rcases fin3_cases a with rfl | rfl | rfl <;> rfl
  inv_mul_cancel a := by
    rcases a with ⟨a⟩; rcases fin3_cases a with rfl | rfl | rfl <;> rfl

def DiscHom : Bool → Bool → Type
  | false, false => Cyc2
  | true,  true  => Cyc3
  | _,     _     => PEmpty

def grp : SmallGroupoid.{0, 0} where
  Obj := Bool
  Hom := DiscHom
  id := fun x => match x with | false => (1 : Cyc2) | true => (1 : Cyc3)
  comp := fun {x y z} g f =>
    match x, y, z, g, f with
    | false, false, false, g, f => (show Cyc2 from g) * (show Cyc2 from f)
    | true,  true,  true,  g, f => (show Cyc3 from g) * (show Cyc3 from f)
    | false, false, true,  g, _ => PEmpty.elim g
    | false, true,  _,     _, f => PEmpty.elim f
    | true,  false, _,     _, f => PEmpty.elim f
    | true,  true,  false, g, _ => PEmpty.elim g
  id_comp := by
    intro x y f
    cases x <;> cases y
    · exact one_mul (show Cyc2 from f)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact one_mul (show Cyc3 from f)
  comp_id := by
    intro x y f
    cases x <;> cases y
    · exact mul_one (show Cyc2 from f)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact mul_one (show Cyc3 from f)
  comp_assoc := by
    intro w x y z h g f
    cases w <;> cases x <;> cases y <;> cases z <;> first
      | exact mul_assoc (show Cyc2 from h) (show Cyc2 from g) (show Cyc2 from f)
      | exact mul_assoc (show Cyc3 from h) (show Cyc3 from g) (show Cyc3 from f)
      | exact PEmpty.elim (show PEmpty from f)
      | exact PEmpty.elim (show PEmpty from g)
      | exact PEmpty.elim (show PEmpty from h)
  inv := fun {x y} f =>
    match x, y, f with
    | false, false, f => Inv.inv (α := Cyc2) f
    | true,  true,  f => Inv.inv (α := Cyc3) f
    | false, true,  f => PEmpty.elim f
    | true,  false, f => PEmpty.elim f
  inv_comp := by
    intro x y f
    cases x <;> cases y
    · exact inv_mul_cancel (show Cyc2 from f)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact inv_mul_cancel (show Cyc3 from f)
  comp_inv := by
    intro x y f
    cases x <;> cases y
    · exact mul_inv_cancel (show Cyc2 from f)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact mul_inv_cancel (show Cyc3 from f)

instance instFintypeDiscHom (x y : grp.Obj) : Fintype (grp.Hom x y) := by
  cases x <;> cases y <;> dsimp [grp, DiscHom] <;> infer_instance

instance : Fintype (grp.Hom false false) := inferInstanceAs (Fintype Cyc2)
instance : Fintype (grp.Hom true true) := inferInstanceAs (Fintype Cyc3)

theorem card_hom_false : Fintype.card (grp.Hom false false) = 2 := by
  change Fintype.card Cyc2 = 2
  exact (Fintype.card_congr ⟨Cyc2.val, Cyc2.mk, fun _ => rfl, fun _ => rfl⟩).trans Fintype.card_bool

theorem card_hom_true : Fintype.card (grp.Hom true true) = 3 := by
  change Fintype.card Cyc3 = 3
  exact (Fintype.card_congr ⟨Cyc3.val, Cyc3.mk, fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 3)

/-- Without connectedness, `max_x |Aut_G(x)| = 3` is NOT a valid upper bound:
    every faithful finite trace monoid for `B(C₂) ⊔ B(C₃)` has cardinality at least `6`. -/
theorem six_le_card_of_faithful {M : Type w} [Monoid M] [Fintype M] [DecidableEq M]
    (Φ : CatFunctor grp.toSmallCategory (oneObjCat M)) (hΦ : Faithful Φ) :
    6 ≤ Fintype.card M := by
  have h2 := card_vertexGroup_dvd_card_units (x₀ := false) Φ hΦ
  have h3 := card_vertexGroup_dvd_card_units (x₀ := true) Φ hΦ
  rw [card_hom_false] at h2
  rw [card_hom_true] at h3
  rcases h2.1 with ⟨k, hk⟩
  rcases h3.1 with ⟨m, hm⟩
  have hpos : 0 < Fintype.card Mˣ := by
    haveI : Nonempty Mˣ := ⟨1⟩
    exact Fintype.card_pos
  have h6 : 6 ≤ Fintype.card Mˣ := by omega
  exact Nat.le_trans h6 h2.2

/-- Attainment at cardinality `6` via `Cyc2 × Cyc3`. -/
def toProd : CatFunctor grp.toSmallCategory (oneObjCat (Cyc2 × Cyc3)) where
  obj _ := PUnit.unit
  map := fun {x y} f =>
    match x, y, f with
    | false, false, f => (f, 1)
    | true,  true,  f => (1, f)
    | false, true,  f => PEmpty.elim f
    | true,  false, f => PEmpty.elim f
  map_id := by intro x; cases x <;> rfl
  map_comp := by
    intro x y z g f
    cases x <;> cases y <;> cases z <;> first
      | exact PEmpty.elim (show PEmpty from f)
      | exact PEmpty.elim (show PEmpty from g)
      | (show ((show Cyc2 from g) * (show Cyc2 from f), (1 : Cyc3)) =
            ((show Cyc2 from g), (1 : Cyc3)) * ((show Cyc2 from f), (1 : Cyc3))
         exact Prod.ext rfl (mul_one (1 : Cyc3)).symm)
      | (show ((1 : Cyc2), (show Cyc3 from g) * (show Cyc3 from f)) =
            ((1 : Cyc2), (show Cyc3 from g)) * ((1 : Cyc2), (show Cyc3 from f))
         exact Prod.ext (mul_one (1 : Cyc2)).symm rfl)

theorem toProd_faithful : Faithful toProd := by
  intro x y f g h
  cases x <;> cases y
  · exact congrArg Prod.fst h
  · exact PEmpty.elim f
  · exact PEmpty.elim f
  · exact congrArg Prod.snd h

theorem card_prod_eq_six : Fintype.card (Cyc2 × Cyc3) = 6 := by
  rw [Fintype.card_prod]
  have h2 : Fintype.card Cyc2 = 2 := card_hom_false
  have h3 : Fintype.card Cyc3 = 3 := card_hom_true
  rw [h2, h3]

end DisconnectedGroupoidZ2Z3

end CompositionalTrace

#print axioms CompositionalTrace.sliceMap_id
#print axioms CompositionalTrace.sliceMap_comp
#print axioms CompositionalTrace.sliceMap_faithful
#print axioms CompositionalTrace.card_sliceFiber_eq_sum
#print axioms CompositionalTrace.card_sliceFiber_lower_bounds
#print axioms CompositionalTrace.card_sliceFiber_le_mul
#print axioms CompositionalTrace.sum_card_sliceFiber_eq_totalArrow
#print axioms CompositionalTrace.arrowMul0_assoc
#print axioms CompositionalTrace.arrowMul0_no_left_id
#print axioms CompositionalTrace.arrowMul0_no_right_id
#print axioms CompositionalTrace.arrowEmbed_injective
#print axioms CompositionalTrace.arrowEmbed_comp
#print axioms CompositionalTrace.arrowEmbed_ne_one
#print axioms CompositionalTrace.not_totalArrowInjective_of_two_objects
#print axioms CompositionalTrace.totalArrowInjective_iff_faithful_of_subsingleton
#print axioms CompositionalTrace.finite_monoid_dedekind_finite
#print axioms CompositionalTrace.dedekindFinite_of_faithful_to_finite_monoid
#print axioms CompositionalTrace.SplitIdemCat.card_totalArrows
#print axioms CompositionalTrace.SplitIdemCat.no_faithful_to_finite_monoid
#print axioms CompositionalTrace.SplitIdemCat.toEndNat_faithful
#print axioms CompositionalTrace.exists_faithful_finite_monoid_iff_dedekindFinite
#print axioms CompositionalTrace.groupoidTraceFunctor_faithful
#print axioms CompositionalTrace.card_vertexGroup_le_of_faithful
#print axioms CompositionalTrace.card_vertexGroup_dvd_card_units
#print axioms CompositionalTrace.connected_groupoid_min_trace_monoid_card
#print axioms CompositionalTrace.minimal_trace_monoid_equiv_vertexGroup
#print axioms CompositionalTrace.empty_groupoid_min_trace_monoid_card
#print axioms CompositionalTrace.IndiscreteGroupoid2.toUnit_faithful
#print axioms CompositionalTrace.IndiscreteGroupoid2.no_totalArrowInjective
#print axioms CompositionalTrace.DisconnectedGroupoidZ2Z3.six_le_card_of_faithful
#print axioms CompositionalTrace.DisconnectedGroupoidZ2Z3.toProd_faithful
#print axioms CompositionalTrace.DisconnectedGroupoidZ2Z3.card_prod_eq_six