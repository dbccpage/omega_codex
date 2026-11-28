/-!
# Observer Refinement No-Go & Local-Green / Global-Red (LGGR) Witness

Standalone Core Lean `4.33.0` reconstruction (zero imports, zero `Mathlib`,
zero `Std`) from:
- `lean4/WorldLGGRWitness.lean` (lines 1-267) and `lean4/LGGR/WorldLGGRWitness.lean`
- `lean4/WorldObserverDirectedColimitNoGo.lean` (lines 1-635)
- `lean4/LGGR/PrimitiveDifference.lean` (lines 13-757, inlined kernel subset)
- `lean4/Tfqm/WorldObserverFunctoriality.lean` (lines 17-357, inlined subset)

at Git revisions `27f89173efe4a2d98ce0ec48a618f0800595de30` (source scan) and
`a32f21cbe0aaa85cac3c776878ae75093d5aef25` (`origin/main`).

Terms:
- `PrimitiveDifference α β` supplies a difference map `δ`, a zero predicate
  `Zero`, and equivalence laws (`zero_refl`, `zero_symm`, `zero_trans`).
- `ExactLGGRWitness` and `SetoidLGGRWitness` use `Classical.byContradiction`
  only in the dichotomy theorems (`exactPairFactorOrLGGRWitness`,
  `setoidPairFactorOrLGGRWitness`); all constructive theorems use at most
  `{propext, Quot.sound}`.
- `ZeroRefines fine coarse` reverses the quotient map (`reverse_unique_factor`),
  while any `StrictRefinement` blocks a forward quotient factor
  (`StrictRefinement.no_forward_factor`).
- `FiniteObserverChain n steps` bounds strict refinement steps by `n * n`, and
  `Nat` prefix stages exhibit `ghost_unrealized`.

Scope boundary: finite/indexed observer-quotient obstruction and non-attainment
models only; makes no claim of frozen directed colimits, categorical inverse
limits, continuous topology, or physical dynamics.
AuthorityEffect: None.
-/

namespace GR002.ObserverRefinementAndLGGR

universe u v w z

/-! ## Part 1: Inlined `PrimitiveDifference` Kernel Subset -/

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

namespace PrimitiveDifference

variable {α : Type u} {β : Type v} {γ η : Type w}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_refl (P : PrimitiveDifference α β) :
    ∀ x : α, P.ZeroRel x x :=
  P.zero_refl

theorem zeroRel_symm (P : PrimitiveDifference α β) :
    ∀ {x y : α}, P.ZeroRel x y → P.ZeroRel y x :=
  fun {x y} => P.zero_symm x y

theorem zeroRel_trans (P : PrimitiveDifference α β) :
    ∀ {x y z : α}, P.ZeroRel x y → P.ZeroRel y z → P.ZeroRel x z :=
  fun {x y z} => P.zero_trans x y z

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := zeroRel_refl P
  symm := zeroRel_symm P
  trans := zeroRel_trans P

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := zeroRel_equivalence P

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient (zeroSetoid P)

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk (zeroSetoid P) x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (hxy : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound hxy

theorem classOf_eq_iff_zeroRel
    (P : PrimitiveDifference α β) {x y : α} :
    P.classOf x = P.classOf y ↔ P.ZeroRel x y := by
  constructor
  · exact Quotient.exact
  · exact classOf_eq_of_zero P

def boolAllZeroNonconstant : PrimitiveDifference Bool Bool where
  δ := fun x _ => x
  Zero := fun _ => True
  zero_refl := fun _ => True.intro
  zero_symm := fun _ _ _ => True.intro
  zero_trans := fun _ _ _ _ _ => True.intro

def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (fun x y hxy => hcongr x y hxy)

theorem invariantFactor_classOf
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) (x : α) :
    P.invariantFactor φ hcongr (P.classOf x) = φ x :=
  rfl

theorem invariantFactor_unique
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    F = P.invariantFactor φ hcongr := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change F (P.classOf x) = P.invariantFactor φ hcongr (P.classOf x)
  rw [hF x, invariantFactor_classOf P φ hcongr x]

theorem invariantFactor_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    P.InvariantCongruent φ := by
  intro x y hxy
  calc
    φ x = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩

theorem invariantCongruent_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    P.InvariantCongruent (fun x : α => (φ x, ψ x)) ↔
      P.InvariantCongruent φ ∧ P.InvariantCongruent ψ := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact congrArg Prod.fst (h x y hxy)
    · intro x y hxy
      exact congrArg Prod.snd (h x y hxy)
  · intro h x y hxy
    exact Prod.ext (h.1 x y hxy) (h.2 x y hxy)

theorem invariantFactor_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔ P.InvariantCongruent φ ∧ P.InvariantCongruent ψ :=
  (invariantFactor_exists_iff_invariantCongruent
    P (fun x : α => (φ x, ψ x))).trans
    (invariantCongruent_pair_iff P φ ψ)

theorem invariantPair_no_factor_of_right_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hψ : ¬ P.InvariantCongruent ψ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactor_pair_exists_iff P φ ψ).mp h).2

theorem not_invariantCongruent_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ P.InvariantCongruent φ := by
  intro hcongr
  exact hne (hcongr x y hxy)

theorem localGreenGlobalRed_pair_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    (hψ : ¬ P.InvariantCongruent ψ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  constructor
  · exact (invariantFactor_exists_iff_invariantCongruent P φ).mpr hφ
  · exact invariantPair_no_factor_of_right_not_invariant P φ ψ hψ

theorem localGreenGlobalRed_pair_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) :=
  localGreenGlobalRed_pair_obstruction P φ ψ hφ
    (not_invariantCongruent_of_zeroRel_ne P ψ hxy hne)

theorem localGreenGlobalRed_pair_witness_and_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    φ x = φ y ∧
      (φ x, ψ x) ≠ (φ y, ψ y) ∧
      (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  refine ⟨hφ x y hxy, ?_, ?_⟩
  · intro hpair
    exact hne (congrArg Prod.snd hpair)
  · exact localGreenGlobalRed_pair_obstruction_of_witness P φ ψ hφ hxy hne

def InvariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → S.r (φ x) (φ y)

def invariantFactorMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) :
    P.ResidualQuotient → Quotient S :=
  Quotient.lift
    (s := zeroSetoid P)
    (fun x => Quotient.mk S (φ x))
    (fun x y hxy => Quotient.sound (hcongr x y hxy))

theorem invariantFactorMod_classOf
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) (x : α) :
    P.invariantFactorMod φ S hcongr (P.classOf x) =
      Quotient.mk S (φ x) :=
  rfl

theorem invariantFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (F : P.ResidualQuotient → Quotient S)
    (hF : ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) :
    P.InvariantCongruentMod φ S := by
  intro x y hxy
  apply Quotient.exact
  calc
    Quotient.mk S (φ x) = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by rw [classOf_eq_of_zero P hxy]
    _ = Quotient.mk S (φ y) := hF y

theorem invariantFactorMod_exists_iff_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x))
      ↔ P.InvariantCongruentMod φ S := by
  constructor
  · intro ⟨F, hF⟩
    exact invariantFactorMod_requires_congruence P φ S F hF
  · intro hcongr
    exact ⟨P.invariantFactorMod φ S hcongr,
      invariantFactorMod_classOf P φ S hcongr⟩

def productSetoid (S : Setoid γ) (T : Setoid η) : Setoid (γ × η) where
  r p q := S.r p.1 q.1 ∧ T.r p.2 q.2
  iseqv := by
    constructor
    · intro p
      exact ⟨S.refl p.1, T.refl p.2⟩
    · intro p q hpq
      exact ⟨S.symm hpq.1, T.symm hpq.2⟩
    · intro p q r hpq hqr
      exact ⟨S.trans hpq.1 hqr.1, T.trans hpq.2 hqr.2⟩

theorem invariantCongruentMod_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    P.InvariantCongruentMod (fun x : α => (φ x, ψ x)) (productSetoid S T)
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact (h x y hxy).1
    · intro x y hxy
      exact (h x y hxy).2
  · intro h x y hxy
    exact ⟨h.1 x y hxy, h.2 x y hxy⟩

theorem invariantFactorMod_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T :=
  (invariantFactorMod_exists_iff_invariantCongruentMod
    P (fun x : α => (φ x, ψ x)) (productSetoid S T)).trans
    (invariantCongruentMod_pair_iff P φ ψ S T)

theorem invariantPairMod_no_factor_of_right_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).2

theorem localGreenGlobalRed_pair_mod_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  constructor
  · exact (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hφ
  · exact invariantPairMod_no_factor_of_right_not_invariantCongruentMod
      P φ ψ S T hψ

theorem localGreenGlobalRed_pair_mod_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ T.r (ψ x) (ψ y)) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) :=
  localGreenGlobalRed_pair_mod_obstruction P φ ψ S T hφ
    (fun hψ => hne (hψ x y hxy))

end PrimitiveDifference

/-! ## Part 2: Inlined `ObserverSystem` & Functoriality Kernel Subset -/

structure ObserverSystem where
  State : Type u
  difference : PrimitiveDifference State Bool

namespace ObserverSystem

abbrev Residual (S : ObserverSystem.{u}) : Type u :=
  S.difference.ResidualQuotient

abbrev classOf (S : ObserverSystem.{u}) (x : S.State) : S.Residual :=
  S.difference.classOf x

abbrev ZeroRel (S : ObserverSystem.{u}) (x y : S.State) : Prop :=
  S.difference.ZeroRel x y

end ObserverSystem

def PreservesZeroRel
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (toFun : S.State → T.State) : Prop :=
  ∀ x y : S.State, S.ZeroRel x y → T.ZeroRel (toFun x) (toFun y)

structure SysMorph (S : ObserverSystem.{u}) (T : ObserverSystem.{v}) where
  toFun : S.State → T.State
  preservesZeroRel : PreservesZeroRel toFun

namespace SysMorph

def identity (S : ObserverSystem.{u}) : SysMorph S S where
  toFun := id
  preservesZeroRel := fun _ _ hxy => hxy

def compose
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {U : ObserverSystem.{w}}
    (g : SysMorph T U) (f : SysMorph S T) : SysMorph S U where
  toFun := g.toFun ∘ f.toFun
  preservesZeroRel := fun x y hxy =>
    g.preservesZeroRel (f.toFun x) (f.toFun y) (f.preservesZeroRel x y hxy)

@[ext]
theorem ext
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {f g : SysMorph S T} (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk f hf =>
      cases g with
      | mk g hg =>
          dsimp at h
          subst g
          rfl

theorem identity_comp
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (f : SysMorph S T) : compose (identity T) f = f := by
  apply ext
  rfl

theorem comp_identity
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (f : SysMorph S T) : compose f (identity S) = f := by
  apply ext
  rfl

theorem comp_assoc
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {U : ObserverSystem.{w}} {V : ObserverSystem.{z}}
    (h : SysMorph U V) (g : SysMorph T U) (f : SysMorph S T) :
    compose h (compose g f) = compose (compose h g) f := by
  apply ext
  rfl

end SysMorph

def quotientMap
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (f : SysMorph S T) : S.Residual → T.Residual :=
  S.difference.invariantFactorMod
    f.toFun T.difference.zeroSetoid f.preservesZeroRel

theorem quotientMap_classOf
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (f : SysMorph S T) (x : S.State) :
    quotientMap f (S.classOf x) = T.classOf (f.toFun x) :=
  S.difference.invariantFactorMod_classOf
    f.toFun T.difference.zeroSetoid f.preservesZeroRel x

theorem preserves_iff_exists_quotient_factor
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (toFun : S.State → T.State) :
    PreservesZeroRel toFun ↔
      ∃ factor : S.Residual → T.Residual,
        ∀ x : S.State, factor (S.classOf x) = T.classOf (toFun x) := by
  change S.difference.InvariantCongruentMod toFun T.difference.zeroSetoid ↔ _
  exact
    (S.difference.invariantFactorMod_exists_iff_invariantCongruentMod
      toFun T.difference.zeroSetoid).symm

theorem quotient_factor_unique
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (toFun : S.State → T.State) (hpres : PreservesZeroRel toFun)
    (factor : S.Residual → T.Residual)
    (hfactor : ∀ x : S.State,
      factor (S.classOf x) = T.classOf (toFun x)) :
    factor = quotientMap ⟨toFun, hpres⟩ := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change factor (S.classOf x) =
    quotientMap ⟨toFun, hpres⟩ (S.classOf x)
  rw [hfactor x, quotientMap_classOf]

def UniqueQuotientFactor
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (toFun : S.State → T.State) : Prop :=
  ∃ factor : S.Residual → T.Residual,
    (∀ x : S.State, factor (S.classOf x) = T.classOf (toFun x)) ∧
    ∀ other : S.Residual → T.Residual,
      (∀ x : S.State, other (S.classOf x) = T.classOf (toFun x)) →
      other = factor

theorem preserves_iff_existsUnique_quotient_factor
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    (toFun : S.State → T.State) :
    PreservesZeroRel toFun ↔ UniqueQuotientFactor toFun := by
  constructor
  · intro hpres
    refine ⟨quotientMap ⟨toFun, hpres⟩,
      quotientMap_classOf ⟨toFun, hpres⟩, ?_⟩
    intro factor hfactor
    exact quotient_factor_unique toFun hpres factor hfactor
  · rintro ⟨factor, hfactor, _⟩
    exact (preserves_iff_exists_quotient_factor toFun).mpr
      ⟨factor, hfactor⟩

theorem quotientMap_identity (S : ObserverSystem.{u}) :
    quotientMap (SysMorph.identity S) = id := by
  funext q
  refine Quotient.inductionOn q ?_
  intro _
  rfl

theorem quotientMap_compose
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {U : ObserverSystem.{w}}
    (g : SysMorph T U) (f : SysMorph S T) :
    quotientMap (SysMorph.compose g f) = quotientMap g ∘ quotientMap f := by
  funext q
  refine Quotient.inductionOn q ?_
  intro _
  rfl

structure RawMapCandidate (S : ObserverSystem.{u}) (T : ObserverSystem.{v}) where
  toFun : S.State → T.State

structure DescentFailure
    (S : ObserverSystem.{u}) (T : ObserverSystem.{v})
    (toFun : S.State → T.State) where
  left : S.State
  right : S.State
  sourceZero : S.ZeroRel left right
  targetNonzero : ¬ T.ZeroRel (toFun left) (toFun right)

namespace DescentFailure

theorem not_preserves
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {toFun : S.State → T.State} (witness : DescentFailure S T toFun) :
    ¬ PreservesZeroRel toFun := by
  intro hpres
  exact witness.targetNonzero
    (hpres witness.left witness.right witness.sourceZero)

theorem no_quotient_factor
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {toFun : S.State → T.State} (witness : DescentFailure S T toFun) :
    ¬ (∃ factor : S.Residual → T.Residual,
      ∀ x : S.State, factor (S.classOf x) = T.classOf (toFun x)) := by
  intro hfactor
  exact witness.not_preserves
    ((preserves_iff_exists_quotient_factor toFun).mpr hfactor)

theorem source_points_distinct
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {toFun : S.State → T.State} (witness : DescentFailure S T toFun) :
    witness.left ≠ witness.right := by
  intro h
  apply witness.targetNonzero
  rw [h]
  exact T.difference.zeroRel_refl _

theorem target_images_distinct
    {S : ObserverSystem.{u}} {T : ObserverSystem.{v}}
    {toFun : S.State → T.State} (witness : DescentFailure S T toFun) :
    toFun witness.left ≠ toFun witness.right := by
  intro h
  apply witness.targetNonzero
  rw [h]
  exact T.difference.zeroRel_refl _

end DescentFailure

def observerDifference {X : Type u} (observe : X → Bool) :
    PrimitiveDifference X Bool where
  δ x y := if observe x = observe y then false else true
  Zero b := b = false
  zero_refl x := by simp
  zero_symm x y h := by
    by_cases hxy : observe x = observe y
    · simp [hxy.symm]
    · simp [hxy] at h
  zero_trans x y z hxy hyz := by
    by_cases h₁ : observe x = observe y
    · by_cases h₂ : observe y = observe z
      · have h₃ : observe x = observe z := h₁.trans h₂
        simp [h₃]
      · simp [h₂] at hyz
    · simp [h₁] at hxy

theorem observerDifference_zeroRel_iff
    {X : Type u} (observe : X → Bool) (x y : X) :
    (observerDifference observe).ZeroRel x y ↔ observe x = observe y := by
  change (if observe x = observe y then false else true) = false ↔
    observe x = observe y
  by_cases h : observe x = observe y <;> simp [h]

def fin2ConstantObserve (_ : Fin 2) : Bool := false

def fin2SeparatingObserve (x : Fin 2) : Bool :=
  if x = 0 then false else true

def fin2ConstantSystem : ObserverSystem where
  State := Fin 2
  difference := observerDifference fin2ConstantObserve

def fin2SeparatingSystem : ObserverSystem where
  State := Fin 2
  difference := observerDifference fin2SeparatingObserve

def fin2IdentityCandidate : RawMapCandidate fin2ConstantSystem fin2SeparatingSystem where
  toFun := id

theorem fin2_source_zero :
    fin2ConstantSystem.ZeroRel (0 : Fin 2) (1 : Fin 2) := by
  rw [show fin2ConstantSystem.ZeroRel (0 : Fin 2) (1 : Fin 2) =
    (observerDifference fin2ConstantObserve).ZeroRel 0 1 by rfl]
  rw [observerDifference_zeroRel_iff]
  rfl

theorem fin2_target_nonzero :
    ¬ fin2SeparatingSystem.ZeroRel (0 : Fin 2) (1 : Fin 2) := by
  rw [show fin2SeparatingSystem.ZeroRel (0 : Fin 2) (1 : Fin 2) =
    (observerDifference fin2SeparatingObserve).ZeroRel 0 1 by rfl]
  rw [observerDifference_zeroRel_iff]
  decide

def fin2IdentityFailure :
    DescentFailure fin2ConstantSystem fin2SeparatingSystem
      fin2IdentityCandidate.toFun where
  left := (0 : Fin 2)
  right := (1 : Fin 2)
  sourceZero := fin2_source_zero
  targetNonzero := fin2_target_nonzero

theorem fin2_identity_not_preserving :
    ¬ PreservesZeroRel fin2IdentityCandidate.toFun :=
  fin2IdentityFailure.not_preserves

theorem fin2_identity_not_a_sysMorph :
    ¬ (∃ f : SysMorph fin2ConstantSystem fin2SeparatingSystem,
      f.toFun = fin2IdentityCandidate.toFun) := by
  rintro ⟨f, hfun⟩
  apply fin2_identity_not_preserving
  simpa [hfun] using f.preservesZeroRel

theorem fin2_identity_no_quotient_factor :
    ¬ (∃ factor : fin2ConstantSystem.Residual → fin2SeparatingSystem.Residual,
      ∀ x : fin2ConstantSystem.State,
        factor (fin2ConstantSystem.classOf x) =
          fin2SeparatingSystem.classOf (fin2IdentityCandidate.toFun x)) :=
  fin2IdentityFailure.no_quotient_factor

theorem fin2_failure_coordinatewise_minimal :
    fin2IdentityFailure.left ≠ fin2IdentityFailure.right ∧
      fin2IdentityCandidate.toFun fin2IdentityFailure.left ≠
        fin2IdentityCandidate.toFun fin2IdentityFailure.right :=
  ⟨fin2IdentityFailure.source_points_distinct,
    fin2IdentityFailure.target_images_distinct⟩

/-! ## Part 3: LGGR Witness & Dichotomy (from `lean4/WorldLGGRWitness.lean`) -/

class ExactLGGRWitness
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η) where
  left : α
  right : α
  sourceZeroRelated : P.ZeroRel left right
  localCongruent : P.InvariantCongruent diagnostic
  globalSeparated : global left ≠ global right

structure ExactLGGRResult
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η) where
  left : α
  right : α
  sourceZeroRelated : P.ZeroRel left right
  localEqual : diagnostic left = diagnostic right
  globalUnequal : global left ≠ global right
  pairUnequal :
    (diagnostic left, global left) ≠ (diagnostic right, global right)
  localFactor :
    ∃ F : P.ResidualQuotient → γ,
      ∀ x : α, F (P.classOf x) = diagnostic x
  pairDoesNotFactor :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
      ∀ x : α, F (P.classOf x) = (diagnostic x, global x))

def exactLGGRFromInstance
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η)
    [witness : ExactLGGRWitness P diagnostic global] :
    ExactLGGRResult P diagnostic global := by
  have obstruction :=
    PrimitiveDifference.localGreenGlobalRed_pair_witness_and_obstruction
      P diagnostic global witness.localCongruent witness.sourceZeroRelated
        witness.globalSeparated
  exact
    { left := witness.left
      right := witness.right
      sourceZeroRelated := witness.sourceZeroRelated
      localEqual := obstruction.1
      globalUnequal := witness.globalSeparated
      pairUnequal := obstruction.2.1
      localFactor := obstruction.2.2.1
      pairDoesNotFactor := obstruction.2.2.2 }

theorem exactPairFactorOrLGGRWitness
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η)
    (diagnosticCongruent : P.InvariantCongruent diagnostic) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (diagnostic x, global x)) ∨
      ∃ left right : α,
        P.ZeroRel left right ∧
          diagnostic left = diagnostic right ∧
          global left ≠ global right := by
  classical
  by_cases globalCongruent : P.InvariantCongruent global
  · left
    exact (PrimitiveDifference.invariantFactor_pair_exists_iff
      P diagnostic global).2 ⟨diagnosticCongruent, globalCongruent⟩
  · right
    apply Classical.byContradiction
    intro noWitness
    apply globalCongruent
    intro left right sourceZeroRelated
    apply Classical.byContradiction
    intro globalSeparated
    exact noWitness
      ⟨left, right, sourceZeroRelated,
        diagnosticCongruent left right sourceZeroRelated,
        globalSeparated⟩

class SetoidLGGRWitness
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η)
    (S : Setoid γ) (T : Setoid η) where
  left : α
  right : α
  sourceZeroRelated : P.ZeroRel left right
  localCongruent : P.InvariantCongruentMod diagnostic S
  globalSeparated : ¬ T.r (global left) (global right)

structure SetoidLGGRResult
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η)
    (S : Setoid γ) (T : Setoid η) where
  left : α
  right : α
  sourceZeroRelated : P.ZeroRel left right
  localRelated : S.r (diagnostic left) (diagnostic right)
  globalNotRelated : ¬ T.r (global left) (global right)
  localFactor :
    ∃ F : P.ResidualQuotient → Quotient S,
      ∀ x : α, F (P.classOf x) = Quotient.mk S (diagnostic x)
  pairDoesNotFactor :
    ¬ (∃ F : P.ResidualQuotient →
          Quotient (PrimitiveDifference.productSetoid S T),
      ∀ x : α,
        F (P.classOf x) =
          Quotient.mk (PrimitiveDifference.productSetoid S T)
            (diagnostic x, global x))

def setoidLGGRFromInstance
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η)
    (S : Setoid γ) (T : Setoid η)
    [witness : SetoidLGGRWitness P diagnostic global S T] :
    SetoidLGGRResult P diagnostic global S T := by
  have obstruction :=
    PrimitiveDifference.localGreenGlobalRed_pair_mod_obstruction_of_witness
      P diagnostic global S T witness.localCongruent witness.sourceZeroRelated
        witness.globalSeparated
  exact
    { left := witness.left
      right := witness.right
      sourceZeroRelated := witness.sourceZeroRelated
      localRelated :=
        witness.localCongruent witness.left witness.right
          witness.sourceZeroRelated
      globalNotRelated := witness.globalSeparated
      localFactor := obstruction.1
      pairDoesNotFactor := obstruction.2 }

theorem setoidPairFactorOrLGGRWitness
    {α : Type u} {β : Type v} {γ η : Type w}
    (P : PrimitiveDifference α β) (diagnostic : α → γ) (global : α → η)
    (S : Setoid γ) (T : Setoid η)
    (diagnosticCongruent : P.InvariantCongruentMod diagnostic S) :
    (∃ F : P.ResidualQuotient →
          Quotient (PrimitiveDifference.productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (PrimitiveDifference.productSetoid S T)
              (diagnostic x, global x)) ∨
      ∃ left right : α,
        P.ZeroRel left right ∧
          S.r (diagnostic left) (diagnostic right) ∧
          ¬ T.r (global left) (global right) := by
  classical
  by_cases globalCongruent : P.InvariantCongruentMod global T
  · left
    exact (PrimitiveDifference.invariantFactorMod_pair_exists_iff
      P diagnostic global S T).2 ⟨diagnosticCongruent, globalCongruent⟩
  · right
    apply Classical.byContradiction
    intro noWitness
    apply globalCongruent
    intro left right sourceZeroRelated
    apply Classical.byContradiction
    intro globalSeparated
    exact noWitness
      ⟨left, right, sourceZeroRelated,
        diagnosticCongruent left right sourceZeroRelated,
        globalSeparated⟩

def equalitySetoid (α : Type u) : Setoid α where
  r := Eq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

def boolLocal (_input : Bool) : Bool := false

def boolGlobal (input : Bool) : Bool := input

instance boolExactLGGRWitness :
    ExactLGGRWitness
      PrimitiveDifference.boolAllZeroNonconstant boolLocal boolGlobal where
  left := true
  right := false
  sourceZeroRelated := True.intro
  localCongruent := fun _ _ _ => rfl
  globalSeparated := by decide

def boolExactLGGRRegression :
    ExactLGGRResult
      PrimitiveDifference.boolAllZeroNonconstant boolLocal boolGlobal :=
  exactLGGRFromInstance _ _ _

instance boolSetoidLGGRWitness :
    SetoidLGGRWitness
      PrimitiveDifference.boolAllZeroNonconstant boolLocal boolGlobal
      (equalitySetoid Bool) (equalitySetoid Bool) where
  left := true
  right := false
  sourceZeroRelated := True.intro
  localCongruent := fun _ _ _ => rfl
  globalSeparated := by
    change true ≠ false
    decide

def boolSetoidLGGRRegression :
    SetoidLGGRResult
      PrimitiveDifference.boolAllZeroNonconstant boolLocal boolGlobal
      (equalitySetoid Bool) (equalitySetoid Bool) :=
  setoidLGGRFromInstance _ _ _ _ _

/-! ## Part 4: Observer Refinement, `n^2` Budget & `Nat` Prefix Non-Attainment -/

def asSystem {X : Type u} (P : PrimitiveDifference X Bool) :
    ObserverSystem where
  State := X
  difference := P

def ZeroRefines {X : Type u}
    (fine coarse : PrimitiveDifference X Bool) : Prop :=
  ∀ x y : X, fine.ZeroRel x y → coarse.ZeroRel x y

def SameZeroRelation {X : Type u}
    (left right : PrimitiveDifference X Bool) : Prop :=
  ∀ x y : X, left.ZeroRel x y ↔ right.ZeroRel x y

namespace ZeroRefines

theorem refl {X : Type u} (P : PrimitiveDifference X Bool) :
    ZeroRefines P P :=
  fun _ _ hxy => hxy

theorem trans {X : Type u}
    {fine middle coarse : PrimitiveDifference X Bool}
    (hfm : ZeroRefines fine middle) (hmc : ZeroRefines middle coarse) :
    ZeroRefines fine coarse :=
  fun x y hxy => hmc x y (hfm x y hxy)

end ZeroRefines

def reverseIdentityMorphism {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (href : ZeroRefines fine coarse) :
    SysMorph (asSystem fine) (asSystem coarse) where
  toFun := id
  preservesZeroRel := fun x y hxy => href x y hxy

theorem reverseIdentityMorphism_refl {X : Type u}
    (P : PrimitiveDifference X Bool) :
    reverseIdentityMorphism (ZeroRefines.refl P) =
      SysMorph.identity (asSystem P) := by
  apply SysMorph.ext
  rfl

theorem reverseIdentityMorphism_trans {X : Type u}
    {fine middle coarse : PrimitiveDifference X Bool}
    (hfm : ZeroRefines fine middle) (hmc : ZeroRefines middle coarse) :
    reverseIdentityMorphism (ZeroRefines.trans hfm hmc) =
      SysMorph.compose (reverseIdentityMorphism hmc)
        (reverseIdentityMorphism hfm) := by
  apply SysMorph.ext
  rfl

theorem reverse_unique_factor {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (href : ZeroRefines fine coarse) :
    UniqueQuotientFactor
      (S := asSystem fine) (T := asSystem coarse) id := by
  apply (preserves_iff_existsUnique_quotient_factor
    (S := asSystem fine) (T := asSystem coarse) id).mp
  intro x y hxy
  exact href x y hxy

theorem reverse_quotient_map_classOf {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (href : ZeroRefines fine coarse) (x : X) :
    quotientMap (reverseIdentityMorphism href)
        ((asSystem fine).classOf x) =
      (asSystem coarse).classOf x :=
  quotientMap_classOf (reverseIdentityMorphism href) x

theorem reverse_quotient_map_identity {X : Type u}
    (P : PrimitiveDifference X Bool) :
    quotientMap (reverseIdentityMorphism (ZeroRefines.refl P)) = id := by
  rw [reverseIdentityMorphism_refl]
  exact quotientMap_identity (asSystem P)

theorem reverse_quotient_map_compose {X : Type u}
    {fine middle coarse : PrimitiveDifference X Bool}
    (hfm : ZeroRefines fine middle) (hmc : ZeroRefines middle coarse) :
    quotientMap (reverseIdentityMorphism (ZeroRefines.trans hfm hmc)) =
      quotientMap (reverseIdentityMorphism hmc) ∘
        quotientMap (reverseIdentityMorphism hfm) := by
  rw [reverseIdentityMorphism_trans]
  exact quotientMap_compose (reverseIdentityMorphism hmc)
    (reverseIdentityMorphism hfm)

theorem forward_factor_iff_same {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (href : ZeroRefines fine coarse) :
    (∃ factor : (asSystem coarse).Residual → (asSystem fine).Residual,
        ∀ x : X,
          factor ((asSystem coarse).classOf x) =
            (asSystem fine).classOf x) ↔
      SameZeroRelation fine coarse := by
  constructor
  · intro hfactor
    have hfactor' :
        ∃ factor : (asSystem coarse).Residual → (asSystem fine).Residual,
          ∀ x : (asSystem coarse).State,
            factor ((asSystem coarse).classOf x) =
              (asSystem fine).classOf (id x) :=
      hfactor
    have hpres := (preserves_iff_exists_quotient_factor
      (S := asSystem coarse) (T := asSystem fine) id).mpr hfactor'
    intro x y
    exact ⟨href x y, hpres x y⟩
  · intro hsame
    have hpres : PreservesZeroRel
        (S := asSystem coarse) (T := asSystem fine) id :=
      fun x y hcoarse => (hsame x y).mpr hcoarse
    exact (preserves_iff_exists_quotient_factor
      (S := asSystem coarse) (T := asSystem fine) id).mp hpres

theorem forward_unique_factor_iff_same {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (href : ZeroRefines fine coarse) :
    UniqueQuotientFactor
        (S := asSystem coarse) (T := asSystem fine) id ↔
      SameZeroRelation fine coarse := by
  constructor
  · intro hfactor
    have hpres :=
      (preserves_iff_existsUnique_quotient_factor
        (S := asSystem coarse) (T := asSystem fine) id).mpr hfactor
    intro x y
    exact ⟨href x y, hpres x y⟩
  · intro hsame
    apply (preserves_iff_existsUnique_quotient_factor
      (S := asSystem coarse) (T := asSystem fine) id).mp
    intro x y hcoarse
    exact (hsame x y).mpr hcoarse

structure StrictRefinement {X : Type u}
    (fine coarse : PrimitiveDifference X Bool) where
  refines : ZeroRefines fine coarse
  left : X
  right : X
  coarseZero : coarse.ZeroRel left right
  fineNonzero : ¬fine.ZeroRel left right

namespace StrictRefinement

theorem no_forward_unique_factor {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (witness : StrictRefinement fine coarse) :
    ¬UniqueQuotientFactor
      (S := asSystem coarse) (T := asSystem fine) id := by
  intro hfactor
  have hsame :=
    (forward_unique_factor_iff_same witness.refines).mp hfactor
  exact witness.fineNonzero
    ((hsame witness.left witness.right).mpr witness.coarseZero)

theorem no_forward_factor {X : Type u}
    {fine coarse : PrimitiveDifference X Bool}
    (witness : StrictRefinement fine coarse) :
    ¬(∃ factor : (asSystem coarse).Residual → (asSystem fine).Residual,
      ∀ x : X,
        factor ((asSystem coarse).classOf x) =
          (asSystem fine).classOf x) := by
  intro hfactor
  have hpres := (preserves_iff_exists_quotient_factor
    (S := asSystem coarse) (T := asSystem fine) id).mpr hfactor
  exact witness.fineNonzero
    (hpres witness.left witness.right witness.coarseZero)

theorem impossible_of_subsingleton {X : Type u} [Subsingleton X]
    {fine coarse : PrimitiveDifference X Bool} :
    ¬Nonempty (StrictRefinement fine coarse) := by
  rintro ⟨witness⟩
  have hxy : witness.left = witness.right := Subsingleton.elim _ _
  apply witness.fineNonzero
  rw [hxy]
  exact fine.zeroRel_refl _

end StrictRefinement

def fin2StrictRefinement :
    StrictRefinement (observerDifference fin2SeparatingObserve)
      (observerDifference fin2ConstantObserve) where
  refines := by
    intro x y _
    rw [observerDifference_zeroRel_iff]
    rfl
  left := (0 : Fin 2)
  right := (1 : Fin 2)
  coarseZero := fin2_source_zero
  fineNonzero := fin2_target_nonzero

theorem fin2_witness_points_distinct :
    fin2StrictRefinement.left ≠ fin2StrictRefinement.right := by
  decide

theorem fin2_coordinatewise_minimal :
    fin2IdentityFailure.left ≠ fin2IdentityFailure.right ∧
      fin2IdentityCandidate.toFun fin2IdentityFailure.left ≠
        fin2IdentityCandidate.toFun fin2IdentityFailure.right :=
  fin2_failure_coordinatewise_minimal

theorem fin2_no_forward_unique_factor :
    ¬UniqueQuotientFactor
      (S := asSystem (observerDifference fin2ConstantObserve))
      (T := asSystem (observerDifference fin2SeparatingObserve)) id :=
  fin2StrictRefinement.no_forward_unique_factor

theorem fin2_no_forward_commuting_factor :
    ¬(∃ factor : fin2ConstantSystem.Residual →
        fin2SeparatingSystem.Residual,
      ∀ x : fin2ConstantSystem.State,
        factor (fin2ConstantSystem.classOf x) =
          fin2SeparatingSystem.classOf (fin2IdentityCandidate.toFun x)) :=
  fin2_identity_no_quotient_factor

/-! ### Finite `n^2` Step Budget (Core Lean 4.33.0 List Induction) -/

def pairGrid {A : Type u} {B : Type v} : List A → List B → List (A × B)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ pairGrid xs ys

theorem pairGrid_length {A : Type u} {B : Type v} (xs : List A) (ys : List B) :
    (pairGrid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairGrid]
  | cons _ xs ih =>
    simp only [pairGrid, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

theorem mem_pairGrid {A : Type u} {B : Type v} {xs : List A} {ys : List B}
    {x : A} {y : B} (hx : x ∈ xs) (hy : y ∈ ys) :
    (x, y) ∈ pairGrid xs ys := by
  induction xs with
  | nil => cases hx
  | cons _ xs ih =>
    simp only [pairGrid, List.mem_append, List.mem_map]
    cases hx with
    | head =>
      left
      exact ⟨y, hy, rfl⟩
    | tail _ hmem =>
      right
      exact ih hmem

def allPairs (n : Nat) : List (Fin n × Fin n) :=
  pairGrid (List.finRange n) (List.finRange n)

theorem allPairs_length (n : Nat) : (allPairs n).length = n * n := by
  unfold allPairs
  rw [pairGrid_length, List.length_finRange]

theorem allPairs_mem (n : Nat) (pair : Fin n × Fin n) :
    pair ∈ allPairs n := by
  rcases pair with ⟨x, y⟩
  exact mem_pairGrid (List.mem_finRange x) (List.mem_finRange y)

theorem list_length_filter_le {A : Type v} (p : A → Bool) :
    ∀ (xs : List A), (xs.filter p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    rw [List.filter_cons, List.length_cons]
    by_cases h : p x = true
    · rw [if_pos h, List.length_cons]
      exact Nat.succ_le_succ (list_length_filter_le p xs)
    · rw [if_neg h]
      exact Nat.le_succ_of_le (list_length_filter_le p xs)

theorem filter_length_le_of_imp
    {A : Type v} (p q : A → Bool) (values : List A)
    (himp : ∀ a, q a = true → p a = true) :
    (values.filter q).length ≤ (values.filter p).length := by
  induction values with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hq : q x = true
    · have hp : p x = true := himp x hq
      rw [if_pos hq, if_pos hp, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ ih
    · rw [if_neg hq]
      by_cases hp : p x = true
      · rw [if_pos hp, List.length_cons]
        exact Nat.le_succ_of_le ih
      · rw [if_neg hp]
        exact ih

theorem filter_length_strict_of_imp_witness
    {A : Type v} (p q : A → Bool) (values : List A)
    (himp : ∀ a, q a = true → p a = true)
    (a : A) (ha : a ∈ values) (hp : p a = true) (hq : q a = false) :
    (values.filter q).length + 1 ≤ (values.filter p).length := by
  induction values with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases ha with
    | head =>
      have hqf : ¬ (q a = true) := by rw [hq]; decide
      rw [if_neg hqf, if_pos hp, List.length_cons]
      exact Nat.succ_le_succ (filter_length_le_of_imp p q xs himp)
    | tail _ hmem =>
      have ih' := ih hmem
      by_cases hqx : q x = true
      · have hpx : p x = true := himp x hqx
        rw [if_pos hqx, if_pos hpx, List.length_cons, List.length_cons]
        exact Nat.succ_le_succ ih'
      · rw [if_neg hqx]
        by_cases hpx : p x = true
        · rw [if_pos hpx, List.length_cons]
          exact Nat.le_succ_of_le ih'
        · rw [if_neg hpx]
          exact ih'

structure FiniteObserverChain (n steps : Nat) where
  stage : Nat → PrimitiveDifference (Fin n) Bool
  decideZero : Nat → Fin n → Fin n → Bool
  decideZero_spec : ∀ j x y,
    decideZero j x y = true ↔ (stage j).ZeroRel x y
  descends : ∀ j, j < steps → ∀ x y,
    (stage (j + 1)).ZeroRel x y → (stage j).ZeroRel x y
  strict : ∀ j, j < steps →
    ∃ x y, (stage j).ZeroRel x y ∧
      ¬(stage (j + 1)).ZeroRel x y

namespace FiniteObserverChain

def relatedPairs {n steps : Nat} (chain : FiniteObserverChain n steps)
    (j : Nat) : List (Fin n × Fin n) :=
  (allPairs n).filter fun pair =>
    chain.decideZero j pair.1 pair.2

def relatedPairCount {n steps : Nat} (chain : FiniteObserverChain n steps)
    (j : Nat) : Nat :=
  (chain.relatedPairs j).length

theorem relatedPairCount_le_sq {n steps : Nat}
    (chain : FiniteObserverChain n steps) (j : Nat) :
    chain.relatedPairCount j ≤ n * n := by
  have h := list_length_filter_le
    (fun pair : Fin n × Fin n =>
      chain.decideZero j pair.1 pair.2)
    (allPairs n)
  rw [allPairs_length] at h
  exact h

theorem relatedPairCount_step {n steps : Nat}
    (chain : FiniteObserverChain n steps)
    {j : Nat} (hj : j < steps) :
    chain.relatedPairCount (j + 1) + 1 ≤
      chain.relatedPairCount j := by
  rcases chain.strict j hj with ⟨x, y, hxy, hnxy⟩
  let p : Fin n × Fin n → Bool :=
    fun pair => chain.decideZero j pair.1 pair.2
  let q : Fin n × Fin n → Bool :=
    fun pair => chain.decideZero (j + 1) pair.1 pair.2
  have himp : ∀ pair, q pair = true → p pair = true := by
    intro pair hp
    apply (chain.decideZero_spec j pair.1 pair.2).2
    exact chain.descends j hj pair.1 pair.2
      ((chain.decideZero_spec (j + 1) pair.1 pair.2).1 hp)
  have hp : p (x, y) = true :=
    (chain.decideZero_spec j x y).2 hxy
  have hq : q (x, y) = false :=
    Bool.eq_false_iff.mpr fun htrue =>
      hnxy ((chain.decideZero_spec (j + 1) x y).1 htrue)
  exact filter_length_strict_of_imp_witness p q (allPairs n) himp
    (x, y) (allPairs_mem n (x, y)) hp hq

theorem strict_nat_budget (count : Nat → Nat) :
    ∀ steps : Nat,
      (∀ j, j < steps → count (j + 1) + 1 ≤ count j) →
      steps + count steps ≤ count 0 := by
  intro steps
  induction steps generalizing count with
  | zero => simp
  | succ steps ih =>
      intro hstep
      have htail : ∀ j, j < steps →
          count ((j + 1) + 1) + 1 ≤ count (j + 1) := by
        intro j hj
        exact hstep (j + 1) (by omega)
      have hih := ih (fun j => count (j + 1)) htail
      have hzero := hstep 0 (by omega)
      omega

theorem strict_refinement_pair_budget {n steps : Nat}
    (chain : FiniteObserverChain n steps) :
    steps + chain.relatedPairCount steps ≤ n * n := by
  have hbudget : steps + chain.relatedPairCount steps ≤
      chain.relatedPairCount 0 :=
    strict_nat_budget chain.relatedPairCount steps fun j hj =>
      chain.relatedPairCount_step hj
  exact Nat.le_trans hbudget (chain.relatedPairCount_le_sq 0)

theorem strict_refinement_steps_le_sq {n steps : Nat}
    (chain : FiniteObserverChain n steps) :
    steps ≤ n * n :=
  Nat.le_trans
    (Nat.le_add_right steps (chain.relatedPairCount steps))
    chain.strict_refinement_pair_budget

end FiniteObserverChain

/-! ### `Nat` Prefix Non-Attainment -/

def codeDifference {X : Type u} {O : Type v} [DecidableEq O]
    (code : X → O) : PrimitiveDifference X Bool where
  δ x y := if code x = code y then false else true
  Zero b := b = false
  zero_refl x := by simp
  zero_symm x y h := by
    by_cases hxy : code x = code y
    · simp [hxy.symm]
    · simp [hxy] at h
  zero_trans x y z hxy hyz := by
    by_cases h₁ : code x = code y
    · by_cases h₂ : code y = code z
      · have h₃ : code x = code z := h₁.trans h₂
        simp [h₃]
      · simp [h₂] at hyz
    · simp [h₁] at hxy

theorem codeDifference_zeroRel_iff
    {X : Type u} {O : Type v} [DecidableEq O]
    (code : X → O) (x y : X) :
    (codeDifference code).ZeroRel x y ↔ code x = code y := by
  change (if code x = code y then false else true) = false ↔
    code x = code y
  by_cases h : code x = code y <;> simp [h]

def stageCode (k x : Nat) : Nat := Nat.min x k

theorem stageCode_realizes_bounded_code {k q : Nat} (hq : q ≤ k) :
    stageCode k q = q :=
  Nat.min_eq_left hq

def PrefixRel (k x y : Nat) : Prop :=
  stageCode k x = stageCode k y

def prefixDifference (k : Nat) : PrimitiveDifference Nat Bool :=
  codeDifference (stageCode k)

theorem prefixDifference_zeroRel_iff (k x y : Nat) :
    (prefixDifference k).ZeroRel x y ↔ PrefixRel k x y :=
  codeDifference_zeroRel_iff (stageCode k) x y

theorem forget_compat (k x : Nat) :
    Nat.min (stageCode (k + 1) x) k = stageCode k x := by
  simp [stageCode, Nat.min_assoc]

theorem prefix_succ_refines (k x y : Nat) :
    PrefixRel (k + 1) x y → PrefixRel k x y := by
  intro h
  have h' := congrArg (fun q => Nat.min q k) h
  simpa [PrefixRel, forget_compat] using h'

theorem prefix_pair_related (k : Nat) :
    PrefixRel k k (k + 1) := by
  simp [PrefixRel, stageCode]

theorem prefix_pair_split_next (k : Nat) :
    ¬PrefixRel (k + 1) k (k + 1) := by
  simp [PrefixRel, stageCode]

def prefixStrictRefinement (k : Nat) :
    StrictRefinement (prefixDifference (k + 1))
      (prefixDifference k) where
  refines := by
    intro x y hxy
    rw [prefixDifference_zeroRel_iff] at hxy ⊢
    exact prefix_succ_refines k x y hxy
  left := k
  right := k + 1
  coarseZero := (prefixDifference_zeroRel_iff k k (k + 1)).2
    (prefix_pair_related k)
  fineNonzero := by
    rw [prefixDifference_zeroRel_iff]
    exact prefix_pair_split_next k

theorem prefix_reverse_unique_factor (k : Nat) :
    UniqueQuotientFactor
      (S := asSystem (prefixDifference (k + 1)))
      (T := asSystem (prefixDifference k)) id :=
  reverse_unique_factor (prefixStrictRefinement k).refines

theorem prefix_no_forward_factor (k : Nat) :
    ¬(∃ factor :
        (asSystem (prefixDifference k)).Residual →
          (asSystem (prefixDifference (k + 1))).Residual,
      ∀ x : Nat,
        factor ((asSystem (prefixDifference k)).classOf x) =
          (asSystem (prefixDifference (k + 1))).classOf x) :=
  (prefixStrictRefinement k).no_forward_factor

def FullPrefixRel (x y : Nat) : Prop :=
  ∀ k, PrefixRel k x y

theorem fullPrefixRel_iff_eq (x y : Nat) :
    FullPrefixRel x y ↔ x = y := by
  constructor
  · intro h
    have hxy := h (x + y + 1)
    have hx : Nat.min x (x + y + 1) = x :=
      Nat.min_eq_left (by omega)
    have hy : Nat.min y (x + y + 1) = y :=
      Nat.min_eq_left (by omega)
    simpa [PrefixRel, stageCode, hx, hy] using hxy
  · intro h
    subst y
    intro k
    rfl

def PrefixFaithful (k : Nat) : Prop :=
  ∀ x y, PrefixRel k x y → x = y

theorem no_finite_prefix_faithful (k : Nat) :
    ¬PrefixFaithful k := by
  intro h
  have heq := h k (k + 1) (prefix_pair_related k)
  omega

structure PrefixThread where
  value : Nat → Nat
  bounded : ∀ k, value k ≤ k
  coherent : ∀ k, Nat.min (value (k + 1)) k = value k

theorem PrefixThread.coordinate_realized (thread : PrefixThread) (k : Nat) :
    ∃ x : Nat, stageCode k x = thread.value k :=
  ⟨thread.value k, stageCode_realizes_bounded_code (thread.bounded k)⟩

def stateThread (x : Nat) : PrefixThread where
  value k := stageCode k x
  bounded k := Nat.min_le_right x k
  coherent k := forget_compat k x

def ghostThread : PrefixThread where
  value k := k
  bounded k := Nat.le_refl k
  coherent k := by
    change Nat.min (k + 1) k = k
    exact Nat.min_eq_right (Nat.le_succ k)

theorem stateThread_injective : Function.Injective stateThread := by
  intro x y hxy
  apply (fullPrefixRel_iff_eq x y).mp
  intro k
  exact congrArg (fun thread => thread.value k) hxy

theorem ghost_not_stateThread (x : Nat) :
    stateThread x ≠ ghostThread := by
  intro h
  have hvalue := congrArg (fun thread => thread.value (x + 1)) h
  change Nat.min x (x + 1) = x + 1 at hvalue
  have hmin : Nat.min x (x + 1) = x :=
    Nat.min_eq_left (by omega)
  rw [hmin] at hvalue
  omega

theorem ghost_unrealized :
    ¬∃ x : Nat, stateThread x = ghostThread := by
  rintro ⟨x, hx⟩
  exact ghost_not_stateThread x hx

/-! ## Part 5: Explicit Unified `ScopeFence` -/

inductive AuthorityEffect where
  | none
  deriving DecidableEq

structure ScopeFence where
  lggrWitnessMechanized : Bool
  relationVarianceMechanized : Bool
  reverseQuotientLawsMechanized : Bool
  finitePairBudgetMechanized : Bool
  natPrefixNonattainmentMechanized : Bool
  genericExactWitnessInstanceProvided : Bool
  arbitraryInfiniteCarrierSearchClaimed : Bool
  frozenDirectedColimitClaimed : Bool
  categoricalInverseLimitClaimed : Bool
  topologyOrPhysicsClaimed : Bool
  authorityEffect : AuthorityEffect
  deriving DecidableEq

def scopeFence : ScopeFence where
  lggrWitnessMechanized := true
  relationVarianceMechanized := true
  reverseQuotientLawsMechanized := true
  finitePairBudgetMechanized := true
  natPrefixNonattainmentMechanized := true
  genericExactWitnessInstanceProvided := false
  arbitraryInfiniteCarrierSearchClaimed := false
  frozenDirectedColimitClaimed := false
  categoricalInverseLimitClaimed := false
  topologyOrPhysicsClaimed := false
  authorityEffect := .none

theorem scopeFence_exact :
    scopeFence =
      { lggrWitnessMechanized := true
        relationVarianceMechanized := true
        reverseQuotientLawsMechanized := true
        finitePairBudgetMechanized := true
        natPrefixNonattainmentMechanized := true
        genericExactWitnessInstanceProvided := false
        arbitraryInfiniteCarrierSearchClaimed := false
        frozenDirectedColimitClaimed := false
        categoricalInverseLimitClaimed := false
        topologyOrPhysicsClaimed := false
        authorityEffect := .none } :=
  rfl

theorem authority_effect_none : scopeFence.authorityEffect = .none :=
  rfl

end GR002.ObserverRefinementAndLGGR
