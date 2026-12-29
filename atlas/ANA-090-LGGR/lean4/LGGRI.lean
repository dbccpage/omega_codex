/-!
# LGGR I · Evaluated path kernels

For a triple of verdicts let L be the AND of its two local bits and G the
global bit. The defect is G − L. NGD counts negative defects, PGD positive
ones, ZDR agreements and EGD all disagreements. Counts include repetitions
and are defined even for the empty list. A rate needs a positive denominator.

* OmegaCore supplies the quotient construction and integer examples.
* PaperAE004 develops finite list sums, Boolean diagnostics and carrier
  results. The carrier types need not be finite.
* DefectContingency describes four cell counts at fixed margins.
* The last namespace preserves the paper's numbered entry points.

All sums here use integers. No probability model, real differentiation,
external evaluator accuracy or empirical reliability follows from these proofs.
-/

namespace OmegaCore

universe u v w z

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

/-- Alias for a difference whose declared zero relation is an equivalence.
Descent of the difference itself additionally requires congruence. -/
abbrev DifferenceKernel := PrimitiveDifference

namespace PrimitiveDifference

variable {α : Type u} {β : Type v} {γ η : Type w} {κ : Type z}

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

def DeltaCongruent (P : PrimitiveDifference α β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    P.δ x y = P.δ x' y'

def deltaFactor
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent) :
    P.ResidualQuotient → P.ResidualQuotient → β :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => P.δ x y)
    (by
      intro x y x' y' hx hy
      exact hcongr x x' y y' hx hy)

theorem deltaFactor_classOf_classOf
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (x y : α) :
    P.deltaFactor hcongr (P.classOf x) (P.classOf y) = P.δ x y := by
  rfl

theorem deltaFactor_requires_congruence
    (P : PrimitiveDifference α β)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    P.DeltaCongruent := by
  intro x x' y y' hx hy
  calc
    P.δ x y = F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = P.δ x' y' := hF x' y'

theorem deltaFactor_exists_iff_deltaCongruent
    (P : PrimitiveDifference α β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y)
      ↔ P.DeltaCongruent := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactor_requires_congruence P F hF
  · intro hcongr
    exact ⟨P.deltaFactor hcongr, deltaFactor_classOf_classOf P hcongr⟩

theorem deltaFactor_unique
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    F = P.deltaFactor hcongr := by
  funext qx qy
  refine Quotient.inductionOn₂ qx qy ?_
  intro x y
  change F (P.classOf x) (P.classOf y) =
    P.deltaFactor hcongr (P.classOf x) (P.classOf y)
  rw [hF x y, deltaFactor_classOf_classOf P hcongr x y]

theorem deltaFactor_no_factor_of_not_deltaCongruent
    (P : PrimitiveDifference α β) (hδ : ¬ P.DeltaCongruent) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  exact hδ ((deltaFactor_exists_iff_deltaCongruent P).mp h)

theorem deltaFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : P.δ x y ≠ P.δ x' y') :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  have hcongr : P.DeltaCongruent :=
    (deltaFactor_exists_iff_deltaCongruent P).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def DeltaCongruentMod (P : PrimitiveDifference α β) (S : Setoid β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    S.r (P.δ x y) (P.δ x' y')

def deltaFactorMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) :
    P.ResidualQuotient → P.ResidualQuotient → Quotient S :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => Quotient.mk S (P.δ x y))
    (by
      intro x y x' y' hx hy
      exact Quotient.sound (hcongr x x' y y' hx hy))

theorem deltaFactorMod_classOf_classOf
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) (x y : α) :
    P.deltaFactorMod S hcongr (P.classOf x) (P.classOf y) =
      Quotient.mk S (P.δ x y) :=
  rfl

theorem deltaFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (S : Setoid β)
    (F : P.ResidualQuotient → P.ResidualQuotient → Quotient S)
    (hF : ∀ x y : α,
      F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) :
    P.DeltaCongruentMod S := by
  intro x x' y y' hx hy
  apply Quotient.exact
  calc
    Quotient.mk S (P.δ x y) =
        F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = Quotient.mk S (P.δ x' y') := hF x' y'

theorem deltaFactorMod_exists_iff_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y))
      ↔ P.DeltaCongruentMod S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactorMod_requires_congruence P S F hF
  · intro hcongr
    exact ⟨P.deltaFactorMod S hcongr,
      deltaFactorMod_classOf_classOf P S hcongr⟩

theorem deltaFactorMod_no_factor_of_not_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hδ : ¬ P.DeltaCongruentMod S) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  exact hδ ((deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h)

theorem deltaFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (S : Setoid β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : ¬ S.r (P.δ x y) (P.δ x' y')) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  have hcongr : P.DeltaCongruentMod S :=
    (deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def quotientMapOfSetoidImp
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b) :
    Quotient S → Quotient T :=
  Quotient.lift
    (fun a => Quotient.mk T a)
    (by
      intro a b hab
      exact Quotient.sound (hST a b hab))

theorem quotientMapOfSetoidImp_mk
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b)
    (a : γ) :
    quotientMapOfSetoidImp S T hST (Quotient.mk S a) = Quotient.mk T a :=
  rfl

theorem deltaCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b)
    (hδ : P.DeltaCongruentMod S) :
    P.DeltaCongruentMod T := by
  intro x x' y y' hxx hyy
  exact hST (P.δ x y) (P.δ x' y') (hδ x x' y y' hxx hyy)

theorem deltaFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) →
      ∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient T,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk T (P.δ x y) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q r => quotientMapOfSetoidImp S T hST (F q r),
      by
        intro x y
        change
          quotientMapOfSetoidImp S T hST
            (F (P.classOf x) (P.classOf y)) = Quotient.mk T (P.δ x y)
        rw [hF x y]
        exact quotientMapOfSetoidImp_mk S T hST (P.δ x y)⟩

def boolAllZeroNonconstant : PrimitiveDifference Bool Bool where
  δ := fun x _ => x
  Zero := fun _ => True
  zero_refl := by
    intro x
    exact True.intro
  zero_symm := by
    intro x y hxy
    exact True.intro
  zero_trans := by
    intro x y z hxy hyz
    exact True.intro

theorem boolAllZeroNonconstant_not_deltaCongruent :
    ¬ boolAllZeroNonconstant.DeltaCongruent := by
  intro hcongr
  have htf : true = false :=
    hcongr true false false false True.intro True.intro
  cases htf

theorem boolAllZeroNonconstant_no_factorization :
    ¬ (∃ F :
          boolAllZeroNonconstant.ResidualQuotient →
          boolAllZeroNonconstant.ResidualQuotient →
          Bool,
        ∀ x y : Bool,
          F (boolAllZeroNonconstant.classOf x)
            (boolAllZeroNonconstant.classOf y) =
          boolAllZeroNonconstant.δ x y) := by
  exact deltaFactor_no_factor_of_not_deltaCongruent
    boolAllZeroNonconstant boolAllZeroNonconstant_not_deltaCongruent

def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (by
      intro x y hxy
      exact hcongr x y hxy)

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
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩

theorem invariantFactor_no_factor_of_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  exact hφ ((invariantFactor_exists_iff_invariantCongruent P φ).mp h)

theorem invariantFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  have hcongr : P.InvariantCongruent φ :=
    (invariantFactor_exists_iff_invariantCongruent P φ).mp h
  exact hne (hcongr x y hxy)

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

theorem invariantFactor_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → γ,
          ∀ x : α, Fφ (P.classOf x) = φ x) ∧
        (∃ Fψ : P.ResidualQuotient → η,
          ∀ x : α, Fψ (P.classOf x) = ψ x) := by
  constructor
  · intro h
    have hinv := (invariantFactor_pair_exists_iff P φ ψ).mp h
    exact
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mpr hinv.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mpr hinv.2⟩
  · intro h
    exact (invariantFactor_pair_exists_iff P φ ψ).mpr
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mp h.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mp h.2⟩

theorem invariantPair_no_factor_of_left_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactor_pair_exists_iff P φ ψ).mp h).1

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
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_obstruction P φ ψ hφ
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

def contextFingerprintPD (κ : Type z) (φ : α → γ) :
    PrimitiveDifference (κ × α) Prop where
  δ := fun x y => φ x.2 = φ y.2
  Zero := fun h => h
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro _ _ h
    exact h.symm
  zero_trans := by
    intro _ _ _ hxy hyz
    exact hxy.trans hyz

def contextLocal (φ : α → γ) (x : κ × α) : γ :=
  φ x.2

def contextGlobal (ψ : α → η) (x : κ × α) : η :=
  ψ x.2

theorem contextFingerprint_invariant (φ : α → γ) :
    (contextFingerprintPD κ φ).InvariantCongruent
      (contextLocal (κ := κ) φ) := by
  intro _ _ h
  exact h

theorem context_witness_zero_related
    (φ : α → γ) {x y : α} (c₀ c₁ : κ) (hφxy : φ x = φ y) :
    (contextFingerprintPD κ φ).ZeroRel (c₀, x) (c₁, y) :=
  hφxy

theorem context_global_differs
    (ψ : α → η) {x y : α} (c₀ c₁ : κ) (hne : ψ x ≠ ψ y) :
    contextGlobal (κ := κ) ψ (c₀, x) ≠
      contextGlobal (κ := κ) ψ (c₁, y) :=
  hne

theorem localGreenGlobalRed_context_obstruction_of_witness
    (φ : α → γ) (ψ : α → η)
    {x y : α} (c₀ c₁ : κ)
    (hφxy : φ x = φ y) (hne : ψ x ≠ ψ y) :
    (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            contextLocal (κ := κ) φ s) ∧
      ¬ (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ × η,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            (contextLocal (κ := κ) φ s, contextGlobal (κ := κ) ψ s)) := by
  exact localGreenGlobalRed_pair_obstruction_of_witness
    (contextFingerprintPD κ φ)
    (contextLocal (κ := κ) φ)
    (contextGlobal (κ := κ) ψ)
    (contextFingerprint_invariant (κ := κ) φ)
    (context_witness_zero_related (κ := κ) φ c₀ c₁ hφxy)
    (context_global_differs (κ := κ) ψ c₀ c₁ hne)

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
    (by
      intro x y hxy
      exact Quotient.sound (hcongr x y hxy))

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
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = Quotient.mk S (φ y) := hF y

theorem invariantFactorMod_exists_iff_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x))
      ↔ P.InvariantCongruentMod φ S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactorMod_requires_congruence P φ S F hF
  · intro hcongr
    exact ⟨P.invariantFactorMod φ S hcongr,
      invariantFactorMod_classOf P φ S hcongr⟩

theorem invariantFactorMod_no_factor_of_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  exact hφ ((invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h)

theorem invariantFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ S.r (φ x) (φ y)) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  have hcongr : P.InvariantCongruentMod φ S :=
    (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b)
    (hφ : P.InvariantCongruentMod φ S) :
    P.InvariantCongruentMod φ T := by
  intro x y hxy
  exact hST (φ x) (φ y) (hφ x y hxy)

theorem invariantFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) →
      ∃ F : P.ResidualQuotient → Quotient T,
        ∀ x : α, F (P.classOf x) = Quotient.mk T (φ x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q => quotientMapOfSetoidImp S T hST (F q),
      by
        intro x
        change
          quotientMapOfSetoidImp S T hST (F (P.classOf x)) =
            Quotient.mk T (φ x)
        rw [hF x]
        exact quotientMapOfSetoidImp_mk S T hST (φ x)⟩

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

theorem invariantFactorMod_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → Quotient S,
          ∀ x : α, Fφ (P.classOf x) = Quotient.mk S (φ x)) ∧
        (∃ Fψ : P.ResidualQuotient → Quotient T,
          ∀ x : α, Fψ (P.classOf x) = Quotient.mk T (ψ x)) := by
  constructor
  · intro h
    have hinv := (invariantFactorMod_pair_exists_iff P φ ψ S T).mp h
    exact
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hinv.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mpr hinv.2⟩
  · intro h
    exact (invariantFactorMod_pair_exists_iff P φ ψ S T).mpr
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mp h.2⟩

theorem invariantPairMod_no_factor_of_left_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).1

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
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_mod_obstruction P φ ψ S T hφ
    (by
      intro hψ
      exact hne (hψ x y hxy))

theorem boolAllZeroNonconstant_classifier_not_invariantCongruent :
    ¬ boolAllZeroNonconstant.InvariantCongruent (fun x : Bool => x) := by
  intro hcongr
  have htf : true = false :=
    hcongr true false True.intro
  cases htf

theorem boolAllZeroNonconstant_no_invariant_factorization :
    ¬ (∃ F : boolAllZeroNonconstant.ResidualQuotient → Bool,
        ∀ x : Bool,
          F (boolAllZeroNonconstant.classOf x) = x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact boolAllZeroNonconstant_classifier_not_invariantCongruent
    (invariantFactor_requires_congruence
      boolAllZeroNonconstant (fun x : Bool => x) F hF)

end PrimitiveDifference

structure QuotientCompatiblePrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  delta_congr : toPrimitiveDifference.DeltaCongruent

structure PointedPrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  zero : α

namespace PointedPrimitiveDifference

variable {α : Type u} {β : Type v}

def zeroClass (P : PointedPrimitiveDifference α β) :
    PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference :=
  PrimitiveDifference.classOf P.toPrimitiveDifference P.zero

def IsZeroClass
    (P : PointedPrimitiveDifference α β)
    (q : PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference) : Prop :=
  q = P.zeroClass

end PointedPrimitiveDifference

/-! ## Integer residual examples

Historical names indicate intended interpretations. The inputs are arbitrary
integers. Nonzero subtraction given unequal inputs establishes no physical
law, statistical test, independence criterion or authority rule. These scalar
functions are separate from the quotient structure above.
-/

/-- Signed increment. No absolute value or norm occurs here. -/
def interferencePrimitiveDifference (w1 w2 delta_int : Int) : Int :=
  (w1 + w2 + delta_int) - (w1 + w2)

@[simp]
theorem interferencePrimitiveDifference_eq (w1 w2 delta_int : Int) :
    interferencePrimitiveDifference w1 w2 delta_int = delta_int := by
  dsimp [interferencePrimitiveDifference]
  omega

theorem interference_nonzero_of_delta_nonzero (w1 w2 delta_int : Int) (h : delta_int ≠ 0) :
    interferencePrimitiveDifference w1 w2 delta_int ≠ 0 := by
  simpa using h

/-- A fixed pair of input weights can have two distinct residuals when
the increment is free. Nonzero residual alone would not prove this. -/
theorem no_diagonal_only_decoder :
    ¬ ∃ f : Int → Int → Int, ∀ x y d, f x y = interferencePrimitiveDifference x y d := by
  rintro ⟨f, h⟩
  have h0 := h 0 0 0
  have h1 := h 0 0 1
  simp only [interferencePrimitiveDifference_eq] at h0 h1
  omega

/-- Cross-multiplied discrepancy at one cell. No division occurs.
Even vanishing at every cell would require additional terms on the input
table to interpret this as probabilistic independence. -/
def productDefectPrimitiveDifference (w_ab marg_a marg_b total : Int) : Int :=
  w_ab * total - marg_a * marg_b

theorem product_defect_nonzero_of_nonfactor (w_ab marg_a marg_b total : Int)
    (h : w_ab * total ≠ marg_a * marg_b) :
    productDefectPrimitiveDifference w_ab marg_a marg_b total ≠ 0 := by
  dsimp [productDefectPrimitiveDifference]
  omega

def contextualityPrimitiveDifference (local_prod global_target : Int) : Int :=
  local_prod - global_target

theorem contextuality_nonzero_of_parity_failure (local_prod global_target : Int)
    (h : local_prod ≠ global_target) :
    contextualityPrimitiveDifference local_prod global_target ≠ 0 := by
  dsimp [contextualityPrimitiveDifference]
  omega

def cptpTraceNormPrimitiveDifference (dist_orig dist_cptp : Int) : Int :=
  dist_orig - dist_cptp

theorem cptp_trace_norm_nonzero_of_residual (dist_orig dist_cptp : Int)
    (h : dist_orig > dist_cptp) :
    cptpTraceNormPrimitiveDifference dist_orig dist_cptp ≠ 0 := by
  dsimp [cptpTraceNormPrimitiveDifference]
  omega

def holonomyCurvaturePrimitiveDifference (flat_hol nonabelian_hol : Int) : Int :=
  flat_hol - nonabelian_hol

theorem holonomy_curvature_nonzero_of_nonabelian (flat_hol nonabelian_hol : Int)
    (h : flat_hol ≠ nonabelian_hol) :
    holonomyCurvaturePrimitiveDifference flat_hol nonabelian_hol ≠ 0 := by
  dsimp [holonomyCurvaturePrimitiveDifference]
  omega

def authorityNonPromotionPrimitiveDifference (derived_score auth_sealed : Int) : Int :=
  derived_score - auth_sealed

theorem authority_non_promotion_nonzero_of_unsealed (derived_score auth_sealed : Int)
    (h : derived_score ≠ auth_sealed) :
    authorityNonPromotionPrimitiveDifference derived_score auth_sealed ≠ 0 := by
  dsimp [authorityNonPromotionPrimitiveDifference]
  omega

/-! ## Gell-Mann--Hartle Decoherence Primitive Difference (QM_043) -/

/-- Gell-Mann--Hartle two-history integer residual. It compares a declared
global integer weight with a local diagonal integer weight; no probability,
positivity, or normalization structure is encoded. -/
def gellMannDecoherencePrimitiveDifference (total_prob diag_sum : Int) : Int :=
  total_prob - diag_sum

/-- The two-history integer presentation makes the decoherence residual exactly
`2 * D12`: the global total differs from the locally visible diagonal sum only
by the off-diagonal interference contribution. -/
theorem gellMannDecoherencePrimitiveDifference_eq_offdiagonal
    (d11 d12 d22 : Int) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) =
      2 * d12 := by
  dsimp [gellMannDecoherencePrimitiveDifference]
  omega

/-- The two-history residual vanishes exactly when the off-diagonal integer
coordinate vanishes. -/
theorem gellMannDecoherencePrimitiveDifference_eq_zero_iff
    (d11 d12 d22 : Int) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) = 0 ↔
      d12 = 0 := by
  constructor
  · intro h
    rw [gellMannDecoherencePrimitiveDifference_eq_offdiagonal] at h
    omega
  · intro h
    rw [gellMannDecoherencePrimitiveDifference_eq_offdiagonal]
    omega

/-- The two-history residual is nonzero exactly when the off-diagonal integer
coordinate is nonzero. -/
theorem gellMannDecoherencePrimitiveDifference_ne_zero_iff
    (d11 d12 d22 : Int) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) ≠ 0 ↔
      d12 ≠ 0 := by
  constructor
  · intro hres hd12
    apply hres
    exact (gellMannDecoherencePrimitiveDifference_eq_zero_iff d11 d12 d22).2 hd12
  · intro hd12 hres
    apply hd12
    exact (gellMannDecoherencePrimitiveDifference_eq_zero_iff d11 d12 d22).1 hres

/-- Generic nonzero residual theorem. When global and local integer weights
differ, their Primitive Difference is nonzero. -/
theorem decoherence_nonzero_of_offdiagonal (total_prob diag_sum : Int)
    (h : total_prob ≠ diag_sum) :
    gellMannDecoherencePrimitiveDifference total_prob diag_sum ≠ 0 := by
  dsimp [gellMannDecoherencePrimitiveDifference]
  omega

/-- A nonzero off-diagonal coordinate makes the two-history integer Primitive
Difference nonzero. -/
theorem decoherence_nonzero_of_offdiagonal_weight
    (d11 d12 d22 : Int) (h : d12 ≠ 0) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) ≠ 0 := by
  dsimp [gellMannDecoherencePrimitiveDifference]
  omega

def thresholdRepairCapacityPrimitiveDifference (physical_defects repair_absorbed : Int) : Int :=
  physical_defects - repair_absorbed

theorem threshold_repair_nonzero_of_unabsorbed (physical_defects repair_absorbed : Int)
    (h : physical_defects > repair_absorbed) :
    thresholdRepairCapacityPrimitiveDifference physical_defects repair_absorbed ≠ 0 := by
  dsimp [thresholdRepairCapacityPrimitiveDifference]
  omega

def classicalLimitPrimitiveDifference (phase_state classical_proj : Int) : Int :=
  phase_state - classical_proj

theorem classical_limit_nonzero_of_unprojected (phase_state classical_proj : Int)
    (h : phase_state ≠ classical_proj) :
    classicalLimitPrimitiveDifference phase_state classical_proj ≠ 0 := by
  dsimp [classicalLimitPrimitiveDifference]
  omega

end OmegaCore

/-! ## A Boolean counterexample and a five-record example

Each local validator may pass while the global evaluator fails.
-/

namespace PaperAE004

def b2i (b : Bool) : Int := if b then 1 else 0

def localProduct (e1 e2 : Bool) : Int := b2i e1 * b2i e2

def deltaEval (e1 e2 eg : Bool) : Int :=
  b2i eg - localProduct e1 e2

theorem local_green_global_red_counterexample :
    deltaEval true true false = -1 := by
  rfl

theorem deltaEval_range (e1 e2 eg : Bool) :
    deltaEval e1 e2 eg = -1 ∨
    deltaEval e1 e2 eg = 0 ∨
    deltaEval e1 e2 eg = 1 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/- The five traces from Paper 020 §1.6:
   (true,true,true), (true,true,false), (true,true,false),
   (true,false,false), (false,true,false). -/
def phoneLocalSum : Int :=
  localProduct true true +
  localProduct true true +
  localProduct true true +
  localProduct true false +
  localProduct false true

def phoneGlobalSum : Int :=
  b2i true +
  b2i false +
  b2i false +
  b2i false +
  b2i false

def phoneDeltaSum : Int :=
  deltaEval true true true +
  deltaEval true true false +
  deltaEval true true false +
  deltaEval true false false +
  deltaEval false true false

def phoneNegativeDefectCount : Nat :=
  (if deltaEval true true true == -1 then 1 else 0) +
  (if deltaEval true true false == -1 then 1 else 0) +
  (if deltaEval true true false == -1 then 1 else 0) +
  (if deltaEval true false false == -1 then 1 else 0) +
  (if deltaEval false true false == -1 then 1 else 0)

theorem phone_local_sum : phoneLocalSum = 3 := by
  rfl

theorem phone_global_sum : phoneGlobalSum = 1 := by
  rfl

theorem phone_delta_sum : phoneDeltaSum = -2 := by
  rfl

theorem phone_identity_global_minus_local :
    phoneGlobalSum - phoneLocalSum = phoneDeltaSum := by
  rfl

theorem phone_negative_defect_count :
    phoneNegativeDefectCount = 2 := by
  decide

end PaperAE004

/-
Paper 020, Tier 1: pointwise defect partition and cancellation witness.

The signed evaluator defect is always one of -1, 0, or +1 for binary
evaluators.  The three defect classes form an exhaustive pointwise partition,
and a zero net residual need not imply every pointwise defect is zero.
-/

namespace PaperAE004

def isNGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == -1
def isPGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 1
def isZDR (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 0

theorem exactly_one_defect_class (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ∧ isPGD e1 e2 eg = false ∧ isZDR e1 e2 eg = false) ∨
    (isNGD e1 e2 eg = false ∧ isPGD e1 e2 eg = true ∧ isZDR e1 e2 eg = false) ∨
    (isNGD e1 e2 eg = false ∧ isPGD e1 e2 eg = false ∧ isZDR e1 e2 eg = true) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem ngd_pgd_zdr_exhaustive (e1 e2 eg : Bool) :
    isNGD e1 e2 eg = true ∨
    isPGD e1 e2 eg = true ∨
    isZDR e1 e2 eg = true := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem ngd_pgd_zdr_pairwise_disjoint (e1 e2 eg : Bool) :
    ¬ (isNGD e1 e2 eg = true ∧ isPGD e1 e2 eg = true) ∧
    ¬ (isNGD e1 e2 eg = true ∧ isZDR e1 e2 eg = true) ∧
    ¬ (isPGD e1 e2 eg = true ∧ isZDR e1 e2 eg = true) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

structure EvalTriple where
  e1 : Bool
  e2 : Bool
  eg : Bool

def isNGDTriple (t : EvalTriple) : Bool := isNGD t.e1 t.e2 t.eg
def isPGDTriple (t : EvalTriple) : Bool := isPGD t.e1 t.e2 t.eg
def isZDRTriple (t : EvalTriple) : Bool := isZDR t.e1 t.e2 t.eg

def classCount (cls : EvalTriple → Bool) : List EvalTriple → Nat
  | [] => 0
  | x :: xs => (if cls x then 1 else 0) + classCount cls xs

theorem defect_class_count_partition (samples : List EvalTriple) :
    classCount isNGDTriple samples +
      classCount isPGDTriple samples +
      classCount isZDRTriple samples =
    samples.length := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      cases x with
      | mk e1 e2 eg =>
          cases e1 <;> cases e2 <;> cases eg <;>
            simp [
              classCount,
              isNGDTriple,
              isPGDTriple,
              isZDRTriple,
              isNGD,
              isPGD,
              isZDR,
              deltaEval,
              localProduct,
              b2i,
              ih,
              Nat.add_assoc,
              Nat.add_comm,
              Nat.add_left_comm
            ]

def cancellationDeltaNeg : Int := deltaEval true true false
def cancellationDeltaPos : Int := deltaEval false false true

theorem cancellation_negative_delta :
    cancellationDeltaNeg = -1 := by
  rfl

theorem cancellation_positive_delta :
    cancellationDeltaPos = 1 := by
  rfl

theorem cancellation_net_zero :
    cancellationDeltaNeg + cancellationDeltaPos = 0 := by
  rfl

theorem cancellation_not_pointwise_zero :
    cancellationDeltaNeg ≠ 0 ∧ cancellationDeltaPos ≠ 0 := by
  decide

end PaperAE004

/-! ## Finite sums over supplied rows

Reindexing works for any list of lists. The factorization step assumes
separate evaluator and weight equalities on the listed pairs. A list
of rows by itself supplies no evidence of an external path bijection.
-/

namespace PaperAE004

structure SegmentPair (Boundary Left Right : Type) where
  boundary : Boundary
  left : Left
  right : Right

def flatten {α : Type} : List (List α) → List α
  | [] => []
  | row :: rows => row ++ flatten rows

def flatKernel {α : Type} (rows : List (List α)) (contribution : α → Int) : Int :=
  ((flatten rows).map contribution).sum

def boundaryKernel {α : Type} (rows : List (List α)) (contribution : α → Int) : Int :=
  (rows.map fun row => (row.map contribution).sum).sum

theorem finite_boundary_sum_reindexing {α : Type}
    (rows : List (List α)) (contribution : α → Int) :
    flatKernel rows contribution = boundaryKernel rows contribution := by
  induction rows with
  | nil =>
      rfl
  | cons row rows ih =>
      calc
        flatKernel (row :: rows) contribution
            = (row.map contribution).sum + flatKernel rows contribution := by
                simp [flatKernel, flatten, List.map_append]
        _ = (row.map contribution).sum + boundaryKernel rows contribution := by
                rw [ih]
        _ = boundaryKernel (row :: rows) contribution := by
                rfl

theorem list_sum_map_congr_mem {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      have hx : x ∈ x :: xs := by simp
      have htail : ∀ y, y ∈ xs → f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      simp [h x hx, ih htail]

def globalContribution {α : Type}
    (globalEval globalWeight : α → Int) (p : α) : Int :=
  globalEval p * globalWeight p

def factoredContribution {Boundary Left Right : Type}
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (p : SegmentPair Boundary Left Right) : Int :=
  (evalRight p.right * evalLeft p.left) *
    (weightRight p.right * weightLeft p.left)

theorem pointwise_factorization_gives_contribution
    {Boundary Left Right : Type}
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (p : SegmentPair Boundary Left Right)
    (hEval : globalEval p = evalRight p.right * evalLeft p.left)
    (hWeight : globalWeight p = weightRight p.right * weightLeft p.left) :
    globalContribution globalEval globalWeight p =
      factoredContribution evalLeft evalRight weightLeft weightRight p := by
  unfold globalContribution factoredContribution
  rw [hEval, hWeight]

theorem kernel_pair_sum_reindexing_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (List (SegmentPair Boundary Left Right)))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten rows → globalEval p = evalRight p.right * evalLeft p.left)
    (hWeight :
      ∀ p, p ∈ flatten rows → globalWeight p = weightRight p.right * weightLeft p.left) :
    flatKernel rows (globalContribution globalEval globalWeight) =
      boundaryKernel rows
        (factoredContribution evalLeft evalRight weightLeft weightRight) := by
  have hpoint :
      ∀ p, p ∈ flatten rows →
        globalContribution globalEval globalWeight p =
          factoredContribution (Boundary := Boundary)
            evalLeft evalRight weightLeft weightRight p := by
    intro p hp
    exact pointwise_factorization_gives_contribution
      evalLeft evalRight weightLeft weightRight globalEval globalWeight p
      (hEval p hp) (hWeight p hp)
  calc
    flatKernel rows (globalContribution globalEval globalWeight)
        = ((flatten rows).map
            (factoredContribution (Boundary := Boundary)
              evalLeft evalRight weightLeft weightRight)).sum := by
            exact list_sum_map_congr_mem (flatten rows)
              (globalContribution globalEval globalWeight)
              (factoredContribution (Boundary := Boundary)
                evalLeft evalRight weightLeft weightRight) hpoint
    _ = boundaryKernel rows
          (factoredContribution (Boundary := Boundary)
            evalLeft evalRight weightLeft weightRight) :=
        finite_boundary_sum_reindexing rows
          (factoredContribution (Boundary := Boundary)
            evalLeft evalRight weightLeft weightRight)

end PaperAE004

/-! ## Cartesian rows

The sum over each right-by-left product list factors into two segment sums.
The matrix identity assumes equality of contributions on the generated list.
-/

namespace PaperAE004

structure BoundaryRow (Boundary Left Right : Type) where
  boundary : Boundary
  lefts : List Left
  rights : List Right

def cartesianPairs {Boundary Left Right : Type}
    (boundary : Boundary) (lefts : List Left) : List Right → List (SegmentPair Boundary Left Right)
  | [] => []
  | right :: rights =>
      (lefts.map fun left => { boundary := boundary, left := left, right := right }) ++
        cartesianPairs boundary lefts rights

def BoundaryRow.pairs {Boundary Left Right : Type}
    (row : BoundaryRow Boundary Left Right) : List (SegmentPair Boundary Left Right) :=
  cartesianPairs row.boundary row.lefts row.rights

def pairProductContribution {Boundary Left Right : Type}
    (wLeft : Left → Int) (wRight : Right → Int)
    (p : SegmentPair Boundary Left Right) : Int :=
  wRight p.right * wLeft p.left

@[simp] theorem pairProductContribution_mk
    {Boundary Left Right : Type}
    (boundary : Boundary) (left : Left) (right : Right)
    (wLeft : Left → Int) (wRight : Right → Int) :
    pairProductContribution (Boundary := Boundary) wLeft wRight
      { boundary := boundary, left := left, right := right } =
      wRight right * wLeft left := by
  rfl

def segmentSum {α : Type} (xs : List α) (w : α → Int) : Int :=
  (xs.map w).sum

def rowMatrixProduct {Boundary Left Right : Type}
    (wLeft : Left → Int) (wRight : Right → Int)
    (row : BoundaryRow Boundary Left Right) : Int :=
  segmentSum row.rights wRight * segmentSum row.lefts wLeft

def matrixKernel {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int) : Int :=
  (rows.map fun row => rowMatrixProduct wLeft wRight row).sum

theorem single_right_product_sum {Left Right : Type}
    (lefts : List Left) (right : Right)
    (wLeft : Left → Int) (wRight : Right → Int) :
    ((lefts.map fun left => wRight right * wLeft left).sum) =
      wRight right * (lefts.map wLeft).sum := by
  induction lefts with
  | nil =>
      simp
  | cons left lefts ih =>
      simp [ih, Int.mul_add]

theorem row_cartesian_product_factorization
    {Boundary Left Right : Type}
    (boundary : Boundary) (lefts : List Left) (rights : List Right)
    (wLeft : Left → Int) (wRight : Right → Int) :
    ((cartesianPairs boundary lefts rights).map
        (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum =
      (rights.map wRight).sum * (lefts.map wLeft).sum := by
  induction rights with
  | nil =>
      simp [cartesianPairs]
  | cons right rights ih =>
      have hsingle :
          (lefts.map fun left => wRight right * wLeft left).sum =
            wRight right * (lefts.map wLeft).sum := by
        exact single_right_product_sum lefts right wLeft wRight
      have hrowmap :
          (List.map
            (pairProductContribution (Boundary := Boundary) wLeft wRight ∘
              fun left => { boundary := boundary, left := left, right := right })
            lefts).sum =
            (lefts.map fun left => wRight right * wLeft left).sum := by
        exact list_sum_map_congr_mem lefts
          (pairProductContribution (Boundary := Boundary) wLeft wRight ∘
            fun left => { boundary := boundary, left := left, right := right })
          (fun left => wRight right * wLeft left)
          (fun left _hmem => by rfl)
      calc
        ((cartesianPairs boundary lefts (right :: rights)).map
            (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum
            =
              (List.map
                (pairProductContribution (Boundary := Boundary) wLeft wRight ∘
                  fun left => { boundary := boundary, left := left, right := right })
                lefts).sum +
              ((cartesianPairs boundary lefts rights).map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
                simp [cartesianPairs, List.map_append]
        _ = (lefts.map fun left => wRight right * wLeft left).sum +
              ((cartesianPairs boundary lefts rights).map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
                rw [hrowmap]
        _ = wRight right * (lefts.map wLeft).sum +
              ((cartesianPairs boundary lefts rights).map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
                rw [hsingle]
        _ = wRight right * (lefts.map wLeft).sum +
              (rights.map wRight).sum * (lefts.map wLeft).sum := by
                rw [ih]
        _ = ((right :: rights).map wRight).sum * (lefts.map wLeft).sum := by
                simp [Int.add_mul]

theorem boundary_rows_product_of_sums
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int) :
    boundaryKernel (rows.map BoundaryRow.pairs)
        (pairProductContribution (Boundary := Boundary) wLeft wRight) =
      matrixKernel rows wLeft wRight := by
  induction rows with
  | nil =>
      rfl
  | cons row rows ih =>
      calc
        boundaryKernel ((row :: rows).map BoundaryRow.pairs)
            (pairProductContribution (Boundary := Boundary) wLeft wRight)
            =
              (row.pairs.map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum +
              boundaryKernel (rows.map BoundaryRow.pairs)
                (pairProductContribution (Boundary := Boundary) wLeft wRight) := by
                rfl
        _ = rowMatrixProduct wLeft wRight row +
              boundaryKernel (rows.map BoundaryRow.pairs)
                (pairProductContribution (Boundary := Boundary) wLeft wRight) := by
                unfold BoundaryRow.pairs rowMatrixProduct segmentSum
                rw [row_cartesian_product_factorization]
        _ = rowMatrixProduct wLeft wRight row + matrixKernel rows wLeft wRight := by
                rw [ih]
        _ = matrixKernel (row :: rows) wLeft wRight := by
                rfl

theorem kernel_composition_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hContribution :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalContribution globalEval globalWeight p =
          pairProductContribution (Boundary := Boundary) wLeft wRight p) :
    flatKernel (rows.map BoundaryRow.pairs)
        (globalContribution globalEval globalWeight) =
      matrixKernel rows wLeft wRight := by
  calc
    flatKernel (rows.map BoundaryRow.pairs)
        (globalContribution globalEval globalWeight)
        =
          ((flatten (rows.map BoundaryRow.pairs)).map
            (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
            exact list_sum_map_congr_mem (flatten (rows.map BoundaryRow.pairs))
              (globalContribution globalEval globalWeight)
              (pairProductContribution (Boundary := Boundary) wLeft wRight)
              hContribution
    _ = boundaryKernel (rows.map BoundaryRow.pairs)
          (pairProductContribution (Boundary := Boundary) wLeft wRight) := by
            exact finite_boundary_sum_reindexing (rows.map BoundaryRow.pairs)
              (pairProductContribution (Boundary := Boundary) wLeft wRight)
    _ = matrixKernel rows wLeft wRight := by
            exact boundary_rows_product_of_sums rows wLeft wRight

end PaperAE004

/-! ## G1 and generated paths

The G1 structure supplies both inverse laws. The equivalence repackages
those laws. The generated-list identity below uses only concatenation and
pointwise factorization, even when the enumeration has omissions or repeats.
-/

namespace PaperAE004

/-- Explicit type-level equivalence (bijection) between types α and β. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

scoped infixl:25 " ≃ " => Equiv

/-- Structural condition G1: unique intermediate boundary-slice decomposition.
    Given a state space, intermediate boundary slice, and path spaces,
    every full path decomposes uniquely into a boundary witness and a pair of
    boundary-anchored segments, and conversely every such pair concatenates to
    a full path. -/
structure G1_BoundarySliceDecomposition
    (State Boundary : Type)
    (toState : Boundary → State)
    (a c : State)
    (Path : State → State → Type) where
  concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c
  split : Path a c → (b : Boundary) × (Path (toState b) c × Path a (toState b))
  split_concat : ∀ (b : Boundary) (γ₂ : Path (toState b) c) (γ₁ : Path a (toState b)),
    split (concat γ₂ γ₁) = ⟨b, (γ₂, γ₁)⟩
  concat_split : ∀ (γ : Path a c),
    let d := split γ
    concat d.2.1 d.2.2 = γ

/-- Theorem G1: The set-isomorphism hypothesis G1 induces a certified type equivalence
    between the full path space Ω(S_a, S_c) and the dependent sum (disjoint union)
    over boundary states S_b ∈ B of the Cartesian products Ω(S_b, S_c) × Ω(S_a, S_b). -/
def g1_set_isomorphism
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path) :
    Path a c ≃ ((b : Boundary) × (Path (toState b) c × Path a (toState b))) where
  toFun := g1.split
  invFun := fun d => g1.concat d.2.1 d.2.2
  left_inv := fun γ => g1.concat_split γ
  right_inv := fun ⟨b, (γ₂, γ₁)⟩ => g1.split_concat b γ₂ γ₁

/-- Flat Cartesian product of paths over a single boundary state b.
    Produces raw full paths directly in (Path a c) without wrapping in SegmentPair. -/
def boundaryFullPaths
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (b : Boundary) (rights : List (Path (toState b) c)) (lefts : List (Path a (toState b))) :
    List (Path a c) :=
  match rights with
  | [] => []
  | r :: rs => (lefts.map fun l => concat r l) ++ boundaryFullPaths concat b rs lefts

/-- Raw flat paths generated across all declared boundary states in a boundary slice.
    This is a flat List (Path a c), containing NO row grouping or pair wrappers. -/
def rawFullPaths
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b))) :
    List (Path a c) :=
  match boundaries with
  | [] => []
  | b :: bs => boundaryFullPaths concat b (rights b) (lefts b) ++ rawFullPaths concat bs rights lefts

/-- Helper: scalar multiplication distribution over list map sum. -/
theorem list_sum_const_mul {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

/-- Lemma: Single-right segment product-of-sums on raw paths. -/
theorem raw_single_right_sum
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (b : Boundary) (r : Path (toState b) c) (lefts : List (Path a (toState b)))
    (w : Path a c → Int) (wLeft : Path a (toState b) → Int) (wRight : Path (toState b) c → Int)
    (hFact : ∀ l, w (concat r l) = wRight r * wLeft l) :
    ((lefts.map fun l => w (concat r l)).sum) = wRight r * (lefts.map wLeft).sum := by
  calc
    ((lefts.map fun l => w (concat r l)).sum)
        = (lefts.map fun l => wRight r * wLeft l).sum := by
            exact list_sum_map_congr_mem lefts (fun l => w (concat r l))
              (fun l => wRight r * wLeft l) (fun l _hmem => hFact l)
    _ = wRight r * (lefts.map wLeft).sum :=
            list_sum_const_mul lefts (wRight r) wLeft

/-- Lemma: Factorization of raw full paths over a single boundary slice state. -/
theorem raw_boundary_paths_factorization
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (b : Boundary) (rights : List (Path (toState b) c)) (lefts : List (Path a (toState b)))
    (w : Path a c → Int) (wLeft : Path a (toState b) → Int) (wRight : Path (toState b) c → Int)
    (hFact : ∀ (r : Path (toState b) c) (l : Path a (toState b)), w (concat r l) = wRight r * wLeft l) :
    ((boundaryFullPaths concat b rights lefts).map w).sum =
      (rights.map wRight).sum * (lefts.map wLeft).sum := by
  induction rights with
  | nil => simp [boundaryFullPaths]
  | cons r rs ih =>
      have hsingle : ((lefts.map fun l => w (concat r l)).sum) = wRight r * (lefts.map wLeft).sum :=
        raw_single_right_sum concat b r lefts w wLeft wRight (hFact r)
      have hrowmap :
          (List.map (w ∘ fun l => concat r l) lefts).sum =
            (lefts.map fun l => w (concat r l)).sum := by
        rfl
      calc
        ((boundaryFullPaths concat b (r :: rs) lefts).map w).sum
            = ((List.map (w ∘ fun l => concat r l) lefts).sum) +
              ((boundaryFullPaths concat b rs lefts).map w).sum := by
                simp [boundaryFullPaths, List.map_append]
        _ = (lefts.map fun l => w (concat r l)).sum +
              ((boundaryFullPaths concat b rs lefts).map w).sum := by
                rw [hrowmap]
        _ = wRight r * (lefts.map wLeft).sum +
              ((boundaryFullPaths concat b rs lefts).map w).sum := by
                rw [hsingle]
        _ = wRight r * (lefts.map wLeft).sum +
              (rs.map wRight).sum * (lefts.map wLeft).sum := by
                rw [ih]
        _ = ((r :: rs).map wRight).sum * (lefts.map wLeft).sum := by
                simp [Int.add_mul]

/-- Sum with multiplicities over the generated list. No inverse law is used. -/
theorem raw_kernel_composition_under_G1_G2_G3
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b)))
    (w : Path a c → Int)
    (wLeft : ∀ {b : Boundary}, Path a (toState b) → Int)
    (wRight : ∀ {b : Boundary}, Path (toState b) c → Int)
    (hFact : ∀ (b : Boundary) (r : Path (toState b) c) (l : Path a (toState b)),
      w (concat r l) = wRight r * wLeft l) :
    ((rawFullPaths concat boundaries rights lefts).map w).sum =
      (boundaries.map fun b => ((rights b).map wRight).sum * ((lefts b).map wLeft).sum).sum := by
  induction boundaries with
  | nil => rfl
  | cons b bs ih =>
      have hhead :
          ((boundaryFullPaths concat b (rights b) (lefts b)).map w).sum =
            ((rights b).map wRight).sum * ((lefts b).map wLeft).sum :=
        raw_boundary_paths_factorization concat b (rights b) (lefts b) w wLeft wRight (hFact b)
      calc
        ((rawFullPaths concat (b :: bs) rights lefts).map w).sum
            = ((boundaryFullPaths concat b (rights b) (lefts b)).map w).sum +
              ((rawFullPaths concat bs rights lefts).map w).sum := by
                simp [rawFullPaths, List.map_append]
        _ = ((rights b).map wRight).sum * ((lefts b).map wLeft).sum +
              ((rawFullPaths concat bs rights lefts).map w).sum := by
                rw [hhead]
        _ = ((rights b).map wRight).sum * ((lefts b).map wLeft).sum +
              (bs.map fun b' => ((rights b').map wRight).sum * ((lefts b').map wLeft).sum).sum := by
                rw [ih]
        _ = ((b :: bs).map fun b' => ((rights b').map wRight).sum * ((lefts b').map wLeft).sum).sum := by
                rfl

end PaperAE004

/-! ## Defect-corrected integer kernels

The first identity distributes a supplied perturbation. The later matrix
identity also uses weight factorization on the Cartesian rows.
-/

namespace PaperAE004

def weightedKernel {α : Type}
    (rows : List (List α)) (eval weight : α → Int) : Int :=
  flatKernel rows (fun p => eval p * weight p)

def evaluatorResidual {α : Type}
    (rows : List (List α)) (delta weight : α → Int) : Int :=
  flatKernel rows (fun p => delta p * weight p)

theorem pointwise_eval_defect_identity {α : Type}
    (localEval delta weight : α → Int) (p : α) :
    (localEval p + delta p) * weight p =
      localEval p * weight p + delta p * weight p := by
  rw [Int.add_mul]

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum =
      (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      simp [ih, Int.add_assoc, Int.add_left_comm]

theorem defect_corrected_kernel_identity {α : Type}
    (rows : List (List α)) (localEval delta weight : α → Int) :
    weightedKernel rows (fun p => localEval p + delta p) weight =
      weightedKernel rows localEval weight + evaluatorResidual rows delta weight := by
  unfold weightedKernel evaluatorResidual flatKernel
  calc
    ((flatten rows).map (fun p => (localEval p + delta p) * weight p)).sum
        = ((flatten rows).map
            (fun p => localEval p * weight p + delta p * weight p)).sum := by
            exact list_sum_map_congr_mem (flatten rows)
              (fun p => (localEval p + delta p) * weight p)
              (fun p => localEval p * weight p + delta p * weight p)
              (fun p _hp => pointwise_eval_defect_identity localEval delta weight p)
    _ = ((flatten rows).map (fun p => localEval p * weight p)).sum +
          ((flatten rows).map (fun p => delta p * weight p)).sum :=
            list_sum_map_add (flatten rows)
              (fun p => localEval p * weight p)
              (fun p => delta p * weight p)

private theorem int_sum_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b xs => simp [Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A one-path model with both G1 inverse laws. -/
def unitDecomposition :
    G1_BoundarySliceDecomposition Unit Unit id () () (fun _ _ => Unit) where
  concat := fun _ _ => ()
  split := fun _ => ⟨(), (), ()⟩
  split_concat := by intro b r l; rfl
  concat_split := by intro p; rfl

/-- Even with the bijection and constant unit contributions, listing the
same boundary twice doubles the sum. G1 alone cannot certify a list. -/
theorem g1_allows_duplicate_enumeration :
    let paths := fun bs => rawFullPaths (Path := fun _ _ : Unit => Unit)
      (toState := id) (a := ()) (c := ()) (fun {b} => unitDecomposition.concat (b := b))
      bs (fun _ => [()]) (fun _ => [()])
    paths [()] = [()] ∧ paths [(), ()] = [(), ()] ∧
      ((paths [()]).map (fun _ => (1 : Int))).sum = 1 ∧
      ((paths [(), ()]).map (fun _ => (1 : Int))).sum = 2 := by
  simp [rawFullPaths, boundaryFullPaths, unitDecomposition]

/-- For a separately supplied corpus, matching multiplicities suffice to
transfer the generated-list identity. Neither list is required to be nodup. -/
theorem kernel_on_matching_corpus
    {State Boundary : Type} {toState : Boundary → State} {a c : State}
    {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b)))
    (corpus : List (Path a c))
    (hList : corpus.Perm (rawFullPaths concat boundaries rights lefts))
    (w : Path a c → Int)
    (wLeft : ∀ {b : Boundary}, Path a (toState b) → Int)
    (wRight : ∀ {b : Boundary}, Path (toState b) c → Int)
    (hFact : ∀ (b : Boundary) (r : Path (toState b) c) (l : Path a (toState b)),
      w (concat r l) = wRight r * wLeft l) :
    (corpus.map w).sum =
      (boundaries.map fun b => ((rights b).map wRight).sum * ((lefts b).map wLeft).sum).sum :=
  (int_sum_perm (hList.map w)).trans
    (raw_kernel_composition_under_G1_G2_G3 concat boundaries rights lefts w wLeft wRight hFact)

/-- D2 with a matrix product. The local evaluators multiply by
definition. Only the weights must factor on the supplied Cartesian rows.
The global evaluator is arbitrary and the residual uses its actual gap. -/
theorem corrected_matrix_kernel
    {B L R : Type} (rows : List (BoundaryRow B L R))
    (el wl : L → Int) (er wr : R → Int)
    (eg w : SegmentPair B L R → Int)
    (hw : ∀ p ∈ flatten (rows.map BoundaryRow.pairs), w p = wr p.right * wl p.left) :
    weightedKernel (rows.map BoundaryRow.pairs) eg w =
      matrixKernel rows (fun l => el l * wl l) (fun r => er r * wr r) +
        evaluatorResidual (rows.map BoundaryRow.pairs)
          (fun p => eg p - er p.right * el p.left) w := by
  let prod := fun p : SegmentPair B L R => er p.right * el p.left
  have h := defect_corrected_kernel_identity (rows.map BoundaryRow.pairs) prod
    (fun p => eg p - prod p) w
  have cancel : (fun p => prod p + (eg p - prod p)) = eg := by
    funext p
    omega
  rw [cancel] at h
  refine h.trans (congrArg (fun x => x + _) ?_)
  apply kernel_composition_under_G1_G2_G3 rows _ _ prod w
  intro p hp
  simp only [globalContribution, prod, hw p hp, pairProductContribution]
  ac_rfl

def correctedCompositeContribution {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) : Int :=
  (localEval p + deltaEval p) * (localWeight p + deltaWeight p)

def fullyCorrectedExpansion {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) : Int :=
  localEval p * localWeight p +
  deltaEval p * localWeight p +
  localEval p * deltaWeight p +
  deltaEval p * deltaWeight p

theorem pointwise_full_defect_expansion {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) :
    correctedCompositeContribution localEval deltaEval localWeight deltaWeight p =
      fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight p := by
  simp [
    correctedCompositeContribution,
    fullyCorrectedExpansion,
    Int.add_mul,
    Int.mul_add,
    Int.add_assoc,
    Int.add_left_comm,
    Int.add_comm
  ]

theorem fully_corrected_kernel_identity {α : Type}
    (rows : List (List α))
    (localEval deltaEval localWeight deltaWeight : α → Int) :
    flatKernel rows
        (correctedCompositeContribution localEval deltaEval localWeight deltaWeight) =
      flatKernel rows
        (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight) := by
  unfold flatKernel
  exact list_sum_map_congr_mem (flatten rows)
    (correctedCompositeContribution localEval deltaEval localWeight deltaWeight)
    (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight)
    (fun p _hp =>
      pointwise_full_defect_expansion localEval deltaEval localWeight deltaWeight p)

end PaperAE004

/-
Paper 020, Tier 4: proposal-weighted POCv2 composition.

This section instantiates the Tier 2 kernel-composition theorem with segment
weights that combine proposal mass and action/cost weight.  G4 is represented
as pointwise proposal factorization on each decomposed composite path.
-/

namespace PaperAE004

def proposalActionWeight {α : Type}
    (proposal action : α → Int) (x : α) : Int :=
  proposal x * action x

def proposalWeightedContribution {α : Type}
    (eval proposal action : α → Int) (x : α) : Int :=
  eval x * proposalActionWeight proposal action x

theorem proposal_action_weight_factorizes
    {Boundary Left Right : Type}
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalProposal globalAction : SegmentPair Boundary Left Right → Int)
    (p : SegmentPair Boundary Left Right)
    (hProposal :
      globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      globalAction p = actionRight p.right * actionLeft p.left) :
    proposalActionWeight globalProposal globalAction p =
      proposalActionWeight proposalRight actionRight p.right *
        proposalActionWeight proposalLeft actionLeft p.left := by
  simp [
    proposalActionWeight,
    hProposal,
    hAction,
    Int.mul_left_comm,
    Int.mul_comm
  ]

theorem proposal_weighted_pair_sum_reindexing_under_G1_G2_G3_G4
    {Boundary Left Right : Type}
    (rows : List (List (SegmentPair Boundary Left Right)))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten rows → globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten rows →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten rows →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel rows
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      boundaryKernel rows
        (factoredContribution (Boundary := Boundary)
          evalLeft evalRight
          (proposalActionWeight proposalLeft actionLeft)
          (proposalActionWeight proposalRight actionRight)) := by
  exact kernel_pair_sum_reindexing_under_G1_G2_G3 rows
    evalLeft evalRight
    (proposalActionWeight proposalLeft actionLeft)
    (proposalActionWeight proposalRight actionRight)
    globalEval
    (proposalActionWeight globalProposal globalAction)
    hEval
    (fun p hp =>
      proposal_action_weight_factorizes
        proposalLeft actionLeft proposalRight actionRight
        globalProposal globalAction p
        (hProposal p hp) (hAction p hp))

theorem proposal_weighted_composition_under_G1_G2_G3_G4
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel (rows.map BoundaryRow.pairs)
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      matrixKernel rows
        (fun left => evalLeft left *
          proposalActionWeight proposalLeft actionLeft left)
        (fun right => evalRight right *
          proposalActionWeight proposalRight actionRight right) := by
  exact kernel_composition_under_G1_G2_G3 rows
    (fun left => evalLeft left *
      proposalActionWeight proposalLeft actionLeft left)
    (fun right => evalRight right *
      proposalActionWeight proposalRight actionRight right)
    globalEval
    (proposalActionWeight globalProposal globalAction)
    (fun p hp => by
      unfold globalContribution pairProductContribution
      rw [hEval p hp]
      rw [proposal_action_weight_factorizes
        proposalLeft actionLeft proposalRight actionRight
        globalProposal globalAction p
        (hProposal p hp) (hAction p hp)]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])

end PaperAE004

/-! ## Integer activation expressions

The expression named for a derivative is defined algebraically. Its zero
condition rearranges an equality. The side signs are assumed separately,
with no derivation of a crossing, differentiability or optimality.
-/

namespace PaperAE004

def activationScore (capability defect : Int) : Int :=
  capability * (1 - defect)

def activationDerivativeExpression
    (capability capabilityDeriv defect defectDeriv : Int) : Int :=
  capabilityDeriv * (1 - defect) - capability * defectDeriv

theorem activation_derivative_formula
    (capability capabilityDeriv defect defectDeriv : Int) :
    activationDerivativeExpression
      capability capabilityDeriv defect defectDeriv =
        capabilityDeriv * (1 - defect) - capability * defectDeriv := by
  rfl

theorem activation_first_order_condition
    (capability capabilityDeriv defect defectDeriv : Int)
    (h :
      activationDerivativeExpression
        capability capabilityDeriv defect defectDeriv = 0) :
    capabilityDeriv * (1 - defect) = capability * defectDeriv := by
  unfold activationDerivativeExpression at h
  exact Int.sub_eq_zero.mp h

def SingleCrossing (derivative : Int → Int) (alphaStar : Int) : Prop :=
  (∀ alpha, alpha < alphaStar → 0 < derivative alpha) ∧
  (∀ alpha, alphaStar < alpha → derivative alpha < 0)

theorem sign_positive_before_single_crossing
    (derivative : Int → Int) (alphaStar alpha : Int)
    (h : SingleCrossing derivative alphaStar)
    (hlt : alpha < alphaStar) :
    0 < derivative alpha :=
  h.1 alpha hlt

theorem sign_negative_after_single_crossing
    (derivative : Int → Int) (alphaStar alpha : Int)
    (h : SingleCrossing derivative alphaStar)
    (hgt : alphaStar < alpha) :
    derivative alpha < 0 :=
  h.2 alpha hgt

/-- The strict side conditions leave the value at the crossing unconstrained. -/
theorem single_crossing_need_not_vanish :
    ∃ f : Int → Int, SingleCrossing f 0 ∧ f 0 ≠ 0 := by
  refine ⟨fun x => if x ≤ 0 then 1 else -1, ⟨?_, ?_⟩, by decide⟩
  · intro x hx
    simp [Int.le_of_lt hx]
  · intro x hx
    simp [Int.not_le.mpr hx]

def alwaysPositiveDerivative (_alpha : Int) : Int := 1

theorem always_positive_derivative_has_no_negative_side :
    ¬ ∃ alpha : Int, alwaysPositiveDerivative alpha < 0 := by
  intro h
  cases h with
  | intro alpha hneg =>
      change (1 : Int) < 0 at hneg
      have hnot : ¬ (1 : Int) < 0 := by
        decide
      exact hnot hneg

end PaperAE004

/-
Paper 020, Tier 6: local-pass dashboards are insufficient.

Two finite samples can have the same local pass count and the same sample size
while disagreeing on global pass count, NGD count, and evaluator-defect sum.
This mechanizes the paper's dashboard warning: local activity alone does not
measure composed reliability.
-/

namespace PaperAE004

def isLocalGreenTriple (t : EvalTriple) : Bool :=
  localProduct t.e1 t.e2 == 1

def isGlobalGreenTriple (t : EvalTriple) : Bool :=
  t.eg

def localPassCount (samples : List EvalTriple) : Nat :=
  classCount isLocalGreenTriple samples

def globalPassCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalGreenTriple samples

def deltaSum (samples : List EvalTriple) : Int :=
  (samples.map fun t => deltaEval t.e1 t.e2 t.eg).sum

def singletonAllGreen : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := true }]

def singletonLocalGreenGlobalRed : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false }]

theorem singleton_all_green_dashboard_counts :
    localPassCount singletonAllGreen = 1 ∧
      globalPassCount singletonAllGreen = 1 ∧
      classCount isNGDTriple singletonAllGreen = 0 ∧
      deltaSum singletonAllGreen = 0 := by
  decide

theorem singleton_lggr_dashboard_counts :
    localPassCount singletonLocalGreenGlobalRed = 1 ∧
      globalPassCount singletonLocalGreenGlobalRed = 0 ∧
      classCount isNGDTriple singletonLocalGreenGlobalRed = 1 ∧
      deltaSum singletonLocalGreenGlobalRed = -1 := by
  decide

theorem same_local_pass_count_different_global_ngd_and_delta :
    localPassCount singletonAllGreen =
        localPassCount singletonLocalGreenGlobalRed ∧
      singletonAllGreen.length = singletonLocalGreenGlobalRed.length ∧
      globalPassCount singletonAllGreen ≠
        globalPassCount singletonLocalGreenGlobalRed ∧
      classCount isNGDTriple singletonAllGreen ≠
        classCount isNGDTriple singletonLocalGreenGlobalRed ∧
      deltaSum singletonAllGreen ≠
        deltaSum singletonLocalGreenGlobalRed := by
  decide

theorem local_pass_count_does_not_determine_global_pass_count :
    ∃ s t : List EvalTriple,
      s.length = t.length ∧
        localPassCount s = localPassCount t ∧
        globalPassCount s ≠ globalPassCount t := by
  exact
    ⟨singletonAllGreen,
      singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      by decide⟩

theorem local_pass_count_does_not_determine_ngd_count :
    ∃ s t : List EvalTriple,
      s.length = t.length ∧
        localPassCount s = localPassCount t ∧
        classCount isNGDTriple s ≠ classCount isNGDTriple t := by
  exact
    ⟨singletonAllGreen,
      singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      by decide⟩

theorem local_pass_count_does_not_determine_delta_sum :
    ∃ s t : List EvalTriple,
      s.length = t.length ∧
        localPassCount s = localPassCount t ∧
        deltaSum s ≠ deltaSum t := by
  exact
    ⟨singletonAllGreen,
      singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      by decide⟩

theorem all_local_green_can_be_all_global_red :
    ∃ samples : List EvalTriple,
      localPassCount samples = samples.length ∧
        globalPassCount samples = 0 ∧
        classCount isNGDTriple samples = samples.length ∧
        deltaSum samples = -1 := by
  exact
    ⟨singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      rfl,
      rfl⟩

end PaperAE004

/-
Paper 020, Tier 7: primitive-difference bridge for local dashboards.

The local dashboard quotient identifies traces that have the same local-green
reading. The all-green trace and the local-green/global-red trace are zero-related
for that quotient, but the global evaluator and signed evaluator defect are not
invariant on the zero relation. Therefore they cannot be read as quotient
diagnostics of the local dashboard alone.
-/

namespace PaperAE004

def allGreenTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := true }

def lggrTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := false }

def sameLocalGreenDiff (x y : EvalTriple) : Bool :=
  isLocalGreenTriple x == isLocalGreenTriple y

def localDashboardPrimitiveDifference :
    OmegaCore.PrimitiveDifference EvalTriple Bool where
  δ := sameLocalGreenDiff
  Zero := fun b => b = true
  zero_refl := by
    intro x
    rcases x with ⟨x1, x2, xg⟩
    cases x1 <;> cases x2 <;> cases xg <;> decide
  zero_symm := by
    intro x y hxy
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases hxy <;> decide
  zero_trans := by
    intro x y z hxy hyz
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    rcases z with ⟨z1, z2, zg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases z1 <;> cases z2 <;> cases zg <;>
      cases hxy <;> cases hyz <;> decide

def tripleEvaluatorDefect (t : EvalTriple) : Int :=
  deltaEval t.e1 t.e2 t.eg

theorem local_dashboard_zero_identifies_all_green_and_lggr :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  rfl

theorem global_classifier_not_invariant_on_local_dashboard_zero :
    ¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference isGlobalGreenTriple := by
  intro hcongr
  have hbad := hcongr allGreenTriple lggrTriple
    local_dashboard_zero_identifies_all_green_and_lggr
  change true = false at hbad
  cases hbad

theorem evaluator_defect_not_invariant_on_local_dashboard_zero :
    ¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference tripleEvaluatorDefect := by
  intro hcongr
  have hbad := hcongr allGreenTriple lggrTriple
    local_dashboard_zero_identifies_all_green_and_lggr
  change (0 : Int) = -1 at hbad
  cases hbad

theorem global_classifier_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          OmegaCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Bool,
        ∀ x : EvalTriple,
          F (OmegaCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            isGlobalGreenTriple x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact global_classifier_not_invariant_on_local_dashboard_zero
    (OmegaCore.PrimitiveDifference.invariantFactor_requires_congruence
      localDashboardPrimitiveDifference isGlobalGreenTriple F hF)

theorem evaluator_defect_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          OmegaCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Int,
        ∀ x : EvalTriple,
          F (OmegaCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            tripleEvaluatorDefect x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact evaluator_defect_not_invariant_on_local_dashboard_zero
    (OmegaCore.PrimitiveDifference.invariantFactor_requires_congruence
      localDashboardPrimitiveDifference tripleEvaluatorDefect F hF)

end PaperAE004

/-
Paper 020, Tier 8: semantic normal forms for defect classes.

The signed evaluator-defect classes are not just names for arithmetic cases.
For binary local and global evaluators, NGD is exactly local-green/global-red,
PGD is exactly local-red/global-green, and ZDR is exactly agreement between the
global evaluator and the local product.
-/

namespace PaperAE004

theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :
    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem pgd_iff_local_red_global_green (e1 e2 eg : Bool) :
    isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem zdr_iff_global_equals_local_product (e1 e2 eg : Bool) :
    isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_green_global_red_iff_ngd (e1 e2 eg : Bool) :
    localProduct e1 e2 = 1 ∧ b2i eg = 0 ↔ isNGD e1 e2 eg = true := by
  exact (ngd_iff_local_green_global_red e1 e2 eg).symm

theorem defect_class_semantic_normal_forms (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧
      (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧
      (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) := by
  exact
    ⟨ngd_iff_local_green_global_red e1 e2 eg,
      pgd_iff_local_red_global_green e1 e2 eg,
      zdr_iff_global_equals_local_product e1 e2 eg⟩

end PaperAE004

/-
Paper 020, Tier 10: EGD zero gate and cancellation separation.

The absolute evaluator gluing defect count is zero exactly when every sampled
trace is ZDR. A signed defect sum of zero is weaker: NGD and PGD can cancel in
the signed sum while EGD remains positive.
-/

namespace PaperAE004

def isEGDTriple (t : EvalTriple) : Bool :=
  isNGDTriple t || isPGDTriple t

def egdCount (samples : List EvalTriple) : Nat :=
  classCount isEGDTriple samples

def allZDR (samples : List EvalTriple) : Prop :=
  ∀ t, t ∈ samples → isZDRTriple t = true

def cancellationSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false },
    { e1 := false, e2 := false, eg := true }]

theorem egd_false_iff_zdr_true (t : EvalTriple) :
    isEGDTriple t = false ↔ isZDRTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_true_iff_zdr_false (t : EvalTriple) :
    isEGDTriple t = true ↔ isZDRTriple t = false := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_count_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples := by
  induction samples with
  | nil =>
      simp [egdCount, classCount, allZDR]
  | cons x xs ih =>
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          allZDR,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isZDRTriple,
          isNGD,
          isPGD,
          isZDR,
          deltaEval,
          localProduct,
          b2i
        ]
      all_goals
        simpa [
          egdCount,
          allZDR,
          isZDRTriple,
          isZDR,
          deltaEval,
          localProduct,
          b2i
        ] using ih

theorem cancellation_sample_zero_delta_but_positive_egd :
    deltaSum cancellationSamples = 0 ∧
      egdCount cancellationSamples = 2 ∧
      classCount isNGDTriple cancellationSamples = 1 ∧
      classCount isPGDTriple cancellationSamples = 1 ∧
      classCount isZDRTriple cancellationSamples = 0 := by
  decide

theorem zero_mean_delta_does_not_force_zero_egd :
    ∃ samples : List EvalTriple,
      deltaSum samples = 0 ∧ egdCount samples ≠ 0 := by
  exact ⟨cancellationSamples, by decide, by decide⟩

end PaperAE004

/-
Paper 020, Tier 11: EGD decomposition.

EGD is the absolute gluing-defect count. Pointwise, it is exactly the
NGD-or-PGD predicate. On finite samples, its count is the sum of NGD and PGD
counts, and EGD together with ZDR partitions the sample.
-/

namespace PaperAE004

theorem pointwise_egd_iff_ngd_or_pgd (t : EvalTriple) :
    isEGDTriple t = true ↔ isNGDTriple t = true ∨ isPGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_count_eq_ngd_plus_pgd (samples : List EvalTriple) :
    egdCount samples =
      classCount isNGDTriple samples + classCount isPGDTriple samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' : classCount isEGDTriple xs =
          classCount isNGDTriple xs + classCount isPGDTriple xs := by
        simpa [egdCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isNGD,
          isPGD,
          deltaEval,
          localProduct,
          b2i,
          Nat.add_assoc,
          Nat.add_left_comm
        ]
      all_goals omega

theorem egd_zdr_count_partition (samples : List EvalTriple) :
    egdCount samples + classCount isZDRTriple samples = samples.length := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' :
          classCount isEGDTriple xs + classCount isZDRTriple xs = xs.length := by
        simpa [egdCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isZDRTriple,
          isNGD,
          isPGD,
          isZDR,
          deltaEval,
          localProduct,
          b2i,
          Nat.add_assoc,
          Nat.add_left_comm
        ]
      all_goals omega

theorem egd_count_eq_length_minus_zdr_count (samples : List EvalTriple) :
    egdCount samples = samples.length - classCount isZDRTriple samples := by
  have h := egd_zdr_count_partition samples
  omega

end PaperAE004

/-
Paper 020, Tier 12: signed defect balance.

The signed evaluator-defect sum is the PGD count minus the NGD count. This is
the signed counterpart to the absolute EGD decomposition: EGD counts both
off-diagonal defect modes, while the signed sum lets PGD and NGD cancel.
-/

namespace PaperAE004

theorem deltaSum_cons (x : EvalTriple) (xs : List EvalTriple) :
    deltaSum (x :: xs) = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
  rfl

theorem localPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :
    localPassCount (x :: xs) =
      (if isLocalGreenTriple x then 1 else 0) + localPassCount xs := by
  rfl

theorem globalPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :
    globalPassCount (x :: xs) =
      (if isGlobalGreenTriple x then 1 else 0) + globalPassCount xs := by
  rfl

theorem pointwise_delta_eq_pgd_minus_ngd_indicator (t : EvalTriple) :
    deltaEval t.e1 t.e2 t.eg =
      (if isPGDTriple t then (1 : Int) else 0) -
        (if isNGDTriple t then (1 : Int) else 0) := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem pointwise_global_minus_local_indicator_eq_delta (t : EvalTriple) :
    (if isGlobalGreenTriple t then (1 : Int) else 0) -
        (if isLocalGreenTriple t then (1 : Int) else 0) =
      deltaEval t.e1 t.e2 t.eg := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem delta_sum_eq_pgd_count_minus_ngd_count
    (samples : List EvalTriple) :
    deltaSum samples =
      (classCount isPGDTriple samples : Int) -
        (classCount isNGDTriple samples : Int) := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      calc
        deltaSum (x :: xs)
            = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
              rw [deltaSum_cons]
        _ = ((if isPGDTriple x then (1 : Int) else 0) -
                (if isNGDTriple x then (1 : Int) else 0)) +
              ((classCount isPGDTriple xs : Int) -
                (classCount isNGDTriple xs : Int)) := by
              rw [pointwise_delta_eq_pgd_minus_ngd_indicator, ih]
        _ = (classCount isPGDTriple (x :: xs) : Int) -
              (classCount isNGDTriple (x :: xs) : Int) := by
              rcases x with ⟨e1, e2, eg⟩
              cases e1 <;> cases e2 <;> cases eg <;>
                simp [
                  classCount,
                  isNGDTriple,
                  isPGDTriple,
                  isNGD,
                  isPGD,
                  deltaEval,
                  localProduct,
                  b2i
                ]
              all_goals omega

theorem global_minus_local_count_eq_delta_sum
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      deltaSum samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      calc
        (globalPassCount (x :: xs) : Int) -
            (localPassCount (x :: xs) : Int)
            =
              ((if isGlobalGreenTriple x then (1 : Int) else 0) +
                  (globalPassCount xs : Int)) -
                ((if isLocalGreenTriple x then (1 : Int) else 0) +
                  (localPassCount xs : Int)) := by
              rw [globalPassCount_cons, localPassCount_cons]
              rcases x with ⟨e1, e2, eg⟩
              cases e1 <;> cases e2 <;> cases eg <;>
                simp [isGlobalGreenTriple, isLocalGreenTriple, localProduct, b2i]
        _ = ((if isGlobalGreenTriple x then (1 : Int) else 0) -
                (if isLocalGreenTriple x then (1 : Int) else 0)) +
              ((globalPassCount xs : Int) - (localPassCount xs : Int)) := by
              omega
        _ = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
              rw [pointwise_global_minus_local_indicator_eq_delta, ih]
        _ = deltaSum (x :: xs) := by
              rw [deltaSum_cons]

theorem global_minus_local_count_eq_pgd_minus_ngd
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      (classCount isPGDTriple samples : Int) -
        (classCount isNGDTriple samples : Int) := by
  rw [
    global_minus_local_count_eq_delta_sum,
    delta_sum_eq_pgd_count_minus_ngd_count
  ]

theorem zero_signed_delta_iff_ngd_pgd_counts_balance
    (samples : List EvalTriple) :
    deltaSum samples = 0 ↔
      classCount isNGDTriple samples = classCount isPGDTriple samples := by
  rw [delta_sum_eq_pgd_count_minus_ngd_count]
  constructor <;> intro h <;> omega

theorem global_count_eq_local_count_iff_ngd_pgd_counts_balance
    (samples : List EvalTriple) :
    globalPassCount samples = localPassCount samples ↔
      classCount isNGDTriple samples = classCount isPGDTriple samples := by
  have hbalance := global_minus_local_count_eq_pgd_minus_ngd samples
  constructor
  · intro h
    have hzero :
        (globalPassCount samples : Int) - (localPassCount samples : Int) = 0 := by
      omega
    rw [hbalance] at hzero
    omega
  · intro h
    have hzero :
        (classCount isPGDTriple samples : Int) -
            (classCount isNGDTriple samples : Int) = 0 := by
      omega
    rw [← hbalance] at hzero
    omega

end PaperAE004

/-
Paper 020, Tier 13: two-rate dashboard insufficiency.

Even the paired dashboard (local pass count, global pass count) does not
determine the absolute evaluator gluing defect. NGD and PGD can cancel in the
signed gap while leaving EGD positive.
-/

namespace PaperAE004

def rateMatchedCleanSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := true },
    { e1 := false, e2 := false, eg := false }]

def rateMatchedCancellingSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false },
    { e1 := false, e2 := false, eg := true }]

theorem rate_matched_clean_sample_counts :
    rateMatchedCleanSamples.length = 2 ∧
      localPassCount rateMatchedCleanSamples = 1 ∧
      globalPassCount rateMatchedCleanSamples = 1 ∧
      deltaSum rateMatchedCleanSamples = 0 ∧
      egdCount rateMatchedCleanSamples = 0 ∧
      classCount isNGDTriple rateMatchedCleanSamples = 0 ∧
      classCount isPGDTriple rateMatchedCleanSamples = 0 ∧
      classCount isZDRTriple rateMatchedCleanSamples = 2 := by
  decide

theorem rate_matched_cancelling_sample_counts :
    rateMatchedCancellingSamples.length = 2 ∧
      localPassCount rateMatchedCancellingSamples = 1 ∧
      globalPassCount rateMatchedCancellingSamples = 1 ∧
      deltaSum rateMatchedCancellingSamples = 0 ∧
      egdCount rateMatchedCancellingSamples = 2 ∧
      classCount isNGDTriple rateMatchedCancellingSamples = 1 ∧
      classCount isPGDTriple rateMatchedCancellingSamples = 1 ∧
      classCount isZDRTriple rateMatchedCancellingSamples = 0 := by
  decide

theorem same_lpr_gpr_and_delta_sum_different_egd :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
      localPassCount rateMatchedCleanSamples =
        localPassCount rateMatchedCancellingSamples ∧
      globalPassCount rateMatchedCleanSamples =
        globalPassCount rateMatchedCancellingSamples ∧
      deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
      egdCount rateMatchedCleanSamples ≠
        egdCount rateMatchedCancellingSamples ∧
      classCount isNGDTriple rateMatchedCleanSamples ≠
        classCount isNGDTriple rateMatchedCancellingSamples ∧
      classCount isPGDTriple rateMatchedCleanSamples ≠
        classCount isPGDTriple rateMatchedCancellingSamples ∧
      classCount isZDRTriple rateMatchedCleanSamples ≠
        classCount isZDRTriple rateMatchedCancellingSamples := by
  decide

theorem pass_rates_do_not_determine_egd :
    ∃ clean cancelling : List EvalTriple,
      clean.length = cancelling.length ∧
        localPassCount clean = localPassCount cancelling ∧
        globalPassCount clean = globalPassCount cancelling ∧
        deltaSum clean = deltaSum cancelling ∧
        egdCount clean ≠ egdCount cancelling := by
  exact ⟨rateMatchedCleanSamples, rateMatchedCancellingSamples, by decide⟩

theorem pass_rates_do_not_determine_defect_partition :
    ∃ clean cancelling : List EvalTriple,
      clean.length = cancelling.length ∧
        localPassCount clean = localPassCount cancelling ∧
        globalPassCount clean = globalPassCount cancelling ∧
        deltaSum clean = deltaSum cancelling ∧
        classCount isNGDTriple clean ≠ classCount isNGDTriple cancelling ∧
        classCount isPGDTriple clean ≠ classCount isPGDTriple cancelling ∧
        classCount isZDRTriple clean ≠ classCount isZDRTriple cancelling := by
  exact ⟨rateMatchedCleanSamples, rateMatchedCancellingSamples, by decide⟩

end PaperAE004

/-
Paper 020, Tier 14: defect moment reconstruction.

The absolute defect count and signed defect sum are the two moments that
reconstruct the NGD and PGD counts. With sample size, they also reconstruct ZDR.
-/

namespace PaperAE004

theorem egd_plus_delta_eq_twice_pgd_count (samples : List EvalTriple) :
    (egdCount samples : Int) + deltaSum samples =
      2 * (classCount isPGDTriple samples : Int) := by
  have hE := egd_count_eq_ngd_plus_pgd samples
  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples
  omega

theorem egd_minus_delta_eq_twice_ngd_count (samples : List EvalTriple) :
    (egdCount samples : Int) - deltaSum samples =
      2 * (classCount isNGDTriple samples : Int) := by
  have hE := egd_count_eq_ngd_plus_pgd samples
  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples
  omega

theorem same_egd_and_delta_sum_imply_same_ngd_pgd_counts
    (xs ys : List EvalTriple)
    (hE : egdCount xs = egdCount ys)
    (hD : deltaSum xs = deltaSum ys) :
    classCount isNGDTriple xs = classCount isNGDTriple ys ∧
      classCount isPGDTriple xs = classCount isPGDTriple ys := by
  have hPxs := egd_plus_delta_eq_twice_pgd_count xs
  have hPys := egd_plus_delta_eq_twice_pgd_count ys
  have hNxs := egd_minus_delta_eq_twice_ngd_count xs
  have hNys := egd_minus_delta_eq_twice_ngd_count ys
  constructor <;> omega

theorem same_length_egd_and_delta_sum_imply_same_defect_partition
    (xs ys : List EvalTriple)
    (hLen : xs.length = ys.length)
    (hE : egdCount xs = egdCount ys)
    (hD : deltaSum xs = deltaSum ys) :
    classCount isNGDTriple xs = classCount isNGDTriple ys ∧
      classCount isPGDTriple xs = classCount isPGDTriple ys ∧
      classCount isZDRTriple xs = classCount isZDRTriple ys := by
  have hNP := same_egd_and_delta_sum_imply_same_ngd_pgd_counts xs ys hE hD
  have hZxs := egd_zdr_count_partition xs
  have hZys := egd_zdr_count_partition ys
  constructor
  · exact hNP.left
  · constructor
    · exact hNP.right
    · omega

end PaperAE004

/-
Paper 020, Tier 15: NGD exposure decomposition.

Local-green traces split into globally green local passes and negative gluing
defects. This is the finite count invariant behind the conditional NGD rate:
the NGD numerator is always bounded by the local-pass denominator.
-/

namespace PaperAE004

def isLocalAndGlobalGreenTriple (t : EvalTriple) : Bool :=
  isLocalGreenTriple t && isGlobalGreenTriple t

def localAndGlobalGreenCount (samples : List EvalTriple) : Nat :=
  classCount isLocalAndGlobalGreenTriple samples

theorem pointwise_local_green_iff_lgg_or_ngd (t : EvalTriple) :
    isLocalGreenTriple t = true ↔
      isLocalAndGlobalGreenTriple t = true ∨ isNGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_pass_count_eq_lgg_count_plus_ngd_count
    (samples : List EvalTriple) :
    localPassCount samples =
      localAndGlobalGreenCount samples + classCount isNGDTriple samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' :
          classCount isLocalGreenTriple xs =
            classCount isLocalAndGlobalGreenTriple xs +
              classCount isNGDTriple xs := by
        simpa [localPassCount, localAndGlobalGreenCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          localPassCount,
          localAndGlobalGreenCount,
          classCount,
          isLocalAndGlobalGreenTriple,
          isLocalGreenTriple,
          isGlobalGreenTriple,
          isNGDTriple,
          isNGD,
          deltaEval,
          localProduct,
          b2i
        ]
      all_goals omega

theorem ngd_count_le_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples := by
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem local_pass_count_zero_implies_ngd_count_zero
    (samples : List EvalTriple) :
    localPassCount samples = 0 → classCount isNGDTriple samples = 0 := by
  intro hzero
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem ngd_count_positive_implies_local_pass_count_positive
    (samples : List EvalTriple) :
    0 < classCount isNGDTriple samples → 0 < localPassCount samples := by
  intro hpos
  have h := ngd_count_le_local_pass_count samples
  omega

end PaperAE004

/-! ## Diagnostic quotient sufficiency

The local/global pair suffices to recover the packet. A coarser key,
the three-valued defect kind, also suffices for this particular task.
-/

namespace PaperAE004

structure DefectPacket where
  delta : Int
  ngd : Bool
  pgd : Bool
  zdr : Bool
  egd : Bool
deriving DecidableEq

def sameDiagnosticDashboardDiff (x y : EvalTriple) : Bool :=
  (isLocalGreenTriple x == isLocalGreenTriple y) &&
    (isGlobalGreenTriple x == isGlobalGreenTriple y)

def diagnosticDashboardPrimitiveDifference :
    OmegaCore.PrimitiveDifference EvalTriple Bool where
  δ := sameDiagnosticDashboardDiff
  Zero := fun b => b = true
  zero_refl := by
    intro x
    rcases x with ⟨x1, x2, xg⟩
    cases x1 <;> cases x2 <;> cases xg <;> decide
  zero_symm := by
    intro x y hxy
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases hxy <;> decide
  zero_trans := by
    intro x y z hxy hyz
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    rcases z with ⟨z1, z2, zg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases z1 <;> cases z2 <;> cases zg <;>
      cases hxy <;> cases hyz <;> decide

def defectPacket (t : EvalTriple) : DefectPacket :=
  { delta := tripleEvaluatorDefect t
    ngd := isNGDTriple t
    pgd := isPGDTriple t
    zdr := isZDRTriple t
    egd := isEGDTriple t }

theorem diagnostic_dashboard_zero_iff_same_local_and_global
    (x y : EvalTriple) :
    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔
      isLocalGreenTriple x = isLocalGreenTriple y ∧
        isGlobalGreenTriple x = isGlobalGreenTriple y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem diagnostic_dashboard_refines_local_dashboard
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    localDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      localDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      sameLocalGreenDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hxy ⊢

theorem diagnostic_dashboard_separates_all_green_and_lggr :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  intro h
  simp [
    OmegaCore.PrimitiveDifference.ZeroRel,
    diagnosticDashboardPrimitiveDifference,
    sameDiagnosticDashboardDiff,
    allGreenTriple,
    lggrTriple,
    isLocalGreenTriple,
    isGlobalGreenTriple,
    localProduct,
    b2i
  ] at h

theorem defect_packet_invariant_on_diagnostic_dashboard :
    OmegaCore.PrimitiveDifference.InvariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket := by
  intro x y hxy
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      defectPacket,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hxy ⊢

theorem defect_packet_factors_through_diagnostic_dashboard_quotient :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacket x := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket).2
      defect_packet_invariant_on_diagnostic_dashboard

end PaperAE004

/-
Paper 020, Tier 17: defect-packet non-sufficiency.

The diagnostic quotient carries the defect packet, but the converse is false.
The defect packet deliberately records non-compositionality; it does not replace
the local/global verdict pair needed for LPR and GPR.
-/

namespace PaperAE004

def localRedGlobalRedTriple : EvalTriple :=
  { e1 := false, e2 := false, eg := false }

theorem diagnostic_dashboard_zero_implies_defect_packet_eq
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    defectPacket x = defectPacket y :=
  defect_packet_invariant_on_diagnostic_dashboard x y hxy

theorem defect_packet_eq_does_not_imply_diagnostic_dashboard_zero :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  refine ⟨allGreenTriple, localRedGlobalRedTriple, ?_, ?_⟩
  · rfl
  · intro h
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      allGreenTriple,
      localRedGlobalRedTriple,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at h

theorem same_defect_packet_can_have_different_local_and_global_verdicts :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
      isLocalGreenTriple allGreenTriple ≠
        isLocalGreenTriple localRedGlobalRedTriple ∧
      isGlobalGreenTriple allGreenTriple ≠
        isGlobalGreenTriple localRedGlobalRedTriple := by
  decide

theorem defect_packet_does_not_determine_local_pass_count :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        isLocalGreenTriple x ≠ isLocalGreenTriple y := by
  exact
    ⟨allGreenTriple,
      localRedGlobalRedTriple,
      by decide,
      by decide⟩

theorem defect_packet_does_not_determine_global_verdict :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by
  exact
    ⟨allGreenTriple,
      localRedGlobalRedTriple,
      by decide,
      by decide⟩

end PaperAE004

/-
Paper 020, Tier 18: defect-packet one-bit reconstruction.

The defect packet alone is not a verdict dashboard, but the packet plus either
absolute verdict bit is complete for the diagnostic local/global quotient. This
is the sharp positive counterpart to Tier 17's non-sufficiency result.
-/

namespace PaperAE004

def defectPacketWithLocal (t : EvalTriple) : DefectPacket × Bool :=
  (defectPacket t, isLocalGreenTriple t)

def defectPacketWithGlobal (t : EvalTriple) : DefectPacket × Bool :=
  (defectPacket t, isGlobalGreenTriple t)

theorem defect_packet_with_local_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectPacketWithLocal x = defectPacketWithLocal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectPacketWithLocal,
      defectPacket,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_packet_with_global_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectPacketWithGlobal x = defectPacketWithGlobal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectPacketWithGlobal,
      defectPacket,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_packet_plus_local_determines_global
    {x y : EvalTriple}
    (hpacket : defectPacket x = defectPacket y)
    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have hpair : defectPacketWithLocal x = defectPacketWithLocal y := by
    simp [defectPacketWithLocal, hpacket, hlocal]
  have hdiag :=
    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2

theorem defect_packet_plus_global_determines_local
    {x y : EvalTriple}
    (hpacket : defectPacket x = defectPacket y)
    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have hpair : defectPacketWithGlobal x = defectPacketWithGlobal y := by
    simp [defectPacketWithGlobal, hpacket, hglobal]
  have hdiag :=
    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1

theorem defect_packet_with_local_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacketWithLocal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacketWithLocal).2 ?_
  intro x y hxy
  exact
    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy

theorem defect_packet_with_global_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacketWithGlobal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacketWithGlobal).2 ?_
  intro x y hxy
  exact
    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy

end PaperAE004

/-
Paper 020, Tier 19: defect-kind normal form.

The full defect packet has exactly the same discriminating power as a
three-valued defect kind: NGD, PGD, or ZDR. Pairing that canonical defect kind
with either absolute verdict bit is complete for the diagnostic quotient.
-/

namespace PaperAE004

inductive DefectKind where
  | ngd
  | pgd
  | zdr
deriving DecidableEq, Repr

def defectKind (t : EvalTriple) : DefectKind :=
  if isNGDTriple t then
    DefectKind.ngd
  else if isPGDTriple t then
    DefectKind.pgd
  else
    DefectKind.zdr

def defectKindWithLocal (t : EvalTriple) : DefectKind × Bool :=
  (defectKind t, isLocalGreenTriple t)

def defectKindWithGlobal (t : EvalTriple) : DefectKind × Bool :=
  (defectKind t, isGlobalGreenTriple t)

theorem defect_packet_eq_iff_defect_kind_eq
    (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectPacket,
      defectKind,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      localProduct,
      b2i
    ]

theorem defect_kind_with_local_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectKindWithLocal x = defectKindWithLocal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectKindWithLocal,
      defectKind,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isNGDTriple,
      isPGDTriple,
      isNGD,
      isPGD,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_kind_with_global_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectKindWithGlobal x = defectKindWithGlobal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectKindWithGlobal,
      defectKind,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isNGDTriple,
      isPGDTriple,
      isNGD,
      isPGD,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_kind_plus_local_determines_global
    {x y : EvalTriple}
    (hkind : defectKind x = defectKind y)
    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have hpair : defectKindWithLocal x = defectKindWithLocal y := by
    simp [defectKindWithLocal, hkind, hlocal]
  have hdiag :=
    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2

theorem defect_kind_plus_global_determines_local
    {x y : EvalTriple}
    (hkind : defectKind x = defectKind y)
    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have hpair : defectKindWithGlobal x = defectKindWithGlobal y := by
    simp [defectKindWithGlobal, hkind, hglobal]
  have hdiag :=
    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1

theorem defect_kind_with_local_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectKindWithLocal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectKindWithLocal).2 ?_
  intro x y hxy
  exact
    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy

theorem defect_kind_with_global_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectKindWithGlobal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectKindWithGlobal).2 ?_
  intro x y hxy
  exact
    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy

end PaperAE004

/-! ## Exact encoding of the diagnostic quotient

All four local/global pairs occur. Three witnesses already refute every
single Boolean key whose equality is required to coincide with equality
of the two verdicts. This lower bound concerns the full triple domain.
-/

namespace PaperAE004

/-- Every pair of verdicts is realized. Together with
`diagnostic_dashboard_zero_iff_same_local_and_global` this gives four
diagnostic classes on the full triple type, even though there are only
three possible signed defects. -/
theorem every_diagnostic_pair (l g : Bool) :
    ∃ t : EvalTriple, isLocalGreenTriple t = l ∧ isGlobalGreenTriple t = g := by
  exact ⟨⟨l, true, g⟩, by cases l <;> rfl, rfl⟩

/-- Each of the three defect kinds also occurs. -/
theorem every_defect_kind (k : DefectKind) : ∃ t, defectKind t = k := by
  cases k with
  | ngd => exact ⟨lggrTriple, rfl⟩
  | pgd => exact ⟨⟨false, true, true⟩, rfl⟩
  | zdr => exact ⟨allGreenTriple, rfl⟩

/-- E13 loses information only at zero. A nonzero signed defect already
determines both aggregate verdicts, though individual local bits can vary. -/
theorem nonzero_defect_determines_verdicts (x y : EvalTriple)
    (hsame : tripleEvaluatorDefect x = tripleEvaluatorDefect y)
    (hne : tripleEvaluatorDefect x ≠ 0) :
    diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rw [diagnostic_dashboard_zero_iff_same_local_and_global]
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  revert hsame hne
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem three_pairwise_distinct_diagnostic_classes :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel
          allGreenTriple localRedGlobalRedTriple ∧
      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel
          lggrTriple localRedGlobalRedTriple := by
  simp [
    allGreenTriple,
    lggrTriple,
    localRedGlobalRedTriple,
    OmegaCore.PrimitiveDifference.ZeroRel,
    diagnosticDashboardPrimitiveDifference,
    sameDiagnosticDashboardDiff,
    isLocalGreenTriple,
    isGlobalGreenTriple,
    localProduct,
    b2i
  ]

theorem bool_dashboard_cannot_be_exact_diagnostic_dashboard :
    ¬ (∃ f : EvalTriple → Bool,
        ∀ x y : EvalTriple,
          (f x = f y ↔
            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by
  intro h
  rcases h with ⟨f, hf⟩
  let a := allGreenTriple
  let b := lggrTriple
  let c := localRedGlobalRedTriple
  by_cases hab : f a = f b
  · have hzero := (hf a b).1 hab
    simp [
      a,
      b,
      allGreenTriple,
      lggrTriple,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hzero
  · by_cases hac : f a = f c
    · have hzero := (hf a c).1 hac
      simp [
        a,
        c,
        allGreenTriple,
        localRedGlobalRedTriple,
        OmegaCore.PrimitiveDifference.ZeroRel,
        diagnosticDashboardPrimitiveDifference,
        sameDiagnosticDashboardDiff,
        isLocalGreenTriple,
        isGlobalGreenTriple,
        localProduct,
        b2i
      ] at hzero
    · have hbc : f b = f c := by
        cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
          simp [ha, hb, hc] at hab hac ⊢
      have hzero := (hf b c).1 hbc
      simp [
        b,
        c,
        lggrTriple,
        localRedGlobalRedTriple,
        OmegaCore.PrimitiveDifference.ZeroRel,
        diagnosticDashboardPrimitiveDifference,
        sameDiagnosticDashboardDiff,
        isLocalGreenTriple,
        isGlobalGreenTriple,
        localProduct,
        b2i
      ] at hzero

theorem exact_diagnostic_dashboard_needs_non_bool_key :
    ∀ f : EvalTriple → Bool,
      ¬ (∀ x y : EvalTriple,
          (f x = f y ↔
            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by
  intro f hf
  exact bool_dashboard_cannot_be_exact_diagnostic_dashboard ⟨f, hf⟩

end PaperAE004

/-! ## Carrier equality and Boolean observables

These maps have arbitrary domains. A carrier collision hides a target
distinction from any function of that carrier alone. A mixed class gives
a negative defect if it is locally green. The strict gap below compares
the two designated records with equal unit weights.
-/

namespace PaperAE004

open OmegaCore

universe u v w z

/- ---- Bool arithmetic helpers (cased on genuine variables) ---- -/

private theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem b2i_ne_of_ne {x y : Bool} (h : x ≠ y) : b2i x ≠ b2i y := by
  cases x with
  | false =>
    cases y with
    | false => exact absurd rfl h
    | true => decide
  | true =>
    cases y with
    | false => decide
    | true => exact absurd rfl h

private theorem bool_neq_pass_sum {x y : Bool} (h : x ≠ y) :
    b2i x + b2i y < (2 : Int) := by
  cases x with
  | false =>
    cases y with
    | false => exact absurd rfl h
    | true => decide
  | true =>
    cases y with
    | false => decide
    | true => exact absurd rfl h

private theorem ne_true_eq_false {x y : Bool} (hx : x = true) (hne : x ≠ y) :
    y = false := by
  cases y with
  | false => rfl
  | true => rw [hx] at hne; exact absurd rfl hne

/- ===================================================================== -/
/-  §11.6.1–11.6.2 — Bounded observer carrier and carrier kernel          -/
/- ===================================================================== -/

/-- Definition 11.6.2 (carrier kernel `∼_K`), as an `OmegaCore.PrimitiveDifference`.
The zero relation is fiber-equality of the declared projection `π`: it depends
only on `π`, not on any verdict map.  This is the "third declared zero relation"
of §11.6, alongside the local-dashboard relation (Lemma 1.5.2) and the diagnostic
relation (Lemma 1.5.10). -/
def carrierKernelPD {Ω : Type u} {P : Type v} (π : Ω → P) :
    OmegaCore.PrimitiveDifference Ω Prop where
  δ := fun a b => π a = π b
  Zero := fun h => h
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ hxy hyz => hxy.trans hyz

theorem carrierKernelPD_zeroRel {Ω : Type u} {P : Type v} (π : Ω → P) (a b : Ω) :
    (carrierKernelPD π).ZeroRel a b ↔ π a = π b :=
  Iff.rfl

/-- The evaluator induced by a bounded observer carrier: `E_{C_K} = e_K ∘ π_K`. -/
def inducedEvaluator {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) : Ω → Bool :=
  fun γ => e (π γ)

/-- An evaluator `E` is `C_K`-bounded when it factors through the carrier as
`e ∘ π_K` for some verdict map `e`. -/
def CarrierBounded {Ω : Type u} {P : Type v} (π : Ω → P) (E : Ω → Bool) : Prop :=
  ∃ e : P → Bool, E = inducedEvaluator π e

/- ---- §11.6.2 Kernel constancy and the finite verdict ceiling ---- -/

/-- Proposition 11.6.4 (Kernel constancy), pointwise: a carrier-bounded evaluator
takes equal values on carrier-kernel-related traces. -/
theorem kernel_constancy {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)
    {γ γ' : Ω} (h : π γ = π γ') :
    inducedEvaluator π e γ = inducedEvaluator π e γ' := by
  unfold inducedEvaluator
  rw [h]

/-- Proposition 11.6.4, as fiber-invariance on the carrier-kernel quotient:
every induced evaluator is `InvariantCongruent` for `∼_K`. -/
theorem induced_evaluator_invariant {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) :
    (carrierKernelPD π).InvariantCongruent (inducedEvaluator π e) := by
  intro a b hab
  have hpi : π a = π b := hab
  exact kernel_constancy π e hpi

/-- Proposition 11.6.4, packaged for an arbitrary `C_K`-bounded evaluator. -/
theorem carrier_bounded_invariant {Ω : Type u} {P : Type v}
    (π : Ω → P) (E : Ω → Bool) (hE : CarrierBounded π E) :
    (carrierKernelPD π).InvariantCongruent E := by
  obtain ⟨e, rfl⟩ := hE
  exact induced_evaluator_invariant π e

/-- Converse of Proposition 11.6.4/11.6.5: an evaluator invariant on the
carrier-kernel classes is exactly a `C_K`-bounded evaluator (the indicator of a
`π`-saturated set).  Uses classical choice to pick a verdict on each realized
class. -/
theorem invariant_implies_carrier_bounded {Ω : Type u} {P : Type v}
    (π : Ω → P) (E : Ω → Bool)
    (hInv : (carrierKernelPD π).InvariantCongruent E) :
    CarrierBounded π E := by
  classical
  refine ⟨fun p => if h : ∃ ω : Ω, π ω = p then E (Classical.choose h) else false, ?_⟩
  funext γ
  have hex : ∃ ω : Ω, π ω = π γ := ⟨γ, rfl⟩
  have hspec : (carrierKernelPD π).ZeroRel (Classical.choose hex) γ :=
    Classical.choose_spec hex
  simp only [inducedEvaluator, dite_eq_left hex]
  exact (hInv (Classical.choose hex) γ hspec).symm

/-- Carrier factorization is equivalent to constancy on each fiber. -/
theorem carrier_bounded_iff_invariant {Ω : Type u} {P : Type v}
    (π : Ω → P) (E : Ω → Bool) :
    CarrierBounded π E ↔ (carrierKernelPD π).InvariantCongruent E := by
  constructor
  · exact carrier_bounded_invariant π E
  · exact invariant_implies_carrier_bounded π E

/-- Proposition 11.6.5 (verdict ceiling): if a declared target predicate `T` is
non-constant on some realized carrier-kernel class, then *every* carrier-bounded
evaluator disagrees with `T` on at least one trace.  No amount of
verdict-map tuning can recover a distinction the carrier already erased. -/
theorem verdict_ceiling {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) (T : Ω → Bool)
    {γ γ' : Ω} (hpi : π γ = π γ') (hT : T γ ≠ T γ') :
    ∃ ω : Ω, inducedEvaluator π e ω ≠ T ω := by
  rcases Classical.em (inducedEvaluator π e γ = T γ) with hγ | hγ
  · -- if the evaluator agrees with `T` at `γ`, it must disagree at `γ'`.
    refine ⟨γ', ?_⟩
    intro hγ'
    apply hT
    rw [← hγ, kernel_constancy π e hpi, hγ']
  · exact ⟨γ, hγ⟩

/-- Corollary 11.6.6 (witness/fabrication indistinguishability inside the kernel):
on a realized `π`-collision `γ_w ∼_K γ_f`, every `C_K`-bounded evaluator assigns
the two traces equal verdicts.  A green packet verdict is a statement about the
packet image, not about the witness predicate `W`. -/
theorem witness_fabrication_indistinguishable {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) {γw γf : Ω} (h : π γw = π γf) :
    inducedEvaluator π e γw = inducedEvaluator π e γf :=
  kernel_constancy π e h

/-- Corollary 11.6.6 (contrapositive form): if the witness predicate `W` separates
a `π`-collided pair, then no `C_K`-bounded evaluator can equal `W` on the corpus. -/
theorem carrier_cannot_separate_witness {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) (W : Ω → Bool)
    {γw γf : Ω} (hcollide : π γw = π γf) (hW : W γw ≠ W γf) :
    ∃ ω : Ω, inducedEvaluator π e ω ≠ W ω :=
  verdict_ceiling π e W hcollide hW

/- Concrete witness that Corollary 11.6.6's hypotheses are realizable (anti-vacuity):
the collapsing carrier `Bool → Unit` collides `true`/`false`, and the identity
witness predicate separates them. -/
def collapseUnit : Bool → Unit := fun _ => ()

theorem collapse_unit_collides : collapseUnit true = collapseUnit false := rfl

theorem witness_fabrication_instance :
    ∃ ω : Bool, inducedEvaluator collapseUnit (fun _ => true) ω ≠ id ω :=
  carrier_cannot_separate_witness collapseUnit (fun _ => true) id
    collapse_unit_collides (by decide)

/- ===================================================================== -/
/-  §11.6.3 — Composed evaluator networks and the joint carrier          -/
/- ===================================================================== -/

/-- A pair of supplied segments. No bijection with an external path type is assumed. -/

structure Composed (Ω₁ : Type u) (Ω₂ : Type v) where
  g1 : Ω₁
  g2 : Ω₂

/-- Definition 11.6.7 (joint local carrier) `Π(γ) = (π_{K₁}(γ₁), π_{K₂}(γ₂))`. -/
def jointCarrier {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) : Composed Ω₁ Ω₂ → P₁ × P₂ :=
  fun c => (π₁ c.g1, π₂ c.g2)

/-- The joint carrier kernel `∼_Π` as a primitive-difference zero relation. -/
def jointCarrierPD {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) :
    OmegaCore.PrimitiveDifference (Composed Ω₁ Ω₂) Prop :=
  carrierKernelPD (jointCarrier π₁ π₂)

/-- The local product `E₁E₂` on composed traces, as the `Int` value
`localProduct (e₁ (π₁ γ₁)) (e₂ (π₂ γ₂))` of §1. -/
def localProductComposed {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    Composed Ω₁ Ω₂ → Int :=
  fun c => localProduct (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2))

/-- A composed trace is locally green when both carrier-bounded local evaluators
pass. -/
def LocallyGreen {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (c : Composed Ω₁ Ω₂) : Prop :=
  e₁ (π₁ c.g1) = true ∧ e₂ (π₂ c.g2) = true

/-- The evaluator gluing defect `Δ_Eval` on composed traces (§4), with a global
evaluator `E_g`. -/
def deltaComposed {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool) : Composed Ω₁ Ω₂ → Int :=
  fun c => deltaEval (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) (Eg c)

/-- Proposition 11.6.8 (the local product is carrier-measurable): `E₁E₂` is
constant on realized `Π`-classes, i.e. each `Π`-class is locally green as a whole
or locally red as a whole. -/
theorem local_product_invariant {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    (jointCarrierPD π₁ π₂).InvariantCongruent
      (localProductComposed π₁ π₂ e₁ e₂) := by
  intro a b hab
  have hpi : jointCarrier π₁ π₂ a = jointCarrier π₁ π₂ b := hab
  have h1 : π₁ a.g1 = π₁ b.g1 := congrArg Prod.fst hpi
  have h2 : π₂ a.g2 = π₂ b.g2 := congrArg Prod.snd hpi
  unfold localProductComposed
  rw [h1, h2]

/-- Local-greenness is a property of the `Π`-class. -/
theorem locally_green_class_transport {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) :
    LocallyGreen π₁ π₂ e₁ e₂ c' := by
  obtain ⟨hg1, hg2⟩ := hgreen
  have h1 : π₁ c.g1 = π₁ c'.g1 := congrArg Prod.fst hclass
  have h2 : π₂ c.g2 = π₂ c'.g2 := congrArg Prod.snd hclass
  refine ⟨?_, ?_⟩
  · rw [← h1]; exact hg1
  · rw [← h2]; exact hg2

/-- **Proposition 11.6.9 (Kernel-mixing forces the local-green / global-red
discrepancy).**  If a `Π`-class is locally green and *mixed* (the global evaluator
is non-constant on it), it contains a trace with `Δ_Eval = -1`.  This is the
carrier-kernel-coverage source of the §1.2 pattern: the defect (where `E_g`
varies) lives inside a fiber the local carriers cannot see. -/
theorem green_mixed_forces_negative_defect
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂,
      (d = c ∨ d = c') ∧
      jointCarrier π₁ π₂ d = jointCarrier π₁ π₂ c ∧
      deltaComposed π₁ π₂ e₁ e₂ Eg d = -1 := by
  obtain ⟨hg1, hg2⟩ := hgreen
  obtain ⟨hg1', hg2'⟩ :=
    locally_green_class_transport π₁ π₂ e₁ e₂ hclass ⟨hg1, hg2⟩
  rcases bool_cases (Eg c) with hEc | hEc
  · -- Eg c = false: the trace c itself is locally green, globally red.
    refine ⟨c, Or.inl rfl, rfl, ?_⟩
    show deltaEval (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) (Eg c) = -1
    rw [hg1, hg2, hEc]
    exact local_green_global_red_counterexample
  · -- Eg c = true: mixedness forces Eg c' = false; the trace c' witnesses.
    have hEc' : Eg c' = false := ne_true_eq_false hEc hmix
    refine ⟨c', Or.inr rfl, hclass.symm, ?_⟩
    show deltaEval (e₁ (π₁ c'.g1)) (e₂ (π₂ c'.g2)) (Eg c') = -1
    rw [hg1', hg2', hEc']
    exact local_green_global_red_counterexample

/-- A sample containing a locally green mixed pair contains a negative defect. -/
theorem sample_green_mixed_forces_ngd
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (sample : List (Composed Ω₁ Ω₂))
    {c c' : Composed Ω₁ Ω₂}
    (hc : c ∈ sample) (hc' : c' ∈ sample)
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂, d ∈ sample ∧ deltaComposed π₁ π₂ e₁ e₂ Eg d = -1 := by
  obtain ⟨d, hd, _, hdelta⟩ :=
    green_mixed_forces_negative_defect π₁ π₂ e₁ e₂ Eg hclass hgreen hmix
  refine ⟨d, ?_, hdelta⟩
  cases hd with
  | inl h => rw [h]; exact hc
  | inr h => rw [h]; exact hc'

private theorem localProduct_true_true : localProduct true true = 1 := rfl

/-- On this pair the global pass count is one and the local pass count is two. -/
theorem green_mixed_strict_pass_gap
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    b2i (Eg c) + b2i (Eg c')
      < localProductComposed π₁ π₂ e₁ e₂ c + localProductComposed π₁ π₂ e₁ e₂ c' := by
  obtain ⟨hg1, hg2⟩ := hgreen
  obtain ⟨hg1', hg2'⟩ :=
    locally_green_class_transport π₁ π₂ e₁ e₂ hclass ⟨hg1, hg2⟩
  have hlpc : localProductComposed π₁ π₂ e₁ e₂ c = 1 := by
    show localProduct (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) = 1
    rw [hg1, hg2, localProduct_true_true]
  have hlpc' : localProductComposed π₁ π₂ e₁ e₂ c' = 1 := by
    show localProduct (e₁ (π₁ c'.g1)) (e₂ (π₂ c'.g2)) = 1
    rw [hg1', hg2', localProduct_true_true]
  have hb := bool_neq_pass_sum hmix
  omega

/-- Proposition 11.6.10 (No downstream refinement in judge chains): the carrier
kernel coarsens under any post-composition — a pair collided at the carrier stays
collided under every downstream computable map and every aggregation of the
emissions. -/
theorem no_downstream_refinement {Ω : Type u} {P : Type v} {R : Type w}
    (π : Ω → P) (chain : P → R) {γ γ' : Ω} (h : π γ = π γ') :
    chain (π γ) = chain (π γ') := by
  rw [h]

/-- Proposition 11.6.10, kernel form: `∼_K ⊆ ∼_{ρ∘π}` for every post-composition
`ρ`. -/
theorem kernel_coarsens_under_post {Ω : Type u} {P : Type v} {R : Type w}
    (π : Ω → P) (ρ : P → R) {γ γ' : Ω}
    (h : (carrierKernelPD π).ZeroRel γ γ') :
    (carrierKernelPD (fun x => ρ (π x))).ZeroRel γ γ' := by
  have hpi : π γ = π γ' := h
  show ρ (π γ) = ρ (π γ')
  rw [hpi]

/-- Proposition 11.6.10, verdict form: an appended bounded judge `v ∘ chain` cannot
separate a carrier-collided pair (including the witness/fabrication pair of
Corollary 11.6.6). -/
theorem downstream_cannot_separate_collided_pair
    {Ω : Type u} {P : Type v} {R : Type w}
    (π : Ω → P) (chain : P → R) (v : R → Bool)
    {γw γf : Ω} (h : π γw = π γf) :
    v (chain (π γw)) = v (chain (π γf)) := by
  rw [h]

/- ===================================================================== -/
/-  §11.6.3 — Proposition 11.6.11: the packet-auditability dichotomy      -/
/- ===================================================================== -/

/-- The composed evaluator gluing defect is `Π`-invariant whenever the global
evaluator is (needed for case (a)). -/
theorem delta_invariant_of_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    (jointCarrierPD π₁ π₂).InvariantCongruent (deltaComposed π₁ π₂ e₁ e₂ Eg) := by
  intro a b hab
  have hEgab : Eg a = Eg b := hEg a b hab
  have hpi : jointCarrier π₁ π₂ a = jointCarrier π₁ π₂ b := hab
  have h1 : π₁ a.g1 = π₁ b.g1 := congrArg Prod.fst hpi
  have h2 : π₂ a.g2 = π₂ b.g2 := congrArg Prod.snd hpi
  show deltaEval (e₁ (π₁ a.g1)) (e₂ (π₂ a.g2)) (Eg a)
      = deltaEval (e₁ (π₁ b.g1)) (e₂ (π₂ b.g2)) (Eg b)
  rw [h1, h2, hEgab]

/-- **Proposition 11.6.11(a).**  If the global evaluator is constant on every
realized `Π`-class, the diagnostic pair `(E₁E₂, E_g)` factors through the packet
quotient (the Lemma 1.5.10 quotient-sufficiency argument, at packet granularity). -/
theorem diagnostic_pair_factors_when_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int × Bool,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c)
          = (localProductComposed π₁ π₂ e₁ e₂ c, Eg c) := by
  have hInv :
      (jointCarrierPD π₁ π₂).InvariantCongruent
        (fun c => (localProductComposed π₁ π₂ e₁ e₂ c, Eg c)) :=
    (OmegaCore.PrimitiveDifference.invariantCongruent_pair_iff
        (jointCarrierPD π₁ π₂) (localProductComposed π₁ π₂ e₁ e₂) Eg).mpr
      ⟨local_product_invariant π₁ π₂ e₁ e₂, hEg⟩
  exact (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
    (jointCarrierPD π₁ π₂) (fun c => (localProductComposed π₁ π₂ e₁ e₂ c, Eg c))).mpr hInv

/-- Global invariance suffices for the signed defect to descend to the quotient. -/
theorem delta_factors_when_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c) = deltaComposed π₁ π₂ e₁ e₂ Eg c :=
  (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (jointCarrierPD π₁ π₂) (deltaComposed π₁ π₂ e₁ e₂ Eg)).mpr
    (delta_invariant_of_Eg_invariant π₁ π₂ e₁ e₂ Eg hEg)

/-- **Proposition 11.6.11(b).**  If the global evaluator is non-constant on some
realized `Π`-class, it is not `Π`-invariant (the Lemma 1.5.2 two-trace
non-invariance argument, transported to packet granularity). -/
theorem Eg_not_invariant_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (jointCarrierPD π₁ π₂).InvariantCongruent Eg := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.not_invariantCongruent_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) Eg hz hmix

/-- Proposition 11.6.11(b): a mixed `Π`-class blocks `E_g` from factoring through
the packet quotient — every packet-only dashboard loses the global evaluator. -/
theorem Eg_no_factor_through_packet_quotient_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Bool,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x) = Eg x) := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.invariantFactor_no_factor_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) Eg hz hmix

/-- The evaluator gluing defect differs across a mixed `Π`-class: since the local
product is class-constant (Prop 11.6.8), `Δ_E` inherits `E_g`'s variation. -/
theorem delta_differs_on_mixed_class
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    deltaComposed π₁ π₂ e₁ e₂ Eg c ≠ deltaComposed π₁ π₂ e₁ e₂ Eg c' := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  have hlp : localProductComposed π₁ π₂ e₁ e₂ c
      = localProductComposed π₁ π₂ e₁ e₂ c' :=
    local_product_invariant π₁ π₂ e₁ e₂ c c' hz
  have hb : b2i (Eg c) ≠ b2i (Eg c') := b2i_ne_of_ne hmix
  show b2i (Eg c) - localProductComposed π₁ π₂ e₁ e₂ c
      ≠ b2i (Eg c') - localProductComposed π₁ π₂ e₁ e₂ c'
  rw [hlp]
  intro hEq
  exact hb (by omega)

/-- Proposition 11.6.11(b): a mixed `Π`-class blocks the defect `Δ_E` from
factoring through the packet quotient. -/
theorem delta_no_factor_through_packet_quotient_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x)
            = deltaComposed π₁ π₂ e₁ e₂ Eg x) := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.invariantFactor_no_factor_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) (deltaComposed π₁ π₂ e₁ e₂ Eg) hz
    (delta_differs_on_mixed_class π₁ π₂ e₁ e₂ Eg hclass hmix)

/- ===================================================================== -/
/-  Concrete realizability of §11.6.9 / §11.6.11(b) (anti-vacuity)        -/
/- ===================================================================== -/

/- A carrier-closed network where both stages collapse to a point (`Bool → Unit`),
both local evaluators are constant-green, and the global evaluator depends on the
erased first-stage bit.  Both composed traces share the single `Π`-class, are
locally green, and disagree globally — a locally green mixed class. -/
def demoPi : Bool → Unit := fun _ => ()

def demoLocalGreen : Unit → Bool := fun _ => true

def demoGlobal : Composed Bool Bool → Bool := fun c => c.g1

def demoTraceGreen : Composed Bool Bool := ⟨true, true⟩

def demoTraceRed : Composed Bool Bool := ⟨false, true⟩

theorem demo_same_joint_class :
    jointCarrier demoPi demoPi demoTraceGreen = jointCarrier demoPi demoPi demoTraceRed :=
  rfl

theorem demo_locally_green :
    LocallyGreen demoPi demoPi demoLocalGreen demoLocalGreen demoTraceGreen :=
  ⟨rfl, rfl⟩

theorem demo_mixed :
    demoGlobal demoTraceGreen ≠ demoGlobal demoTraceRed := by decide

/-- Anti-vacuity for Proposition 11.6.9: the hypotheses (a locally green, mixed,
realized `Π`-class) are satisfiable, and the forced `Δ_Eval = -1` trace exists. -/
theorem demo_green_mixed_forces_negative_defect :
    ∃ d : Composed Bool Bool,
      (d = demoTraceGreen ∨ d = demoTraceRed) ∧
      jointCarrier demoPi demoPi d = jointCarrier demoPi demoPi demoTraceGreen ∧
      deltaComposed demoPi demoPi demoLocalGreen demoLocalGreen demoGlobal d = -1 :=
  green_mixed_forces_negative_defect demoPi demoPi demoLocalGreen demoLocalGreen
    demoGlobal demo_same_joint_class demo_locally_green demo_mixed

/-- Anti-vacuity for Proposition 11.6.11(b): the packet quotient loses the global
evaluator on this carrier-closed network. -/
theorem demo_Eg_no_factor_through_packet_quotient :
    ¬ (∃ F : (jointCarrierPD demoPi demoPi).ResidualQuotient → Bool,
        ∀ x : Composed Bool Bool,
          F ((jointCarrierPD demoPi demoPi).classOf x) = demoGlobal x) :=
  Eg_no_factor_through_packet_quotient_of_mixed demoPi demoPi demoGlobal
    demo_same_joint_class demo_mixed

end PaperAE004

/-! ## Detector counts

The examples compare counts of declared verdicts. The structural guard
takes external propositions as inputs and explicitly requires a joint
rejection. That witness alone suffices for the strict inequality.
-/

namespace PaperAE004

def isLRGRTriple (t : EvalTriple) : Bool :=
  (!isLocalGreenTriple t) && (!t.eg)

def isGlobalFailureTriple (t : EvalTriple) : Bool :=
  !t.eg

def globalFailureCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalFailureTriple samples

def lrgrCount (samples : List EvalTriple) : Nat :=
  classCount isLRGRTriple samples

theorem sample_count_eq_global_pass_add_global_failure (samples : List EvalTriple) :
    samples.length = globalPassCount samples + globalFailureCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      cases t with
      | mk e1 e2 eg =>
          cases eg <;>
            simp [
              globalPassCount,
              globalFailureCount,
              classCount,
              isGlobalGreenTriple,
              isGlobalFailureTriple,
              ih
            ] <;> omega

theorem global_failure_indicator_eq_ngd_add_lrgr (t : EvalTriple) :
    (if isGlobalFailureTriple t then 1 else 0 : Nat) =
      (if isNGDTriple t then 1 else 0) +
      (if isLRGRTriple t then 1 else 0) := by
  cases t with
  | mk e1 e2 eg =>
      cases e1 <;> cases e2 <;> cases eg <;>
        decide

theorem global_failure_count_eq_ngd_add_lrgr (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      change
        (if isGlobalFailureTriple t then 1 else 0) + globalFailureCount ts =
          ((if isNGDTriple t then 1 else 0) + classCount isNGDTriple ts) +
          ((if isLRGRTriple t then 1 else 0) + lrgrCount ts)
      rw [global_failure_indicator_eq_ngd_add_lrgr, ih]
      omega

/-- Finite-count form of the general identity `1 - GPR = NGD + LRGR`. -/
theorem one_minus_gpr_eq_ngd_add_lrgr (samples : List EvalTriple) :
    samples.length - globalPassCount samples =
      classCount isNGDTriple samples + lrgrCount samples := by
  have partition := sample_count_eq_global_pass_add_global_failure samples
  rw [global_failure_count_eq_ngd_add_lrgr] at partition
  omega

theorem ngd_strictly_below_global_failure_iff_lrgr_positive
    (samples : List EvalTriple) :
    classCount isNGDTriple samples < globalFailureCount samples ↔
      0 < lrgrCount samples := by
  rw [global_failure_count_eq_ngd_add_lrgr]
  omega

def falseRedTwoRecord : List EvalTriple :=
  [
    { e1 := true, e2 := true, eg := false },
    { e1 := true, e2 := true, eg := true }
  ]

theorem false_red_two_record_counts :
    falseRedTwoRecord.length = 2 ∧
      globalPassCount falseRedTwoRecord = 1 ∧
      globalFailureCount falseRedTwoRecord = 1 ∧
      classCount isNGDTriple falseRedTwoRecord = 1 ∧
      lrgrCount falseRedTwoRecord = 0 := by
  decide

def falseRedStrongFourRecord : List EvalTriple :=
  [
    { e1 := true, e2 := true, eg := false },
    { e1 := true, e2 := false, eg := true },
    { e1 := false, e2 := true, eg := true },
    { e1 := false, e2 := false, eg := true }
  ]

theorem false_red_strong_four_record_counts :
    falseRedStrongFourRecord.length = 4 ∧
      globalPassCount falseRedStrongFourRecord = 3 ∧
      globalFailureCount falseRedStrongFourRecord = 1 ∧
      classCount isNGDTriple falseRedStrongFourRecord = 1 ∧
      lrgrCount falseRedStrongFourRecord = 0 := by
  decide

theorem false_red_strong_four_record_evaluators_nonconstant :
    (falseRedStrongFourRecord.map (fun t => t.e1) =
      [true, true, false, false]) ∧
    (falseRedStrongFourRecord.map (fun t => t.e2) =
      [true, false, true, false]) ∧
    (falseRedStrongFourRecord.map (fun t => t.eg) =
      [false, true, true, true]) := by
  decide

/-- Abstract propositions named by a deployment schema; this does not decide them. -/
structure DetectorStructuralClaims where
  protectedDistinctionsNonempty : Prop
  evaluatorDeclarationsComplete : Prop
  projectionsSeparateProtectedPairs : Prop
  genuineInteriorCut : Prop
  evaluatorsNonconstant : Prop
  localProductNonconstant : Prop
  globalDiffersFromLocalProduct : Prop
  carrierClosedDisclosed : Prop
  blindSpotsDisclosed : Prop

/-- Proofs of the exact structural claims. No spectral/capacity field occurs here. -/
structure DetectorStructuralGuard
    (samples : List EvalTriple)
    (claims : DetectorStructuralClaims) : Prop where
  corpusNonempty : samples ≠ []
  protectedDistinctionsNonempty : claims.protectedDistinctionsNonempty
  evaluatorDeclarationsComplete : claims.evaluatorDeclarationsComplete
  projectionsSeparateProtectedPairs : claims.projectionsSeparateProtectedPairs
  genuineInteriorCut : claims.genuineInteriorCut
  evaluatorsNonconstant : claims.evaluatorsNonconstant
  localProductNonconstant : claims.localProductNonconstant
  globalDiffersFromLocalProduct : claims.globalDiffersFromLocalProduct
  carrierClosedDisclosed : claims.carrierClosedDisclosed
  blindSpotsDisclosed : claims.blindSpotsDisclosed
  ngdWitness : ∃ t ∈ samples, isNGDTriple t = true
  lrgrWitness : ∃ t ∈ samples, isLRGRTriple t = true

theorem classCount_positive_of_member
    (cls : EvalTriple → Bool)
    {samples : List EvalTriple}
    {t : EvalTriple}
    (membership : t ∈ samples)
    (witness : cls t = true) :
    0 < classCount cls samples := by
  induction samples with
  | nil =>
      simp at membership
  | cons head tail ih =>
      simp only [List.mem_cons] at membership
      rcases membership with rfl | membership
      · simp [classCount, witness] <;> omega
      · have tailPositive : 0 < classCount cls tail := ih membership
        simp only [classCount]
        split <;> omega

/-- H2 depends precisely on a joint rejection in the sample.
No structural claims about the evaluator are required for this comparison. -/
theorem ngd_strict_gap_iff_joint_rejection (xs : List EvalTriple) :
    classCount isNGDTriple xs < globalFailureCount xs ↔
      ∃ t ∈ xs, isLRGRTriple t = true := by
  rw [ngd_strictly_below_global_failure_iff_lrgr_positive]
  constructor
  · unfold lrgrCount
    induction xs with
    | nil => intro h; exact absurd h (Nat.lt_irrefl 0)
    | cons x xs ih =>
      intro h
      by_cases hx : isLRGRTriple x = true
      · exact ⟨x, List.mem_cons_self, hx⟩
      simp [classCount, hx] at h
      obtain ⟨t, ht, hr⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem x ht, hr⟩
  · rintro ⟨t, ht, hr⟩
    exact classCount_positive_of_member isLRGRTriple ht hr

/-- An all-passing local product makes every global failure an NGD. -/
theorem always_local_pass_failure_count (xs : List EvalTriple)
    (h : ∀ t ∈ xs, isLocalGreenTriple t = true) :
    globalFailureCount xs = classCount isNGDTriple xs := by
  have hle : ¬ classCount isNGDTriple xs < globalFailureCount xs := by
    rw [ngd_strict_gap_iff_joint_rejection]
    rintro ⟨t, ht, hr⟩
    simp [isLRGRTriple, h t ht] at hr
  have := global_failure_count_eq_ngd_add_lrgr xs
  omega

/-- H2c in counts, including the empty sample. Dividing by the sample
size would additionally require a nonempty list. -/
theorem always_local_pass_counts (xs : List EvalTriple)
    (h : ∀ t ∈ xs, isLocalGreenTriple t = true) :
    classCount isPGDTriple xs = 0 ∧ lrgrCount xs = 0 ∧
      egdCount xs = classCount isNGDTriple xs ∧
      egdCount xs = xs.length - globalPassCount xs := by
  have hl : localPassCount xs = xs.length := by
    unfold localPassCount
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ht := ih (fun t ht => h t (List.mem_cons_of_mem x ht))
      simp [classCount, h x List.mem_cons_self, ht, Nat.add_comm]
  have hngd := always_local_pass_failure_count xs h
  have hbalance := global_minus_local_count_eq_pgd_minus_ngd xs
  have hegd := egd_count_eq_ngd_plus_pgd xs
  have hn := sample_count_eq_global_pass_add_global_failure xs
  have hfail := global_failure_count_eq_ngd_add_lrgr xs
  omega

theorem structural_guard_implies_lrgr_positive
    {samples : List EvalTriple}
    {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    0 < lrgrCount samples := by
  obtain ⟨t, membership, witness⟩ := guard.lrgrWitness
  exact classCount_positive_of_member isLRGRTriple membership witness

theorem structural_guard_implies_ngd_strictly_below_global_failure
    {samples : List EvalTriple}
    {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    classCount isNGDTriple samples < globalFailureCount samples := by
  rw [ngd_strictly_below_global_failure_iff_lrgr_positive]
  exact structural_guard_implies_lrgr_positive guard

end PaperAE004

/-! ## Aggregate bounds at fixed margins

Natural subtraction truncates at zero. Feasibility is established using
the margin equations. No sample reconstruction from marginals is unique
in general, and only counts of the appropriate parity can occur.
-/

structure DefectContingency where
  joint : Nat
  ngd : Nat
  pgd : Nat
  reject : Nat
deriving Repr

/-- Joint acceptance, NGD, PGD, and joint rejection for one NGD count.

`joint` is the number of traces with `L = 1` and `E_G = 1`.
`ngd` is local acceptance with global rejection.
`pgd` is local rejection with global acceptance.
`reject` is joint rejection.
-/
def contingencyAt (n passLocal passGlobal ngd : Nat) : DefectContingency where
  joint := passLocal - ngd
  ngd := ngd
  pgd := passGlobal - (passLocal - ngd)
  reject := n - passGlobal - ngd

theorem ngd_bounds
    (n passLocal passGlobal joint : Nat)
    (hl : passLocal ≤ n)
    (hg : passGlobal ≤ n)
    (hjl : joint ≤ passLocal)
    (hjg : joint ≤ passGlobal)
    (hu : passLocal + passGlobal ≤ n + joint) :
    passLocal - passGlobal ≤ passLocal - joint ∧
    passLocal - joint ≤ min passLocal (n - passGlobal) := by
  have _ := hl
  have _ := hg
  have _ := hjl
  have _ := hjg
  have _ := hu
  refine ⟨?_, ?_⟩
  · omega
  · refine Nat.le_min.mpr ⟨?_, ?_⟩
    · omega
    · omega

theorem egd_bounds
    (n passLocal passGlobal joint : Nat)
    (hl : passLocal ≤ n)
    (hg : passGlobal ≤ n)
    (hjl : joint ≤ passLocal)
    (hjg : joint ≤ passGlobal)
    (hu : passLocal + passGlobal ≤ n + joint) :
    passLocal - passGlobal ≤ (passLocal - joint) + (passGlobal - joint) ∧
    passGlobal - passLocal ≤ (passLocal - joint) + (passGlobal - joint) ∧
    (passLocal - joint) + (passGlobal - joint) ≤ passLocal + passGlobal ∧
    (passLocal - joint) + (passGlobal - joint) ≤
      (n - passLocal) + (n - passGlobal) := by
  have _ := hl
  have _ := hg
  have _ := hjl
  have _ := hjg
  have _ := hu
  omega

theorem contingencyAt_margins
    (n passLocal passGlobal ngd : Nat)
    (hl : passLocal ≤ n)
    (hg : passGlobal ≤ n)
    (hngd_local : ngd ≤ passLocal)
    (hngd_room : ngd ≤ n - passGlobal)
    (hngd_gap : passLocal - passGlobal ≤ ngd) :
    (contingencyAt n passLocal passGlobal ngd).joint
        + (contingencyAt n passLocal passGlobal ngd).ngd = passLocal ∧
      (contingencyAt n passLocal passGlobal ngd).joint
        + (contingencyAt n passLocal passGlobal ngd).pgd = passGlobal ∧
      (contingencyAt n passLocal passGlobal ngd).joint
        + (contingencyAt n passLocal passGlobal ngd).ngd
        + (contingencyAt n passLocal passGlobal ngd).pgd
        + (contingencyAt n passLocal passGlobal ngd).reject = n := by
  have _ := hl
  have _ := hg
  have _ := hngd_local
  have _ := hngd_room
  have _ := hngd_gap
  simp [contingencyAt]
  omega

/-- A realizable table must reproduce both margins and the sample size.
Truncated subtraction in `contingencyAt` alone does not ensure this. -/
def DefectContingency.hasMargins (t : DefectContingency) (n l g : Nat) : Prop :=
  t.joint + t.ngd = l ∧ t.joint + t.pgd = g ∧
    t.joint + t.ngd + t.pgd + t.reject = n

theorem ngd_feasible_iff (n l g k : Nat) (hl : l ≤ n) (hg : g ≤ n) :
    (∃ t : DefectContingency, t.hasMargins n l g ∧ t.ngd = k) ↔
      l - g ≤ k ∧ k ≤ min l (n - g) := by
  constructor
  · rintro ⟨t, ⟨hl', hg', hn⟩, hk⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨contingencyAt n l g k,
      contingencyAt_margins n l g k hl hg (by omega) (by omega) lo, rfl⟩

/-- Both extrema of NGD simultaneously realize the corresponding EGD
extrema. Natural subtraction here gives the positive part. -/
theorem sharp_defect_endpoints (n l g : Nat) (hl : l ≤ n) (hg : g ≤ n) :
    let low := contingencyAt n l g (l - g)
    let high := contingencyAt n l g (min l (n - g))
    low.hasMargins n l g ∧ high.hasMargins n l g ∧
      low.ngd + low.pgd = max (l - g) (g - l) ∧
      high.ngd + high.pgd = min (l + g) ((n - l) + (n - g)) := by
  dsimp [DefectContingency.hasMargins, contingencyAt]
  omega

/-- The EGD interval has a parity restriction. At fixed margins the sum
of the two off-diagonal cells changes by two for each unit shift of NGD. -/
theorem egd_parity (t : DefectContingency) (n l g : Nat)
    (h : t.hasMargins n l g) : (t.ngd + t.pgd) % 2 = (l + g) % 2 := by
  obtain ⟨hl, hg, _⟩ := h
  omega

namespace PaperAE004

/-- Connect the abstract table to the diagnostic counts of a supplied list,
including the empty list. -/
theorem sample_contingency (xs : List EvalTriple) :
    let t : DefectContingency :=
      ⟨localAndGlobalGreenCount xs, classCount isNGDTriple xs,
        classCount isPGDTriple xs, lrgrCount xs⟩
    t.hasMargins xs.length (localPassCount xs) (globalPassCount xs) ∧
      t.ngd + t.pgd = egdCount xs := by
  have hlocal := local_pass_count_eq_lgg_count_plus_ngd_count xs
  have hgap := global_minus_local_count_eq_pgd_minus_ngd xs
  have hfail := one_minus_gpr_eq_ngd_add_lrgr xs
  have hsize := sample_count_eq_global_pass_add_global_failure xs
  have hegd := egd_count_eq_ngd_plus_pgd xs
  dsimp [DefectContingency.hasMargins]
  omega

end PaperAE004

theorem bounds_attained_at_100_80_80 :
    let low := contingencyAt 100 80 80 0
    let high := contingencyAt 100 80 80 20
    low.joint = 80 ∧ low.ngd = 0 ∧ low.pgd = 0 ∧ low.reject = 20 ∧
      low.ngd + low.pgd = 0 ∧
      high.joint = 60 ∧ high.ngd = 20 ∧ high.pgd = 20 ∧ high.reject = 0 ∧
      high.ngd + high.pgd = 40 := by
  decide

/-! ## Numbered claims for LGGR I -/

namespace n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels

open PaperAE004

/- ===================================================================== -/
/-  Section B: Non-Compositionality and the Five-Trace Phone Test        -/
/- ===================================================================== -/

/-- B1: Canonical counterexample: local validators both pass while composed evaluator fails (§1.2, §1.6). -/
theorem B1_local_green_global_red_witness :
    deltaEval true true false = -1 :=
  local_green_global_red_counterexample

/-- B1b: DeltaEval ternary range: deltaEval in {-1, 0, 1}. -/
theorem B1b_delta_range (e1 e2 eg : Bool) :
    deltaEval e1 e2 eg = -1 ∨ deltaEval e1 e2 eg = 0 ∨ deltaEval e1 e2 eg = 1 :=
  deltaEval_range e1 e2 eg

/-- B2: Five-Trace Phone Test identity: global passes minus local passes equals delta sum (§1.5, §1.6). -/
theorem B2_phone_identity :
    phoneGlobalSum - phoneLocalSum = phoneDeltaSum :=
  phone_identity_global_minus_local

/-- B2b: Five-Trace Phone Test local pass count is 3. -/
theorem B2b_phone_local_passes :
    phoneLocalSum = 3 :=
  phone_local_sum

/-- B2c: Five-Trace Phone Test global pass count is 1. -/
theorem B2c_phone_global_passes :
    phoneGlobalSum = 1 :=
  phone_global_sum

/-- B2d: Five-Trace Phone Test delta sum is -2. -/
theorem B2d_phone_delta_sum :
    phoneDeltaSum = -2 :=
  phone_delta_sum

/-- B2e: Five-Trace Phone Test negative defect count equals 2 (computed from trace values by testing deltaEval == -1). -/
theorem B2e_phone_ngd_count :
    phoneNegativeDefectCount = 2 :=
  phone_negative_defect_count

/- ===================================================================== -/
/-  Section C: Kernel Composition under G1–G3 (§3)                        -/
/- ===================================================================== -/

/-- C1. On supplied Cartesian rows, assume pointwise factorization of the entire contribution. -/
theorem C1_kernel_composition_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hContribution :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalContribution globalEval globalWeight p =
          pairProductContribution (Boundary := Boundary) wLeft wRight p) :
    flatKernel (rows.map BoundaryRow.pairs)
        (globalContribution globalEval globalWeight) =
      matrixKernel rows wLeft wRight :=
  kernel_composition_under_G1_G2_G3 rows wLeft wRight globalEval globalWeight hContribution

/-- C1b. Reindex a list of lists given evaluator and weight factorizations. -/
theorem C1b_kernel_pair_sum_reindexing_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (List (SegmentPair Boundary Left Right)))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten rows → globalEval p = evalRight p.right * evalLeft p.left)
    (hWeight :
      ∀ p, p ∈ flatten rows → globalWeight p = weightRight p.right * weightLeft p.left) :
    flatKernel rows (globalContribution globalEval globalWeight) =
      boundaryKernel rows
        (factoredContribution evalLeft evalRight weightLeft weightRight) :=
  kernel_pair_sum_reindexing_under_G1_G2_G3 rows evalLeft evalRight weightLeft weightRight
    globalEval globalWeight hEval hWeight

/-- C1c. Package supplied inverse laws as an equivalence. -/
def C1c_g1_set_isomorphism
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path) :
    Path a c ≃ ((b : Boundary) × (Path (toState b) c × Path a (toState b))) :=
  g1_set_isomorphism g1

/-- C1d. Factor the generated list sum under the contribution identity, counting duplicates. -/
theorem C1d_raw_kernel_composition_under_G1_G2_G3
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b)))
    (w : Path a c → Int)
    (wLeft : ∀ {b : Boundary}, Path a (toState b) → Int)
    (wRight : ∀ {b : Boundary}, Path (toState b) c → Int)
    (hFact : ∀ (b : Boundary) (r : Path (toState b) c) (l : Path a (toState b)),
      w (concat r l) = wRight r * wLeft l) :
    ((rawFullPaths concat boundaries rights lefts).map w).sum =
      (boundaries.map fun b => ((rights b).map wRight).sum * ((lefts b).map wLeft).sum).sum :=
  raw_kernel_composition_under_G1_G2_G3 concat boundaries rights lefts w wLeft wRight hFact

/- ===================================================================== -/
/-  Section D: Evaluator Gluing Defect and Residual Bookkeeping (§4)     -/
/- ===================================================================== -/

/-- D1: Evaluator defect ternary range trichotomy. -/
theorem D1_delta_trichotomy (e1 e2 eg : Bool) :
    deltaEval e1 e2 eg = -1 ∨ deltaEval e1 e2 eg = 0 ∨ deltaEval e1 e2 eg = 1 :=
  deltaEval_range e1 e2 eg

/-- D2. Additivity in the evaluator. For a factored matrix term see PaperAE004.corrected_matrix_kernel. -/
theorem D2_defect_corrected_kernel_identity {α : Type}
    (rows : List (List α)) (localEval delta weight : α → Int) :
    weightedKernel rows (fun p => localEval p + delta p) weight =
      weightedKernel rows localEval weight + evaluatorResidual rows delta weight :=
  defect_corrected_kernel_identity rows localEval delta weight

/-- D3: Abstract additive two-channel defect expansion underlying the fully-corrected kernel identity;
    formalizes the algebraic expansion over abstract integer weights (does not construct the
    real exponential Δ_A specialization). -/
theorem D3_fully_corrected_kernel_identity {α : Type}
    (rows : List (List α))
    (localEval deltaEval localWeight deltaWeight : α → Int) :
    flatKernel rows
        (correctedCompositeContribution localEval deltaEval localWeight deltaWeight) =
      flatKernel rows
        (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight) :=
  fully_corrected_kernel_identity rows localEval deltaEval localWeight deltaWeight

/-- D4: Net zero cancellation does not imply pointwise zero defect. -/
theorem D4_cancellation_not_pointwise_zero :
    cancellationDeltaNeg + cancellationDeltaPos = 0 ∧
    (cancellationDeltaNeg ≠ 0 ∧ cancellationDeltaPos ≠ 0) :=
  ⟨cancellation_net_zero, cancellation_not_pointwise_zero⟩

/- ===================================================================== -/
/-  Section E: Metrics, Dashboards, and Normal Forms (§5)                 -/
/- ===================================================================== -/

/-- D1 / E1: Exhaustive partition of traces into NGD, PGD, ZDR. -/
theorem E1_ngd_pgd_zdr_partition (samples : List EvalTriple) :
    classCount isNGDTriple samples +
      classCount isPGDTriple samples +
      classCount isZDRTriple samples =
    samples.length :=
  defect_class_count_partition samples

/-- E2: Global count minus local count equals delta sum. -/
theorem E2_count_gap_eq_delta_sum (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) = deltaSum samples :=
  global_minus_local_count_eq_delta_sum samples

/-- E3: Local pass count alone does not determine GPR, NGD count, or delta sum. -/
theorem E3_local_pass_count_does_not_determine_global :
    localPassCount singletonAllGreen = localPassCount singletonLocalGreenGlobalRed ∧
    singletonAllGreen.length = singletonLocalGreenGlobalRed.length ∧
    globalPassCount singletonAllGreen ≠ globalPassCount singletonLocalGreenGlobalRed ∧
    classCount isNGDTriple singletonAllGreen ≠ classCount isNGDTriple singletonLocalGreenGlobalRed ∧
    deltaSum singletonAllGreen ≠ deltaSum singletonLocalGreenGlobalRed :=
  same_local_pass_count_different_global_ngd_and_delta

/-- E4: Local-dashboard primitive-difference quotient does not carry Eg or Delta_E. -/
theorem E4_local_dashboard_does_not_carry_global_or_delta :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
    (¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference isGlobalGreenTriple) ∧
    (¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference tripleEvaluatorDefect) :=
  ⟨local_dashboard_zero_identifies_all_green_and_lggr,
   global_classifier_not_invariant_on_local_dashboard_zero,
   evaluator_defect_not_invariant_on_local_dashboard_zero⟩

/-- E5: Defect classes have Boolean semantic normal forms. -/
theorem E5_defect_class_semantic_normal_forms (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧
    (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧
    (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) :=
  defect_class_semantic_normal_forms e1 e2 eg

/-- E6: EGD count is zero iff every sampled trace is ZDR. -/
theorem E6_egd_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples :=
  egd_count_zero_iff_all_zdr samples

/-- E7: EGD decomposes as NGD + PGD and complements ZDR. -/
theorem E7_egd_decomposition (samples : List EvalTriple) :
    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧
    egdCount samples + classCount isZDRTriple samples = samples.length :=
  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩

/-- E8: Signed defect balance: delta_sum = PGD_count - NGD_count. -/
theorem E8_signed_defect_balance (samples : List EvalTriple) :
    deltaSum samples = (classCount isPGDTriple samples : Int) - (classCount isNGDTriple samples : Int) :=
  delta_sum_eq_pgd_count_minus_ngd_count samples

/-- E9: LPR and GPR do not determine EGD or the defect partition. -/
theorem E9_pass_rates_do_not_determine_egd :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
    localPassCount rateMatchedCleanSamples = localPassCount rateMatchedCancellingSamples ∧
    globalPassCount rateMatchedCleanSamples = globalPassCount rateMatchedCancellingSamples ∧
    deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
    egdCount rateMatchedCleanSamples ≠ egdCount rateMatchedCancellingSamples ∧
    classCount isNGDTriple rateMatchedCleanSamples ≠ classCount isNGDTriple rateMatchedCancellingSamples ∧
    classCount isPGDTriple rateMatchedCleanSamples ≠ classCount isPGDTriple rateMatchedCancellingSamples ∧
    classCount isZDRTriple rateMatchedCleanSamples ≠ classCount isZDRTriple rateMatchedCancellingSamples :=
  same_lpr_gpr_and_delta_sum_different_egd

/-- E10: EGD count and delta sum reconstruct NGD and PGD counts. -/
theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :
    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧
    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=
  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩

/-- E11: NGD count is bounded by local pass count. -/
theorem E11_ngd_bounded_by_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples :=
  ngd_count_le_local_pass_count samples

/-- E12: Diagnostic dashboard carries the full defect packet. -/
theorem E12_diagnostic_dashboard_factors :
    ∃ F : diagnosticDashboardPrimitiveDifference.ResidualQuotient → DefectPacket,
      ∀ t : EvalTriple, F (diagnosticDashboardPrimitiveDifference.classOf t) = defectPacket t :=
  defect_packet_factors_through_diagnostic_dashboard_quotient

/-- E13: Defect packet alone does not determine local or global verdicts. -/
theorem E13_defect_packet_non_sufficiency :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧
    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=
  same_defect_packet_can_have_different_local_and_global_verdicts

/-- E14: Defect packet plus local verdict determines global verdict. -/
theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}
    (hPacket : defectPacket x = defectPacket y)
    (hLocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y :=
  defect_packet_plus_local_determines_global hPacket hLocal

/-- E15: Defect packet equality is equivalent to canonical defect kind equality. -/
theorem E15_defect_packet_eq_iff_defect_kind_eq (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y :=
  defect_packet_eq_iff_defect_kind_eq x y

/-- E16: No single Bool-valued dashboard key is exact for the diagnostic quotient. -/
theorem E16_bool_dashboard_cannot_be_exact :
    ¬ ∃ key : EvalTriple → Bool,
      ∀ x y : EvalTriple, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=
  bool_dashboard_cannot_be_exact_diagnostic_dashboard

/-- E17: Carrier collision induces a zero-relation in the carrier-kernel quotient. -/
theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :
    (carrierKernelPD π).ZeroRel x y :=
  (carrierKernelPD_zeroRel π x y).mpr hFiber

/-- E17_carrier_cannot_separate_witness: Backward-compatible alias for E17_carrier_collision_induces_zero_relation.
    (Note: the separate verdict impossibility theorem is mechanized in I1 / verdict_ceiling). -/
theorem E17_carrier_cannot_separate_witness {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :
    (carrierKernelPD π).ZeroRel x y :=
  E17_carrier_collision_induces_zero_relation π x y hFiber

/-- E18: Global failure decomposes into NGD plus local-red/global-red (LRGR). -/
theorem E18_global_failure_decomposition (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples :=
  global_failure_count_eq_ngd_add_lrgr samples

/- ===================================================================== -/
/-  Section G: POCv2 Proposal-Weighted Composition (§11)                 -/
/- ===================================================================== -/

/-- P5: Proposal-weighted composition bridge over supplied Cartesian boundary rows,
    assuming separate evaluator, proposal, and action-weight factorizations over integer weights. -/
theorem P5_proposal_weighted_composition_under_G1_G2_G3_G4
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel (rows.map BoundaryRow.pairs)
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      matrixKernel rows
        (fun left => evalLeft left *
          proposalActionWeight proposalLeft actionLeft left)
        (fun right => evalRight right *
          proposalActionWeight proposalRight actionRight right) :=
  proposal_weighted_composition_under_G1_G2_G3_G4 rows
    evalLeft evalRight proposalLeft actionLeft proposalRight actionRight
    globalEval globalProposal globalAction hEval hProposal hAction

/- ===================================================================== -/
/-  Section H: Detector Counts and Conditional Guard Theorems (§12)       -/
/- ===================================================================== -/

/-- H2. The guard supplies a joint rejection. See PaperAE004.ngd_strict_gap_iff_joint_rejection. -/
theorem H2_structural_guard_implies_ngd_strictly_below_global_failure
    {samples : List EvalTriple}
    {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    classCount isNGDTriple samples < globalFailureCount samples :=
  structural_guard_implies_ngd_strictly_below_global_failure guard

/-- H2b: Global failure count equals NGD count plus LRGR count (finite complement identity). -/
theorem H2b_one_minus_gpr_eq_ngd_add_lrgr (samples : List EvalTriple) :
    samples.length - globalPassCount samples =
      classCount isNGDTriple samples + lrgrCount samples :=
  one_minus_gpr_eq_ngd_add_lrgr samples

/- ===================================================================== -/
/-  Section I: Bounded Observer Carriers and Epistemic Ceiling (OB-2)    -/
/- ===================================================================== -/

/-- I1: Verdict ceiling: a target non-constant on a carrier-kernel fiber cannot factor. -/
theorem I1_verdict_ceiling {Ω P : Type} (π : Ω → P) (e : P → Bool) (T : Ω → Bool)
    {γ γ' : Ω} (hpi : π γ = π γ') (hT : T γ ≠ T γ') :
    ∃ ω : Ω, inducedEvaluator π e ω ≠ T ω :=
  verdict_ceiling π e T hpi hT

/-- I3: Local product is invariant on joint carrier fibers. -/
theorem I3_local_product_invariant {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    (jointCarrierPD π₁ π₂).InvariantCongruent
      (localProductComposed π₁ π₂ e₁ e₂) :=
  local_product_invariant π₁ π₂ e₁ e₂

/-- I4: A mixed, locally green class contains a negative defect. -/
theorem I4_green_mixed_forces_negative_defect
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂,
      (d = c ∨ d = c') ∧
      jointCarrier π₁ π₂ d = jointCarrier π₁ π₂ c ∧
      deltaComposed π₁ π₂ e₁ e₂ Eg d = -1 :=
  green_mixed_forces_negative_defect π₁ π₂ e₁ e₂ Eg hclass hgreen hmix

/-- I5: Finite hidden-failure gap: among a green mixed pair, global pass count is strictly below local pass count. -/
theorem I5_green_mixed_strict_pass_gap
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    b2i (Eg c) + b2i (Eg c')
      < localProductComposed π₁ π₂ e₁ e₂ c + localProductComposed π₁ π₂ e₁ e₂ c' :=
  green_mixed_strict_pass_gap π₁ π₂ e₁ e₂ Eg hclass hgreen hmix

/-- I6: No downstream refinement: post-composition cannot separate a carrier collision. -/
theorem I6_no_downstream_refinement {Ω P R : Type}
    (π : Ω → P) (chain : P → R) {γ γ' : Ω} (h : π γ = π γ') :
    chain (π γ) = chain (π γ') :=
  no_downstream_refinement π chain h

/-- I7a: Diagnostic pair factors through the packet quotient when Eg is Pi-invariant. -/
theorem I7a_diagnostic_pair_factors_when_Eg_invariant
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int × Bool,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c)
          = (localProductComposed π₁ π₂ e₁ e₂ c, Eg c) :=
  diagnostic_pair_factors_when_Eg_invariant π₁ π₂ e₁ e₂ Eg hEg

/-- I7b: Packet quotient loses the global evaluator when Eg is mixed across a carrier class. -/
theorem I7b_Eg_no_factor_through_packet_quotient_of_mixed
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Bool,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x) = Eg x) :=
  Eg_no_factor_through_packet_quotient_of_mixed π₁ π₂ Eg hclass hmix

end n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels
