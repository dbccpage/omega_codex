import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.0.2.1.0.PrimitiveDifference»

/-!
AuthorityEffect: None.

Zero-equivalence and specified descent, reconstructed using Lean core.
The carrier, values, equality, equivalence laws, and preservation target are
explicit inputs. No endpoint, representative selector, or evaluator is supplied.
Axioms used in this module include `propext`, `funext`, and `Quot.sound`
(recorded via `#print axioms` at the end of the file).
-/
set_option autoImplicit false

namespace Aleph.ZeroEquivalence

universe u v w z z'

structure Kernel (α : Type u) (β : Type v) where
  delta : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

variable {α : Type u} {β : Type v} {γ : Type w} {η : Type z}

def ZeroRel (K : Kernel α β) (x y : α) : Prop := K.Zero (K.delta x y)

/-- The supplied comparison and zero criterion give exactly the kernel's relation. -/
theorem zeroRel_ofComparison (K : Kernel α β) (x y : α) :
    ZeroRel K x y ↔ Aleph.Relation.ofComparison K.delta K.Zero x y := Iff.rfl

/-- The zero relation of this observer is equality of the supplied view. -/
def kernelObs {R : Type v} (view : α → R) : Kernel α (R × R) where
  delta x y := (view x, view y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h k := h.trans k

theorem kernel_zeroRel {R : Type v} (view : α → R) (x y : α) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

def zeroSetoid (K : Kernel α β) : Setoid α where
  r := ZeroRel K
  iseqv := ⟨K.zero_refl, K.zero_symm, K.zero_trans⟩

abbrev ResidualQuotient (K : Kernel α β) : Type u := Quotient (zeroSetoid K)

abbrev classOf (K : Kernel α β) (x : α) : ResidualQuotient K :=
  Quotient.mk (zeroSetoid K) x

def Nonzero (K : Kernel α β) (x y : α) : Prop := ¬ ZeroRel K x y

theorem zeroRel_equivalence (K : Kernel α β) : Equivalence (ZeroRel K) :=
  (zeroSetoid K).iseqv

theorem nonzero_irrefl (K : Kernel α β) :
    OmegaCodex.PrimitiveDifference.Irrefl (Nonzero K) :=
  fun x h => h (K.zero_refl x)

theorem nonzero_symm (K : Kernel α β) {x y : α} :
    Nonzero K x y → Nonzero K y x :=
  fun h h' => h (@K.zero_symm y x h')

theorem nonzero_implies_ne (K : Kernel α β) {x y : α}
    (h : Nonzero K x y) : x ≠ y :=
  OmegaCodex.PrimitiveDifference.irrefl_witness_ne (nonzero_irrefl K) h

theorem classOf_eq_iff_zeroRel (K : Kernel α β) (x y : α) :
    classOf K x = classOf K y ↔ ZeroRel K x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := zeroSetoid K) h⟩

theorem nonzero_iff_classes_ne (K : Kernel α β) (x y : α) :
    Nonzero K x y ↔ classOf K x ≠ classOf K y := by
  constructor
  · intro h he
    exact h ((classOf_eq_iff_zeroRel K x y).mp he)
  · intro h he
    exact h ((classOf_eq_iff_zeroRel K x y).mpr he)

theorem exists_nonzero_iff_distinct_classes (K : Kernel α β) :
    (∃ x y, Nonzero K x y) ↔
      ∃ q r : ResidualQuotient K, q ≠ r := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨classOf K x, classOf K y, (nonzero_iff_classes_ne K x y).mp h⟩
  · rintro ⟨q, r, h⟩
    revert h
    refine Quotient.inductionOn₂ q r ?_
    intro x y h
    exact ⟨x, y, (nonzero_iff_classes_ne K x y).mpr h⟩

theorem quotient_subsingleton_iff (K : Kernel α β) :
    Subsingleton (ResidualQuotient K) ↔ ∀ x y, ZeroRel K x y := by
  constructor
  · intro h x y
    exact (classOf_eq_iff_zeroRel K x y).mp (h.elim _ _)
  · intro h
    constructor
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y
    exact Quotient.sound (h x y)

/-- Equality, rather than only logical equivalence, of a specified readout. -/
def UnaryCongruent (S : Setoid α) (φ : α → γ) : Prop :=
  ∀ x y, S.r x y → φ x = φ y

def UnaryDescends (S : Setoid α) (φ : α → γ) : Prop :=
  ∃ F : Quotient S → γ, ∀ x, F (Quotient.mk S x) = φ x

def unaryFactor (S : Setoid α) (φ : α → γ) (h : UnaryCongruent S φ) :
    Quotient S → γ := Quotient.lift φ h

theorem unaryFactor_mk (S : Setoid α) (φ : α → γ)
    (h : UnaryCongruent S φ) (x : α) :
    unaryFactor S φ h (Quotient.mk S x) = φ x := rfl

theorem unary_descends_iff (S : Setoid α) (φ : α → γ) :
    UnaryDescends S φ ↔ UnaryCongruent S φ := by
  constructor
  · rintro ⟨F, hF⟩ x y hxy
    calc
      φ x = F (Quotient.mk S x) := (hF x).symm
      _ = F (Quotient.mk S y) := congrArg F (Quotient.sound hxy)
      _ = φ y := hF y
  · intro h
    exact ⟨unaryFactor S φ h, unaryFactor_mk S φ h⟩

theorem unaryFactor_unique (S : Setoid α) (φ : α → γ)
    (h : UnaryCongruent S φ) (F : Quotient S → γ)
    (hF : ∀ x, F (Quotient.mk S x) = φ x) : F = unaryFactor S φ h := by
  funext q
  refine Quotient.inductionOn q ?_
  exact hF

theorem unary_no_factor_of_witness (S : Setoid α) (φ : α → γ)
    {x y : α} (hxy : S.r x y) (hne : φ x ≠ φ y) : ¬ UnaryDescends S φ :=
  fun h => hne ((unary_descends_iff S φ).mp h x y hxy)

def BinaryCongruent (S : Setoid α) (d : α → α → β) : Prop :=
  ∀ x x' y y', S.r x x' → S.r y y' → d x y = d x' y'

def BinaryDescends (S : Setoid α) (d : α → α → β) : Prop :=
  ∃ F : Quotient S → Quotient S → β,
    ∀ x y, F (Quotient.mk S x) (Quotient.mk S y) = d x y

def binaryFactor (S : Setoid α) (d : α → α → β) (h : BinaryCongruent S d) :
    Quotient S → Quotient S → β :=
  Quotient.lift₂ (s₁ := S) (s₂ := S) d
    (by intro x y x' y' hx hy; exact h x x' y y' hx hy)

theorem binaryFactor_mk (S : Setoid α) (d : α → α → β)
    (h : BinaryCongruent S d) (x y : α) :
    binaryFactor S d h (Quotient.mk S x) (Quotient.mk S y) = d x y := rfl

theorem binary_descends_iff (S : Setoid α) (d : α → α → β) :
    BinaryDescends S d ↔ BinaryCongruent S d := by
  constructor
  · rintro ⟨F, hF⟩ x x' y y' hx hy
    calc
      d x y = F (Quotient.mk S x) (Quotient.mk S y) := (hF x y).symm
      _ = F (Quotient.mk S x') (Quotient.mk S y') := by
        rw [Quotient.sound hx, Quotient.sound hy]
      _ = d x' y' := hF x' y'
  · intro h
    exact ⟨binaryFactor S d h, binaryFactor_mk S d h⟩

theorem binaryFactor_unique (S : Setoid α) (d : α → α → β)
    (h : BinaryCongruent S d) (F : Quotient S → Quotient S → β)
    (hF : ∀ x y, F (Quotient.mk S x) (Quotient.mk S y) = d x y) :
    F = binaryFactor S d h := by
  funext q r
  refine Quotient.inductionOn₂ q r ?_
  exact hF

theorem binary_no_factor_of_witness (S : Setoid α) (d : α → α → β)
    {x x' y y' : α} (hx : S.r x x') (hy : S.r y y')
    (hne : d x y ≠ d x' y') : ¬ BinaryDescends S d :=
  fun h => hne ((binary_descends_iff S d).mp h x x' y y' hx hy)

/-- Prop equality expresses identical zero-status, using propositional extensionality. -/
def ZeroStatusDescends (K : Kernel α β) (S : Setoid α) : Prop :=
  BinaryDescends S (ZeroRel K)

def RefinesZero (K : Kernel α β) (S : Setoid α) : Prop :=
  ∀ x y, S.r x y → ZeroRel K x y

theorem zero_status_descends_iff_refines (K : Kernel α β) (S : Setoid α) :
    ZeroStatusDescends K S ↔ RefinesZero K S := by
  rw [ZeroStatusDescends, binary_descends_iff]
  constructor
  · intro h x y hxy
    have he : ZeroRel K x x = ZeroRel K x y := h x x x y (S.refl x) hxy
    exact he ▸ K.zero_refl x
  · intro h x x' y y' hx hy
    apply propext
    constructor
    · intro hxy
      exact @K.zero_trans x' y y'
        (@K.zero_trans x' x y (@K.zero_symm x x' (h x x' hx)) hxy) (h y y' hy)
    · intro hxy
      exact @K.zero_trans x y' y
        (@K.zero_trans x x' y' (h x x' hx) hxy) (@K.zero_symm y y' (h y y' hy))

theorem zero_status_descends_own (K : Kernel α β) :
    ZeroStatusDescends K (zeroSetoid K) :=
  (zero_status_descends_iff_refines K (zeroSetoid K)).mpr (fun _ _ h => h)

def DeltaCongruent (K : Kernel α β) : Prop := BinaryCongruent (zeroSetoid K) K.delta

theorem deltaFactor_exists_iff_deltaCongruent (K : Kernel α β) :
    BinaryDescends (zeroSetoid K) K.delta ↔ DeltaCongruent K :=
  binary_descends_iff (zeroSetoid K) K.delta

theorem pair_descends_iff (S : Setoid α) (φ : α → γ) (ψ : α → η) :
    UnaryDescends S (fun x => (φ x, ψ x)) ↔
      UnaryDescends S φ ∧ UnaryDescends S ψ := by
  rw [unary_descends_iff, unary_descends_iff, unary_descends_iff]
  constructor
  · intro h
    exact ⟨fun x y hxy => congrArg Prod.fst (h x y hxy),
      fun x y hxy => congrArg Prod.snd (h x y hxy)⟩
  · rintro ⟨hφ, hψ⟩ x y hxy
    exact Prod.ext (hφ x y hxy) (hψ x y hxy)

theorem pair_of_reads_does_not_descend (S : Setoid α)
    (φ : α → γ) (ψ : α → η) (hφ : UnaryCongruent S φ)
    {x y : α} (hxy : S.r x y) (hne : ψ x ≠ ψ y) :
    UnaryDescends S φ ∧ ¬ UnaryDescends S (fun x => (φ x, ψ x)) := by
  refine ⟨(unary_descends_iff S φ).mpr hφ, ?_⟩
  intro h
  exact unary_no_factor_of_witness S ψ hxy hne ((pair_descends_iff S φ ψ).mp h).2

/-- Deprecated compatibility alias for `pair_of_reads_does_not_descend`.
Do not read this as a sheaf/cochain LGGR theorem. -/
abbrev localGreenGlobalRed_pair_obstruction (S : Setoid α)
    (φ : α → γ) (ψ : α → η) (hφ : UnaryCongruent S φ)
    {x y : α} (hxy : S.r x y) (hne : ψ x ≠ ψ y) :=
  pair_of_reads_does_not_descend S φ ψ hφ hxy hne

/-- Re-encoding remembers precisely the equivalence relation. -/
def fromSetoid (S : Setoid α) : Kernel α Prop where
  delta := S.r
  Zero := fun p => p
  zero_refl := S.refl
  zero_symm := S.symm
  zero_trans := S.trans

theorem fromSetoid_zeroRel (S : Setoid α) (x y : α) :
    ZeroRel (fromSetoid S) x y ↔ S.r x y := Iff.rfl

theorem forget_reconstruct_zeroRel (K : Kernel α β) (x y : α) :
    ZeroRel (fromSetoid (zeroSetoid K)) x y ↔ ZeroRel K x y := Iff.rfl

theorem fromSetoid_exact_descends (S : Setoid α) :
    BinaryDescends S (fromSetoid S).delta := zero_status_descends_own (fromSetoid S)

theorem exact_descends_implies_zero_status (K : Kernel α β) (S : Setoid α)
    (h : BinaryDescends S K.delta) : ZeroStatusDescends K S := by
  apply (binary_descends_iff S (ZeroRel K)).mpr
  intro x x' y y' hx hy
  exact congrArg K.Zero ((binary_descends_iff S K.delta).mp h x x' y y' hx hy)

/-! Four finite cases. Labels in these fixtures are coordinates, not chosen
representatives in the generic quotient constructions. -/

def constantAllZero : Kernel Bool Bool where
  delta := fun _ _ => false
  Zero := fun _ => True
  zero_refl := fun _ => True.intro
  zero_symm := fun _ => True.intro
  zero_trans := fun _ _ => True.intro

def nonconstantAllZero : Kernel Bool Bool where
  delta := fun x _ => x
  Zero := fun _ => True
  zero_refl := fun _ => True.intro
  zero_symm := fun _ => True.intro
  zero_trans := fun _ _ => True.intro

def binary : Kernel Bool Bool where
  delta := Bool.xor
  Zero := fun v => v = false
  zero_refl := by intro x; cases x <;> rfl
  zero_symm := by intro x y; cases x <;> cases y <;> decide
  zero_trans := by intro x y z; cases x <;> cases y <;> cases z <;> decide

inductive Three where
  | zero | one | two
  deriving DecidableEq, Repr

/-- Rows and columns are 0,1,2; the entries are 0,0,2 / 1,1,2 / 2,2,0. -/
def richDelta : Three → Three → Three
  | .zero, .zero => .zero
  | .zero, .one => .zero
  | .zero, .two => .two
  | .one, .zero => .one
  | .one, .one => .one
  | .one, .two => .two
  | .two, .zero => .two
  | .two, .one => .two
  | .two, .two => .zero

def rich : Kernel Three Three where
  delta := richDelta
  Zero := fun v => v = .zero ∨ v = .one
  zero_refl := by intro x; cases x <;> decide
  zero_symm := by intro x y; cases x <;> cases y <;> decide
  zero_trans := by intro x y z; cases x <;> cases y <;> cases z <;> decide

theorem four_fixtures_zero_status_descends :
    ZeroStatusDescends constantAllZero (zeroSetoid constantAllZero) ∧
    ZeroStatusDescends nonconstantAllZero (zeroSetoid nonconstantAllZero) ∧
    ZeroStatusDescends binary (zeroSetoid binary) ∧
    ZeroStatusDescends rich (zeroSetoid rich) :=
  ⟨zero_status_descends_own _, zero_status_descends_own _,
    zero_status_descends_own _, zero_status_descends_own _⟩

theorem constantAllZero_one_class :
    Nonempty (ResidualQuotient constantAllZero) ∧
    Subsingleton (ResidualQuotient constantAllZero) :=
  ⟨⟨classOf constantAllZero false⟩,
    (quotient_subsingleton_iff constantAllZero).mpr (fun _ _ => True.intro)⟩

theorem constantAllZero_exact_descends :
    BinaryDescends (zeroSetoid constantAllZero) constantAllZero.delta :=
  (binary_descends_iff _ _).mpr (fun _ _ _ _ _ _ => rfl)

theorem nonconstantAllZero_one_class :
    Nonempty (ResidualQuotient nonconstantAllZero) ∧
    Subsingleton (ResidualQuotient nonconstantAllZero) :=
  ⟨⟨classOf nonconstantAllZero false⟩,
    (quotient_subsingleton_iff nonconstantAllZero).mpr (fun _ _ => True.intro)⟩

theorem nonconstantAllZero_failure_witness :
    ZeroRel nonconstantAllZero false true ∧
    ZeroRel nonconstantAllZero false false ∧
    nonconstantAllZero.delta false false ≠ nonconstantAllZero.delta true false := by
  change True ∧ True ∧ false ≠ true
  decide

theorem nonconstantAllZero_not_exact_descends :
    ¬ BinaryDescends (zeroSetoid nonconstantAllZero) nonconstantAllZero.delta :=
  binary_no_factor_of_witness _ _ nonconstantAllZero_failure_witness.1
    nonconstantAllZero_failure_witness.2.1 nonconstantAllZero_failure_witness.2.2

theorem binary_zeroRel_iff_eq (x y : Bool) : ZeroRel binary x y ↔ x = y := by
  cases x <;> cases y <;> simp [ZeroRel, binary]

theorem binary_nonzero_iff_S2 (x y : Bool) :
    Nonzero binary x y ↔ OmegaCodex.PrimitiveDifference.S2 x y := by
  change (¬ ZeroRel binary x y) ↔ x ≠ y
  rw [binary_zeroRel_iff_eq]

theorem binary_two_classes :
    classOf binary false ≠ classOf binary true ∧
    ∀ q : ResidualQuotient binary, q = classOf binary false ∨ q = classOf binary true := by
  constructor
  · exact (nonzero_iff_classes_ne binary false true).mp (by simp [Nonzero, ZeroRel, binary])
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem binary_exact_descends : BinaryDescends (zeroSetoid binary) binary.delta := by
  apply (binary_descends_iff _ _).mpr
  intro x x' y y' hx hy
  have hx' := (binary_zeroRel_iff_eq x x').mp hx
  have hy' := (binary_zeroRel_iff_eq y y').mp hy
  rw [hx', hy']

theorem rich_zeroRel_classes (x y : Three) :
    ZeroRel rich x y ↔ (x ≠ .two ∧ y ≠ .two) ∨ (x = .two ∧ y = .two) := by
  cases x <;> cases y <;> simp [ZeroRel, rich, richDelta]

theorem rich_two_classes :
    classOf rich .zero ≠ classOf rich .two ∧
    ∀ q : ResidualQuotient rich, q = classOf rich .zero ∨ q = classOf rich .two := by
  constructor
  · exact (nonzero_iff_classes_ne rich .zero .two).mp (by simp [Nonzero, ZeroRel, rich, richDelta])
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inl ((classOf_eq_iff_zeroRel rich .one .zero).mpr (Or.inr rfl))
    · exact Or.inr rfl

theorem rich_failure_witness :
    ZeroRel rich .zero .one ∧ ZeroRel rich .zero .zero ∧
    rich.delta .zero .zero ≠ rich.delta .one .zero := by
  simp [ZeroRel, rich, richDelta]

theorem rich_not_exact_descends : ¬ BinaryDescends (zeroSetoid rich) rich.delta :=
  binary_no_factor_of_witness _ _ rich_failure_witness.1
    rich_failure_witness.2.1 rich_failure_witness.2.2

theorem presentation_inequality_without_class_inequality :
    ∃ x y : Bool, x ≠ y ∧ classOf nonconstantAllZero x = classOf nonconstantAllZero y :=
  ⟨false, true, by decide, (classOf_eq_iff_zeroRel _ _ _).mpr True.intro⟩

theorem same_zeroRel_different_values :
    (∀ x y, ZeroRel constantAllZero x y ↔ ZeroRel nonconstantAllZero x y) ∧
    (∃ x y, constantAllZero.delta x y ≠ nonconstantAllZero.delta x y) :=
  ⟨fun _ _ => Iff.rfl, true, false, by decide⟩

theorem same_zeroRel_different_descent :
    (∀ x y, ZeroRel constantAllZero x y ↔ ZeroRel nonconstantAllZero x y) ∧
    BinaryDescends (zeroSetoid constantAllZero) constantAllZero.delta ∧
    ¬ BinaryDescends (zeroSetoid nonconstantAllZero) nonconstantAllZero.delta :=
  ⟨same_zeroRel_different_values.1,
    constantAllZero_exact_descends, nonconstantAllZero_not_exact_descends⟩

theorem finite_pair_of_reads_does_not_descend :
    UnaryDescends (zeroSetoid nonconstantAllZero) (fun _ : Bool => false) ∧
    ¬ UnaryDescends (zeroSetoid nonconstantAllZero) (fun x : Bool => (false, x)) :=
  pair_of_reads_does_not_descend _ (fun _ : Bool => false) (fun x : Bool => x)
    (fun _ _ _ => rfl) (x := false) (y := true) True.intro (by decide)

/-! Symmetric and irreflexive is strictly weaker than complement-of-equivalence. -/

def isolatedEdge (x y : Three) : Prop :=
  (x = .zero ∧ y = .one) ∨ (x = .one ∧ y = .zero)

theorem isolatedEdge_irrefl : OmegaCodex.PrimitiveDifference.Irrefl isolatedEdge := by
  intro x
  cases x <;> simp [isolatedEdge]

theorem isolatedEdge_symm (x y : Three) : isolatedEdge x y → isolatedEdge y x := by
  cases x <;> cases y <;> simp [isolatedEdge]

theorem isolatedEdge_witness : isolatedEdge .zero .one := Or.inl ⟨rfl, rfl⟩

theorem isolatedEdge_not_zero_complement (K : Kernel Three β) :
    ¬ (∀ x y, isolatedEdge x y ↔ Nonzero K x y) := by
  intro h
  have h01 : Nonzero K .zero .one := (h _ _).mp isolatedEdge_witness
  have h02 : ¬ ¬ ZeroRel K .zero .two := by
    intro hn
    exact (show ¬ isolatedEdge .zero .two by simp [isolatedEdge]) ((h _ _).mpr hn)
  have h21 : ¬ ¬ ZeroRel K .two .one := by
    intro hn
    exact (show ¬ isolatedEdge .two .one by simp [isolatedEdge]) ((h _ _).mpr hn)
  exact h02 (fun e02 => h21 (fun e21 => h01 (@K.zero_trans _ _ _ e02 e21)))

theorem isolatedEdge_not_equivalence_complement :
    ¬ (∃ S : Setoid Three, ∀ x y, isolatedEdge x y ↔ ¬ S.r x y) := by
  rintro ⟨S, h⟩
  exact isolatedEdge_not_zero_complement (fromSetoid S) h

/-! Empty and singleton carriers do not supply a nonzero pair. -/

def emptyKernel : Kernel Empty Bool where
  delta := fun x _ => nomatch x
  Zero := fun v => v = false
  zero_refl := by intro x; cases x
  zero_symm := by intro x; cases x
  zero_trans := by intro x; cases x

def singletonKernel : Kernel Unit Bool where
  delta := fun _ _ => false
  Zero := fun v => v = false
  zero_refl := fun _ => rfl
  zero_symm := fun _ => rfl
  zero_trans := fun _ _ => rfl

theorem empty_quotient :
    Subsingleton (ResidualQuotient emptyKernel) ∧
    ¬ Nonempty (ResidualQuotient emptyKernel) := by
  constructor
  · apply (quotient_subsingleton_iff _).mpr
    intro x
    cases x
  · rintro ⟨q⟩
    refine Quotient.inductionOn q ?_
    intro x
    cases x

theorem singleton_quotient :
    Nonempty (ResidualQuotient singletonKernel) ∧
    Subsingleton (ResidualQuotient singletonKernel) :=
  ⟨⟨classOf singletonKernel ()⟩, (quotient_subsingleton_iff _).mpr (fun _ _ => rfl)⟩

theorem empty_exact_descends : BinaryDescends (zeroSetoid emptyKernel) emptyKernel.delta := by
  apply (binary_descends_iff _ _).mpr
  intro x
  cases x

theorem singleton_exact_descends :
    BinaryDescends (zeroSetoid singletonKernel) singletonKernel.delta :=
  (binary_descends_iff _ _).mpr (fun _ _ _ _ _ _ => rfl)

theorem empty_and_singleton_zero_status :
    ZeroStatusDescends emptyKernel (zeroSetoid emptyKernel) ∧
    ZeroStatusDescends singletonKernel (zeroSetoid singletonKernel) :=
  ⟨zero_status_descends_own _, zero_status_descends_own _⟩

/-! Relabeling uses supplied inverse maps; it never chooses quotient representatives. -/

def relabel (K : Kernel α β) (f : γ → α) : Kernel γ β where
  delta := fun x y => K.delta (f x) (f y)
  Zero := K.Zero
  zero_refl := fun x => K.zero_refl (f x)
  zero_symm := fun {x y} => @K.zero_symm (f x) (f y)
  zero_trans := fun {x y z} => @K.zero_trans (f x) (f y) (f z)

theorem relabel_zeroRel (K : Kernel α β) (f : γ → α) (x y : γ) :
    ZeroRel (relabel K f) x y ↔ ZeroRel K (f x) (f y) := Iff.rfl

theorem relabel_nonzero (K : Kernel α β) (f : γ → α) (x y : γ) :
    Nonzero (relabel K f) x y ↔ Nonzero K (f x) (f y) := Iff.rfl

def relabelQuotientMap (K : Kernel α β) (f : γ → α) :
    ResidualQuotient (relabel K f) → ResidualQuotient K :=
  Quotient.lift (fun x => classOf K (f x))
    (fun _ _ h => Quotient.sound (s := zeroSetoid K) h)

def relabelQuotientInverse (K : Kernel α β) (f : γ → α) (g : α → γ)
    (hfg : ∀ x, f (g x) = x) :
    ResidualQuotient K → ResidualQuotient (relabel K f) :=
  Quotient.lift (fun x => classOf (relabel K f) (g x)) (by
    intro x y h
    apply Quotient.sound
    change ZeroRel K (f (g x)) (f (g y))
    rw [hfg x, hfg y]
    exact h)

theorem relabel_quotient_left_inverse (K : Kernel α β) (f : γ → α) (g : α → γ)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (q : ResidualQuotient (relabel K f)) :
    relabelQuotientInverse K f g hfg (relabelQuotientMap K f q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change classOf (relabel K f) (g (f x)) = classOf (relabel K f) x
  rw [hgf x]

theorem relabel_quotient_right_inverse (K : Kernel α β) (f : γ → α) (g : α → γ)
    (hfg : ∀ x, f (g x) = x) (q : ResidualQuotient K) :
    relabelQuotientMap K f (relabelQuotientInverse K f g hfg q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change classOf K (f (g x)) = classOf K x
  rw [hfg x]

/-- An explicit right inverse already suffices for this preservation comparison. -/
theorem relabel_exact_descends_iff (K : Kernel α β) (f : γ → α) (g : α → γ)
    (hfg : ∀ x, f (g x) = x) :
    BinaryDescends (zeroSetoid (relabel K f)) (relabel K f).delta ↔
    BinaryDescends (zeroSetoid K) K.delta := by
  rw [binary_descends_iff, binary_descends_iff]
  constructor
  · intro h x x' y y' hx hy
    have hx' : ZeroRel (relabel K f) (g x) (g x') := by
      change ZeroRel K (f (g x)) (f (g x'))
      rw [hfg x, hfg x']
      exact hx
    have hy' : ZeroRel (relabel K f) (g y) (g y') := by
      change ZeroRel K (f (g y)) (f (g y'))
      rw [hfg y, hfg y']
      exact hy
    have he := h (g x) (g x') (g y) (g y') hx' hy'
    change K.delta (f (g x)) (f (g y)) = K.delta (f (g x')) (f (g y')) at he
    simpa only [hfg] using he
  · intro h x x' y y' hx hy
    exact h (f x) (f x') (f y) (f y') hx hy

theorem relabel_unary_descends_iff (K : Kernel α β) (f : γ → α) (g : α → γ)
    (hfg : ∀ x, f (g x) = x) (φ : α → η) :
    UnaryDescends (zeroSetoid (relabel K f)) (fun x => φ (f x)) ↔
    UnaryDescends (zeroSetoid K) φ := by
  rw [unary_descends_iff, unary_descends_iff]
  constructor
  · intro h x y hxy
    have hxy' : ZeroRel (relabel K f) (g x) (g y) := by
      change ZeroRel K (f (g x)) (f (g y))
      rw [hfg x, hfg y]
      exact hxy
    simpa only [hfg] using h (g x) (g y) hxy'
  · intro h x y hxy
    exact h (f x) (f y) hxy

/-! A precise structural crosswalk to the existing collapse obstruction. -/

theorem zero_status_refuses_nonzero_identification (K : Kernel α β) (S : Setoid α)
    {x y : α} (hS : S.r x y) (hR : Nonzero K x y) : ¬ ZeroStatusDescends K S :=
  fun h => hR ((zero_status_descends_iff_refines K S).mp h x y hS)

theorem nonzero_collision_violates_irrefl (K : Kernel α β) (c : α → γ)
    {x y : α} (hR : Nonzero K x y) (hc : c x = c y) :
    ¬ OmegaCodex.PrimitiveDifference.Irrefl
      (OmegaCodex.PrimitiveDifference.Push (Nonzero K) c) :=
  OmegaCodex.PrimitiveDifference.identified_witness_violates_irrefl hR c hc

/-! Two stipulated continuations of the very same static quotient. -/

def NoSuccessor {σ : Type u} (step : σ → σ → Prop) (s : σ) : Prop :=
  ∀ t, ¬ step s t

def halted {σ : Type u} : σ → σ → Prop := fun _ _ => False

def identityStep {σ : Type u} : σ → σ → Prop := fun s t => s = t

theorem static_kernel_does_not_determine_terminal (K : Kernel α β)
    (q : ResidualQuotient K) :
    NoSuccessor halted q ∧ identityStep q q ∧ ¬ NoSuccessor identityStep q :=
  ⟨fun _ h => h, rfl, fun h => h q rfl⟩

/-- A failure of unary descent gives a functional obstruction for the quotient report.
Both directions concern the supplied function on this setoid. -/
theorem quotient_obstruction_iff (S : Setoid α) (f : α → γ) (a b : α) :
    Aleph.Obstruction.O (Quotient.mk S) f a b ↔ S.r a b ∧ f a ≠ f b :=
  ⟨fun h => ⟨Quotient.exact h.1, h.2⟩, fun h => ⟨Quotient.sound h.1, h.2⟩⟩

theorem quotient_factors_iff (S : Setoid α) (f : α → γ) :
    Aleph.Obstruction.Factors (Quotient.mk S) f ↔ UnaryCongruent S f :=
  unary_descends_iff S f

/-- With equivalence laws on each comparison, a relational witness is exactly a functional
obstruction on its two quotient reports. The original comparison values need not descend. -/
theorem relWitness_iff_quotient_obstruction {X : Type u} {R : Type v} {Q : Type w} {A : Type z} {B : Type z'}
    (reports : Kernel R A) (needs : Kernel Q B) (pi : X → R) (need : X → Q) (a b : X) :
    Aleph.Obstruction.RelWitness (ZeroRel reports) (ZeroRel needs) pi need a b ↔
      Aleph.Obstruction.O (fun x => classOf reports (pi x)) (fun x => classOf needs (need x)) a b := by
  constructor
  · intro h
    exact ⟨(classOf_eq_iff_zeroRel reports _ _).mpr h.1,
      fun same => h.2 ((classOf_eq_iff_zeroRel needs _ _).mp same)⟩
  · intro h
    exact ⟨(classOf_eq_iff_zeroRel reports _ _).mp h.1,
      fun same => h.2 ((classOf_eq_iff_zeroRel needs _ _).mpr same)⟩

end Aleph.ZeroEquivalence

/-! ## Public theorem axiom census -/

#print axioms Aleph.ZeroEquivalence.binaryFactor_mk
#print axioms Aleph.ZeroEquivalence.binaryFactor_unique
#print axioms Aleph.ZeroEquivalence.binary_descends_iff
#print axioms Aleph.ZeroEquivalence.binary_exact_descends
#print axioms Aleph.ZeroEquivalence.binary_no_factor_of_witness
#print axioms Aleph.ZeroEquivalence.binary_nonzero_iff_S2
#print axioms Aleph.ZeroEquivalence.binary_two_classes
#print axioms Aleph.ZeroEquivalence.binary_zeroRel_iff_eq
#print axioms Aleph.ZeroEquivalence.classOf_eq_iff_zeroRel
#print axioms Aleph.ZeroEquivalence.constantAllZero_exact_descends
#print axioms Aleph.ZeroEquivalence.constantAllZero_one_class
#print axioms Aleph.ZeroEquivalence.deltaFactor_exists_iff_deltaCongruent
#print axioms Aleph.ZeroEquivalence.empty_and_singleton_zero_status
#print axioms Aleph.ZeroEquivalence.empty_exact_descends
#print axioms Aleph.ZeroEquivalence.empty_quotient
#print axioms Aleph.ZeroEquivalence.exact_descends_implies_zero_status
#print axioms Aleph.ZeroEquivalence.exists_nonzero_iff_distinct_classes
#print axioms Aleph.ZeroEquivalence.finite_pair_of_reads_does_not_descend
#print axioms Aleph.ZeroEquivalence.forget_reconstruct_zeroRel
#print axioms Aleph.ZeroEquivalence.four_fixtures_zero_status_descends
#print axioms Aleph.ZeroEquivalence.fromSetoid_exact_descends
#print axioms Aleph.ZeroEquivalence.fromSetoid_zeroRel
#print axioms Aleph.ZeroEquivalence.isolatedEdge_irrefl
#print axioms Aleph.ZeroEquivalence.isolatedEdge_not_equivalence_complement
#print axioms Aleph.ZeroEquivalence.isolatedEdge_not_zero_complement
#print axioms Aleph.ZeroEquivalence.isolatedEdge_symm
#print axioms Aleph.ZeroEquivalence.isolatedEdge_witness
#print axioms Aleph.ZeroEquivalence.pair_of_reads_does_not_descend
#print axioms Aleph.ZeroEquivalence.nonconstantAllZero_failure_witness
#print axioms Aleph.ZeroEquivalence.nonconstantAllZero_not_exact_descends
#print axioms Aleph.ZeroEquivalence.nonconstantAllZero_one_class
#print axioms Aleph.ZeroEquivalence.nonzero_collision_violates_irrefl
#print axioms Aleph.ZeroEquivalence.nonzero_iff_classes_ne
#print axioms Aleph.ZeroEquivalence.nonzero_implies_ne
#print axioms Aleph.ZeroEquivalence.nonzero_irrefl
#print axioms Aleph.ZeroEquivalence.nonzero_symm
#print axioms Aleph.ZeroEquivalence.pair_descends_iff
#print axioms Aleph.ZeroEquivalence.presentation_inequality_without_class_inequality
#print axioms Aleph.ZeroEquivalence.quotient_factors_iff
#print axioms Aleph.ZeroEquivalence.quotient_obstruction_iff
#print axioms Aleph.ZeroEquivalence.quotient_subsingleton_iff
#print axioms Aleph.ZeroEquivalence.relWitness_iff_quotient_obstruction
#print axioms Aleph.ZeroEquivalence.relabel_exact_descends_iff
#print axioms Aleph.ZeroEquivalence.relabel_nonzero
#print axioms Aleph.ZeroEquivalence.relabel_quotient_left_inverse
#print axioms Aleph.ZeroEquivalence.relabel_quotient_right_inverse
#print axioms Aleph.ZeroEquivalence.relabel_unary_descends_iff
#print axioms Aleph.ZeroEquivalence.relabel_zeroRel
#print axioms Aleph.ZeroEquivalence.rich_failure_witness
#print axioms Aleph.ZeroEquivalence.rich_not_exact_descends
#print axioms Aleph.ZeroEquivalence.rich_two_classes
#print axioms Aleph.ZeroEquivalence.rich_zeroRel_classes
#print axioms Aleph.ZeroEquivalence.same_zeroRel_different_descent
#print axioms Aleph.ZeroEquivalence.same_zeroRel_different_values
#print axioms Aleph.ZeroEquivalence.singleton_exact_descends
#print axioms Aleph.ZeroEquivalence.singleton_quotient
#print axioms Aleph.ZeroEquivalence.static_kernel_does_not_determine_terminal
#print axioms Aleph.ZeroEquivalence.unaryFactor_mk
#print axioms Aleph.ZeroEquivalence.unaryFactor_unique
#print axioms Aleph.ZeroEquivalence.unary_descends_iff
#print axioms Aleph.ZeroEquivalence.unary_no_factor_of_witness
#print axioms Aleph.ZeroEquivalence.zeroRel_equivalence
#print axioms Aleph.ZeroEquivalence.zeroRel_ofComparison
#print axioms Aleph.ZeroEquivalence.zero_status_descends_iff_refines
#print axioms Aleph.ZeroEquivalence.zero_status_descends_own
#print axioms Aleph.ZeroEquivalence.zero_status_refuses_nonzero_identification

namespace ObsDescent

open Aleph.ZeroEquivalence

universe u v w

variable {X : Type u} {R : Type v} {Y : Type w}

abbrev ClassConstant (O : Kernel X R) (f : X → Y) :=
  UnaryCongruent (zeroSetoid O) f

abbrev descend (O : Kernel X R) (f : X → Y) (h : ClassConstant O f) :=
  unaryFactor (zeroSetoid O) f h

theorem descend_exists_iff (O : Kernel X R) (f : X → Y) :
    (∃ F : ResidualQuotient O → Y, ∀ x, F (classOf O x) = f x) ↔ ClassConstant O f :=
  unary_descends_iff (zeroSetoid O) f

theorem descend_unique (O : Kernel X R) (f : X → Y)
    (F G : ResidualQuotient O → Y)
    (hF : ∀ x, F (classOf O x) = f x)
    (hG : ∀ x, G (classOf O x) = f x) : F = G :=
  funext fun q => Quotient.inductionOn q fun x => (hF x).trans (hG x).symm

end ObsDescent

namespace Aleph.ZeroEquivalence

universe u1 v1 w1 z1

/-- Exact match between `Aleph.Obstruction.ReportKernel` and `zeroSetoid (kernelObs view)`. -/
theorem realizedReportFiber_eq_residualQuotient {X : Type u1} {R : Type v1}
    (view : X → R) :
    Aleph.Obstruction.ReportKernel view = zeroSetoid (kernelObs view) :=
  rfl

/-- Quotient universal equivalence (coequalizer bijection): maps out of
`ResidualQuotient K` correspond bijectively to `zeroSetoid K`-congruent maps out of `α`. -/
structure QuotientUniversalEquiv {α : Type u1} {β : Type v1} (K : Kernel.{u1, v1} α β) (Y : Type w1) where
  toCongruent : (ResidualQuotient K → Y) → { f : α → Y // UnaryCongruent (zeroSetoid K) f }
  toDescended : { f : α → Y // UnaryCongruent (zeroSetoid K) f } → (ResidualQuotient K → Y)
  left_inv : ∀ F, toDescended (toCongruent F) = F
  right_inv : ∀ f, toCongruent (toDescended f) = f

def quotient_universal_equiv {α : Type u1} {β : Type v1} (K : Kernel.{u1, v1} α β) (Y : Type w1) :
    QuotientUniversalEquiv K Y where
  toCongruent F := ⟨fun x => F (classOf K x),
    fun _ _ h => congrArg F (Quotient.sound h)⟩
  toDescended f := unaryFactor (zeroSetoid K) f.1 f.2
  left_inv F := (unaryFactor_unique (zeroSetoid K) (fun x => F (classOf K x)) _ F (fun _ => rfl)).symm
  right_inv f := Subtype.ext rfl

/-- Contravariant functoriality of `relabel` (identity law). -/
theorem relabel_id {α : Type u1} {β : Type v1} (K : Kernel.{u1, v1} α β) : relabel K id = K := by
  cases K; rfl

/-- Contravariant functoriality of `relabel` (composition law). -/
theorem relabel_comp {α : Type u1} {β : Type v1} {γ : Type w1} {η : Type z1}
    (K : Kernel.{u1, v1} α β) (f : γ → α) (g : η → γ) :
    relabel (relabel K f) g = relabel K (f ∘ g) :=
  rfl

/-- Functoriality of `relabelQuotientMap` (identity law). -/
theorem relabelQuotientMap_id {α : Type u1} {β : Type v1} (K : Kernel.{u1, v1} α β)
    (q : ResidualQuotient K) :
    relabelQuotientMap K id q = q :=
  Quotient.inductionOn q fun _ => rfl

/-- Functoriality of `relabelQuotientMap` (composition law). -/
theorem relabelQuotientMap_comp {α : Type u1} {β : Type v1} {γ : Type w1} {η : Type z1}
    (K : Kernel.{u1, v1} α β)
    (f : γ → α) (g : η → γ) (q : ResidualQuotient (relabel K (f ∘ g))) :
    relabelQuotientMap K (f ∘ g) q =
      relabelQuotientMap K f (relabelQuotientMap (relabel K f) g q) :=
  Quotient.inductionOn q fun _ => rfl

#print axioms realizedReportFiber_eq_residualQuotient
#print axioms quotient_universal_equiv
#print axioms relabel_id
#print axioms relabel_comp
#print axioms relabelQuotientMap_id
#print axioms relabelQuotientMap_comp

end Aleph.ZeroEquivalence

/-! ## Public theorem axiom census -/

#print axioms Aleph.ZeroEquivalence.kernel_zeroRel
#print axioms ObsDescent.descend_exists_iff
#print axioms ObsDescent.descend_unique
