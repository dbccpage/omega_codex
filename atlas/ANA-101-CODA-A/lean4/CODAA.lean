namespace Coda

universe u v w

def Factors {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (p x) = q x

def FiberConstant {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∀ x y, p x = p y → q x = q y

theorem factor_implies_constant {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} (h : Factors p q) : FiberConstant p q := by
  obtain ⟨g, hg⟩ := h
  intro x y hxy
  rw [← hg x, ← hg y, hxy]

theorem collision_obstructs_factor {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} {x y : X}
    (same : p x = p y) (different : q x ≠ q y) : ¬ Factors p q := by
  intro h
  exact different (factor_implies_constant h x y same)

end Coda


namespace CodaA

set_option linter.unusedVariables false

universe u v

/-- Additive commutative group structure. -/
class AddCommGroup (V : Type u) extends Add V, Neg V, Sub V, Zero V where
  add_assoc : ∀ a b c : V, (a + b) + c = a + (b + c)
  zero_add : ∀ a : V, 0 + a = a
  add_zero : ∀ a : V, a + 0 = a
  add_left_neg : ∀ a : V, -a + a = 0
  add_comm : ∀ a b : V, a + b = b + a
  sub_eq_add_neg : ∀ a b : V, a - b = a + -b

variable {V : Type u} [AddCommGroup V]

theorem add_right_neg (a : V) : a + -a = 0 := by
  rw [AddCommGroup.add_comm, AddCommGroup.add_left_neg]

theorem neg_zero : (-0 : V) = 0 := by
  have h : -(0 : V) + 0 = 0 := AddCommGroup.add_left_neg (0 : V)
  rw [AddCommGroup.add_zero] at h
  exact h

theorem sub_self (a : V) : a - a = 0 := by
  rw [AddCommGroup.sub_eq_add_neg, add_right_neg]

theorem sub_zero (a : V) : a - 0 = a := by
  rw [AddCommGroup.sub_eq_add_neg, neg_zero, AddCommGroup.add_zero]

theorem zero_sub (a : V) : 0 - a = -a := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.zero_add]

theorem neg_neg (a : V) : -(-a) = a := by
  have h : -(-a) + -a = 0 := AddCommGroup.add_left_neg (-a)
  have h2 : (-(-a) + -a) + a = 0 + a := by rw [h]
  rw [AddCommGroup.add_assoc, AddCommGroup.add_left_neg, AddCommGroup.add_zero, AddCommGroup.zero_add] at h2
  exact h2

theorem add_left_cancel {a b c : V} (h : a + b = a + c) : b = c := by
  have h2 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← AddCommGroup.add_assoc, ← AddCommGroup.add_assoc, AddCommGroup.add_left_neg, AddCommGroup.zero_add, AddCommGroup.zero_add] at h2
  exact h2

theorem add_right_cancel {a b c : V} (h : b + a = c + a) : b = c := by
  rw [AddCommGroup.add_comm b a, AddCommGroup.add_comm c a] at h
  exact add_left_cancel h

theorem neg_add (a b : V) : -(a + b) = -b + -a := by
  apply add_right_cancel (a := a + b)
  rw [AddCommGroup.add_left_neg]
  rw [AddCommGroup.add_assoc (-b) (-a) (a + b)]
  rw [← AddCommGroup.add_assoc (-a) a b]
  rw [AddCommGroup.add_left_neg, AddCommGroup.zero_add, AddCommGroup.add_left_neg]

theorem sub_add_cancel (a b : V) : a - b + b = a := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.add_assoc, AddCommGroup.add_left_neg, AddCommGroup.add_zero]

theorem add_sub_cancel (a b : V) : a + b - b = a := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.add_assoc, add_right_neg, AddCommGroup.add_zero]

theorem sub_eq_zero_iff {a b : V} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h2 : a - b + b = 0 + b := by rw [h]
    rw [sub_add_cancel, AddCommGroup.zero_add] at h2
    exact h2
  · intro h
    rw [h, sub_self]

/-- Linear map between additive commutative groups. -/
structure LinearMap (V : Type u) (W : Type v) [AddCommGroup V] [AddCommGroup W] where
  toFun : V → W
  map_add : ∀ x y : V, toFun (x + y) = toFun x + toFun y

instance {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] :
    CoeFun (LinearMap V W) (fun _ => V → W) where
  coe f := f.toFun

theorem map_zero {V W : Type _} [AddCommGroup V] [AddCommGroup W] (f : LinearMap V W) :
    f 0 = 0 := by
  have h1 : f 0 = f 0 + f 0 := by
    have h := f.map_add 0 0
    rw [AddCommGroup.add_zero] at h
    exact h
  have h2 := congrArg (· + -(f 0)) h1
  rw [add_right_neg, AddCommGroup.add_assoc, add_right_neg, AddCommGroup.add_zero] at h2
  exact h2.symm

theorem map_neg {V W : Type _} [AddCommGroup V] [AddCommGroup W] (f : LinearMap V W) (x : V) :
    f (-x) = -f x := by
  apply add_right_cancel (a := f x)
  rw [← f.map_add, AddCommGroup.add_left_neg, map_zero, AddCommGroup.add_left_neg]

theorem map_sub {V W : Type _} [AddCommGroup V] [AddCommGroup W] (f : LinearMap V W) (x y : V) :
    f (x - y) = f x - f y := by
  rw [AddCommGroup.sub_eq_add_neg, f.map_add, map_neg, AddCommGroup.sub_eq_add_neg]

/-- Definition A-D1: Residual of a linear map. -/
def residual (C : LinearMap V V) (x : V) : V :=
  x - C x

theorem decomposition (C : LinearMap V V) (x : V) :
    x = C x + residual C x := by
  dsimp [residual]
  rw [AddCommGroup.add_comm (C x) (x - C x)]
  rw [sub_add_cancel]

/-- Theorem A-T1: Residual zero iff fixed. -/
theorem residual_zero_iff (C : LinearMap V V) (x : V) :
    residual C x = 0 ↔ C x = x := by
  dsimp [residual]
  rw [sub_eq_zero_iff (a := x) (b := C x)]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Theorem A-T2: Leftover in kernel for projection. -/
theorem residual_in_kernel (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) : C (residual C x) = 0 := by
  dsimp [residual]
  rw [map_sub, hC, sub_self]

/-- Theorem A-T3: Residual operator idempotent for projection. -/
theorem residual_idempotent (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) :
    residual C (residual C x) = residual C x := by
  change residual C x - C (residual C x) = residual C x
  rw [residual_in_kernel C hC x, sub_zero]

/-- Theorem A-T4: Image of projection equals fixed set. -/
theorem range_fixed_iff (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) : (∃ y, x = C y) ↔ C x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact hC y
  · intro h
    exact ⟨x, h.symm⟩

/-- Direct sum splitting existence: every x in V decomposes into im(C) and ker(C). -/
theorem direct_sum_decomposition (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V) :
    x = C x + residual C x ∧ (∃ y, C x = C y) ∧ C (residual C x) = 0 := by
  refine ⟨decomposition C x, ⟨x, rfl⟩, residual_in_kernel C hC x⟩

/-- Direct sum splitting uniqueness: im(C) and ker(C) intersect only at 0. -/
theorem direct_sum_unique (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x : V)
    (u v : V) (hu : ∃ y, u = C y) (hv : C v = 0) (hx : x = u + v) :
    u = C x ∧ v = residual C x := by
  rcases hu with ⟨y, rfl⟩
  have hCu : C (C y) = C y := hC y
  have h1 : C x = C (C y + v) := by rw [hx]
  rw [C.map_add, hCu, hv, AddCommGroup.add_zero] at h1
  have hu_eq : C y = C x := h1.symm
  have hv_eq : residual C x = v := by
    dsimp [residual]
    rw [hx]
    rw [C.map_add, hCu, hv, AddCommGroup.add_zero]
    rw [AddCommGroup.add_comm (C y) v, add_sub_cancel]
  exact ⟨hu_eq, hv_eq.symm⟩

/-- Theorem A-T5: Commuting linear map transports residuals. -/
theorem residual_transport {W : Type v} [AddCommGroup W]
    (C : LinearMap V V) (D : LinearMap W W) (T : LinearMap V W)
    (hcomm : ∀ x, T (C x) = D (T x)) (x : V) :
    T (residual C x) = residual D (T x) := by
  dsimp [residual]
  rw [map_sub, hcomm]

theorem sub_diff_eq_diff_sub (a b c d : V) :
    (a - b = c - d) ↔ (a - c = b - d) := by
  constructor
  · intro h
    have h1 : a - b + b = c - d + b := by rw [h]
    rw [sub_add_cancel] at h1
    have h2 : a - c = (c - d + b) - c := by rw [h1]
    rw [AddCommGroup.sub_eq_add_neg (c - d + b) c] at h2
    rw [AddCommGroup.sub_eq_add_neg c d] at h2
    rw [AddCommGroup.add_assoc (c + -d) b (-c)] at h2
    rw [AddCommGroup.add_comm b (-c)] at h2
    rw [← AddCommGroup.add_assoc (c + -d) (-c) b] at h2
    rw [AddCommGroup.add_comm c (-d)] at h2
    rw [AddCommGroup.add_assoc (-d) c (-c)] at h2
    rw [add_right_neg, AddCommGroup.add_zero] at h2
    rw [AddCommGroup.add_comm (-d) b] at h2
    rw [← AddCommGroup.sub_eq_add_neg] at h2
    exact h2
  · intro h
    have h1 : a - c + c = b - d + c := by rw [h]
    rw [sub_add_cancel] at h1
    have h2 : a - b = (b - d + c) - b := by rw [h1]
    rw [AddCommGroup.sub_eq_add_neg (b - d + c) b] at h2
    rw [AddCommGroup.sub_eq_add_neg b d] at h2
    rw [AddCommGroup.add_assoc (b + -d) c (-b)] at h2
    rw [AddCommGroup.add_comm c (-b)] at h2
    rw [← AddCommGroup.add_assoc (b + -d) (-b) c] at h2
    rw [AddCommGroup.add_comm b (-d)] at h2
    rw [AddCommGroup.add_assoc (-d) b (-b)] at h2
    rw [add_right_neg, AddCommGroup.add_zero] at h2
    rw [AddCommGroup.add_comm (-d) c] at h2
    rw [← AddCommGroup.sub_eq_add_neg] at h2
    exact h2

/-- Theorem A-T6: Residual classes match the cokernel. -/
theorem quotient_residual_iff (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) (x y : V) :
    (∃ z, x - y = C z) ↔ residual C x = residual C y := by
  constructor
  · rintro ⟨z, hz⟩
    have hz_fixed : C (x - y) = x - y := by
      rw [hz, hC]
    rw [map_sub] at hz_fixed
    dsimp [residual]
    have hsw : (x - C x = y - C y) ↔ (x - y = C x - C y) := sub_diff_eq_diff_sub x (C x) y (C y)
    exact hsw.mpr hz_fixed.symm
  · intro h
    dsimp [residual] at h
    have hsw : (x - y = C x - C y) := (sub_diff_eq_diff_sub x (C x) y (C y)).mp h
    rw [← map_sub] at hsw
    exact ⟨x - y, hsw⟩

/-- Submodule (subgroup) definition. -/
structure Submodule (V : Type u) [AddCommGroup V] where
  carrier : V → Prop
  zero_mem : carrier 0
  add_mem : ∀ {x y}, carrier x → carrier y → carrier (x + y)
  neg_mem : ∀ {x}, carrier x → carrier (-x)

def QuotientRel (R : Submodule V) (x y : V) : Prop :=
  R.carrier (x - y)

def Quotient (R : Submodule V) : Type u :=
  Quot (QuotientRel R)

def quotientMap (R : Submodule V) : V → Quotient R :=
  Quot.mk (QuotientRel R)

/-- Theorem A-T7: Quotient universal property (unique factorization). -/
theorem quotient_universal {W : Type v} [AddCommGroup W]
    (R : Submodule V) (f : LinearMap V W) (hf : ∀ x, R.carrier x → f x = 0) :
    ∃ g : Quotient R → W, (∀ x : V, g (quotientMap R x) = f x) ∧
      (∀ g' : Quotient R → W, (∀ x : V, g' (quotientMap R x) = f x) → g' = g) := by
  have hwell : ∀ x y, QuotientRel R x y → f x = f y := by
    intro x y hxy
    dsimp [QuotientRel] at hxy
    have hzero := hf (x - y) hxy
    rw [map_sub] at hzero
    exact sub_eq_zero_iff.mp hzero
  let g : Quotient R → W := Quot.lift f hwell
  refine ⟨g, by intro x; rfl, ?_⟩
  intro g' hg'
  ext q
  induction q using Quot.ind with
  | mk x => exact hg' x

/-- Image submodule of a linear endomorphism. -/
def imageSubmodule (C : LinearMap V V) : Submodule V where
  carrier x := ∃ y, x = C y
  zero_mem := ⟨0, (map_zero C).symm⟩
  add_mem := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (C.map_add a b).symm⟩
  neg_mem := by
    rintro x ⟨a, rfl⟩
    exact ⟨-a, (map_neg C a).symm⟩

/-- Section 4: Induced residual section of the quotient map. -/
theorem quotient_section (C : LinearMap V V)
    (hC : ∀ y, C (C y) = C y) :
    ∃ s : Quotient (imageSubmodule C) → V,
      (∀ x, s (quotientMap (imageSubmodule C) x) = residual C x) ∧
      (∀ q, quotientMap (imageSubmodule C) (s q) = q) ∧
      (∀ q, C (s q) = 0) := by
  have hwell : ∀ x y, QuotientRel (imageSubmodule C) x y → residual C x = residual C y := by
    intro x y hxy
    dsimp [QuotientRel, imageSubmodule] at hxy
    exact (quotient_residual_iff C hC x y).mp hxy
  let s : Quotient (imageSubmodule C) → V := Quot.lift (residual C) hwell
  refine ⟨s, by intro x; rfl, ?_, ?_⟩
  · intro q
    induction q using Quot.ind with
    | mk x =>
      dsimp [s]
      apply Quot.sound
      dsimp [QuotientRel, imageSubmodule]
      refine ⟨-x, ?_⟩
      dsimp [residual]
      rw [AddCommGroup.sub_eq_add_neg (x - C x) x]
      rw [AddCommGroup.sub_eq_add_neg x (C x)]
      rw [AddCommGroup.add_assoc x (-C x) (-x)]
      rw [AddCommGroup.add_comm (-C x) (-x)]
      rw [← AddCommGroup.add_assoc x (-x) (-C x)]
      rw [add_right_neg, AddCommGroup.zero_add]
      exact (map_neg C x).symm
  · intro q
    induction q using Quot.ind with
    | mk x =>
      dsimp [s]
      exact residual_in_kernel C hC x

/-- Authority terminal evidence produced by Omega_A finite descent. -/
structure AuthEvidence where
  packetId : String
  terminalizerId : String
  replayable : Bool := true
  deriving Repr, DecidableEq

/-- Living CODA-A 5-case residual taxonomy (GTLA-01). -/
inductive ResidualTerminal where
  | closureAbsorbed
  | closedResidual  -- The Anomalon Terminal
  | openResidual
  | liftRequired
  | refusedClosure
  deriving Repr, DecidableEq

/-- Anomalon is the ClosedResidual class, not the whole taxonomy. -/
def IsAnomalon : ResidualTerminal → Prop
  | .closedResidual => True
  | _ => False

/-- The global terminal type: authority evidence ⊕ residual taxonomy.
    Constructed disjoint: inl carries AuthEvidence, inr carries ResidualTerminal. -/
inductive Terminal where
  | auth (evidence : AuthEvidence)
  | residual (outcome : ResidualTerminal)
  deriving Repr, DecidableEq

/-- Authority predicate: terminal lies in the auth summand and carries replayable evidence. -/
def IsAuth : Terminal → Prop
  | .auth evidence => evidence.replayable = true
  | .residual _ => False

/-- Residual terminalizer output: lands in the disjoint residual summand. -/
def residualTerminal (r : ResidualTerminal) : Terminal := Terminal.residual r

/-- GTLA-14 / GTLA-03: No residual terminal is an authority terminal. -/
theorem residual_not_auth (r : ResidualTerminal) : ¬ IsAuth (residualTerminal r) := by
  intro h
  contradiction

/-- A GTLA object carries two independent readings:
    1. residualClosure: Option ResidualTerminal (none = absorbed, some r = residual exposed)
    2. descentClassifier: Terminal -/
structure GtlaObject where
  residualClosure : Option ResidualTerminal
  descentClassifier : Terminal
  deriving Repr

/-- Object exposes a residual. -/
def HasResidual (X : GtlaObject) : Prop := ∃ r, X.residualClosure = some r

/-- Object-level authority: descentClassifier lands in Auth. -/
def ObjAuth (X : GtlaObject) : Prop := IsAuth X.descentClassifier

/-- Independence is real: co-carrying (residue AND authority) is representable. -/
theorem coCarrying_representable : ∃ X : GtlaObject, HasResidual X ∧ ObjAuth X :=
  ⟨{ residualClosure := some .closedResidual
   , descentClassifier := Terminal.auth ⟨"p1", "tau1", true⟩ },
   ⟨.closedResidual, rfl⟩,
   rfl⟩

/-- Concrete pure-residual toy object: exposed residual with residual descent classifier. -/
def anomalonToy : GtlaObject :=
  { residualClosure := some .closedResidual
  , descentClassifier := residualTerminal .closedResidual }

theorem anomalonToy_hasResidual : HasResidual anomalonToy :=
  ⟨.closedResidual, rfl⟩

theorem anomalonToy_no_auth : ¬ ObjAuth anomalonToy :=
  residual_not_auth .closedResidual

theorem closedResidual_is_anomalon : IsAnomalon .closedResidual := trivial

theorem openResidual_is_not_anomalon : ¬ IsAnomalon .openResidual := by
  intro h
  contradiction

theorem closureAbsorbed_is_not_anomalon : ¬ IsAnomalon .closureAbsorbed := by
  intro h
  contradiction

theorem liftRequired_is_not_anomalon : ¬ IsAnomalon .liftRequired := by
  intro h
  contradiction

theorem refusedClosure_is_not_anomalon : ¬ IsAnomalon .refusedClosure := by
  intro h
  contradiction

/-- Toy identity-only homs. Not a declared category; serves to test initiality. -/
inductive ToyDiscreteHom : ResidualTerminal → ResidualTerminal → Prop where
  | id : (t : ResidualTerminal) → ToyDiscreteHom t t

theorem toy_discrete_hom_no_anomalon_to_open :
    ToyDiscreteHom .closedResidual .openResidual → False := by
  intro h
  cases h

theorem toy_discrete_hom_not_initial :
    ¬ (∀ t, ToyDiscreteHom .closedResidual t) := by
  intro h
  exact toy_discrete_hom_no_anomalon_to_open (h .openResidual)

/-- Initiality status for the living taxonomy: OPEN. -/
inductive InitialityStatus where
  | openStatus
  | shownInitial
  | shownNotInitial
  deriving Repr, DecidableEq

def anomalonInitiality : InitialityStatus := .openStatus

theorem anomalon_initiality_not_shown :
    anomalonInitiality ≠ InitialityStatus.shownInitial := by
  intro h
  cases h

theorem anomalon_initiality_not_shown_negative :
    anomalonInitiality ≠ InitialityStatus.shownNotInitial := by
  intro h
  cases h
  
/-- A dependent family attempting to extract authority from residual terminals. -/
def AuthExtractor : Prop := ∀ r : ResidualTerminal, IsAuth (residualTerminal r)

/-- Emptiness of authority extractor at any declared residual terminal. -/
theorem nat_residual_auth_empty (r0 : ResidualTerminal) : AuthExtractor → False := by
  intro α
  exact residual_not_auth r0 (α r0)

/-- Since the residual layer is concretely inhabited, no authority extractor exists. -/
theorem authExtractor_empty : AuthExtractor → False := by
  intro α
  exact residual_not_auth .closedResidual (α .closedResidual)

/-- Authority is only reachable via finite descent evidence in the auth summand. -/
theorem authority_only_via_evidence (t : Terminal) (h : IsAuth t) :
    ∃ e : AuthEvidence, t = Terminal.auth e := by
  cases t with
  | auth e => exact ⟨e, rfl⟩
  | residual r => contradiction

/-- Pure-residual existence in the toy type (axiom-free). -/
theorem anomalon_toy_exists : ∃ X : GtlaObject, HasResidual X ∧ ¬ ObjAuth X :=
  ⟨anomalonToy, anomalonToy_hasResidual, anomalonToy_no_auth⟩

/-- Toy firewall — axiom-free: residual possession alone does not imply object-level authority. -/
theorem firewall_toy : ¬ (∀ X : GtlaObject, HasResidual X → ObjAuth X) := by
  intro α
  exact anomalonToy_no_auth (α anomalonToy anomalonToy_hasResidual)
  
/-- **TOY ANOMALON EXISTENCE — constructible pure-residual witness.**
    In this declared finite taxonomy, a genuine pure-residual object exists:
    typed residue that is NOT authority-bearing, witnessed by `anomalonToy`. -/
theorem toy_anomalon_exists : ∃ X : GtlaObject, HasResidual X ∧ ¬ ObjAuth X :=
  ⟨anomalonToy, anomalonToy_hasResidual, anomalonToy_no_auth⟩

/-- **Taxonomy Authority Firewall — derived from the constructible `toy_anomalon_exists` witness.**
    Residual possession alone does not imply object-level authority, the toy anomalon being an explicit counterexample.
    `#print axioms` shows standard Lean axioms only (`propext`, `Quot.sound`). -/
theorem firewall_from_toy_anomalon :
    ¬ (∀ X : GtlaObject, HasResidual X → ObjAuth X) := by
  intro α
  obtain ⟨X, hres, hno⟩ := toy_anomalon_exists
  exact hno (α X hres)


end CodaA
