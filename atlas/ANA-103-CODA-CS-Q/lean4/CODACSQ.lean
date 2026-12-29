namespace Coda.CSQ

set_option linter.unusedVariables false
set_option warn.classDefReducibility false

/-- Fiber constancy: equal profiles imply equal query values. -/
def FiberConstant {X P Y : Type _} (p : X → P) (q : X → Y) : Prop :=
  ∀ x y : X, p x = p y → q x = q y

/-- Total profile factorization: q = g ∘ p for some g : P → Y. -/
def Factors {X P Y : Type _} (p : X → P) (q : X → Y) : Prop :=
  ∃ g : P → Y, ∀ x : X, g (p x) = q x

/-- Bundled realized image point: a profile value with an explicit domain witness. -/
structure ImagePoint {X P : Type _} (p : X → P) where
  val : P
  witness : X
  eq : p witness = val

/-- Canonical injection from domain element to ImagePoint. -/
def imagePointOf {X P : Type _} (p : X → P) (x : X) : ImagePoint p :=
  ⟨p x, x, rfl⟩

/-- Factorization predicate on the realized image of p. -/
def ImageFactor {X P Y : Type _} (p : X → P) (q : X → Y) (g : ImagePoint p → Y) : Prop :=
  (∀ x : X, g (imagePointOf p x) = q x) ∧
  (∀ p₁ p₂ : ImagePoint p, p₁.val = p₂.val → g p₁ = g p₂)

/--
CSQ-T1: A query factors through the profile on the realized image
if and only if it is fiber constant.
-/
theorem exact_on_image {X P Y : Type _} (p : X → P) (q : X → Y) :
    (∃ g : ImagePoint p → Y, ImageFactor p q g) ↔ FiberConstant p q := by
  constructor
  · rintro ⟨g, hg1, hg2⟩ x y same
    calc
      q x = g (imagePointOf p x) := (hg1 x).symm
      _ = g (imagePointOf p y) := hg2 (imagePointOf p x) (imagePointOf p y) same
      _ = q y := hg1 y
  · intro hfc
    refine ⟨fun pt => q pt.witness, ?_, ?_⟩
    · intro x; rfl
    · intro p₁ p₂ h_val
      apply hfc
      calc
        p p₁.witness = p₁.val := p₁.eq
        _ = p₂.val := h_val
        _ = p p₂.witness := p₂.eq.symm

/-- Image factors recovering the same query are equal, including explicit witness carriers. -/
theorem image_factor_unique {X P Y : Type _} (p : X → P) (q : X → Y)
    (g h : ImagePoint p → Y) (hg : ImageFactor p q g) (hh : ImageFactor p q h) :
    g = h := by
  funext pt
  calc
    g pt = g (imagePointOf p pt.witness) := hg.2 pt _ pt.eq.symm
    _ = q pt.witness := hg.1 _
    _ = h (imagePointOf p pt.witness) := (hh.1 _).symm
    _ = h pt := hh.2 _ pt pt.eq

/-- Abstract distance structure. -/
class Dist (Y : Type _) (D : outParam (Type _)) where
  dist : Y → Y → D

/-- Abstract pseudometric structure on Y over an ordered commutative carrier D. -/
class PseudoMetricSpace (Y : Type _) (D : outParam (Type _)) [Add D] [LE D] extends Dist Y D where
  dist_comm : ∀ a b : Y, dist a b = dist b a
  dist_triangle : ∀ a b c : Y, dist a c ≤ dist a b + dist b c
  add_le_add : ∀ {a b c d : D}, a ≤ b → c ≤ d → a + c ≤ b + d
  le_trans : ∀ {a b c : D}, a ≤ b → b ≤ c → a ≤ c

/-- Metric space structure adding separation axiom: dist a b = zero → a = b. -/
class MetricSpace (Y : Type _) (D : outParam (Type _)) [Add D] [LE D] extends PseudoMetricSpace Y D where
  zero : D
  zero_add : zero + zero = zero
  dist_nonneg : ∀ a b : Y, zero ≤ dist a b
  le_antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b
  eq_of_dist_zero : ∀ a b : Y, dist a b = zero → a = b

/--
CSQ-T2: Approximate decoder collision bound.
If g achieves uniform error ε on evaluated points, collisions in p have distance ≤ 2ε.
-/
theorem approximate_collision_bound {X P Y D : Type _} [Add D] [LE D] [M : PseudoMetricSpace Y D]
    (p : X → P) (q : X → Y) (g : P → Y) (epsilon : D)
    (bound : ∀ x, M.dist (q x) (g (p x)) ≤ epsilon)
    {x y : X} (same : p x = p y) : M.dist (q x) (q y) ≤ epsilon + epsilon := by
  have tri := M.dist_triangle (q x) (g (p x)) (q y)
  have hy : M.dist (g (p x)) (q y) ≤ epsilon := by
    rw [same, M.dist_comm]
    exact bound y
  have hx := bound x
  have h_add := M.add_le_add hx hy
  exact M.le_trans tri h_add

/--
CSQ-T2 Metric Corollary:
When the target satisfies the metric separation axiom and ε = 0,
zero decoder error implies exact value equality q(x) = q(y).
-/
theorem metric_zero_error_implies_equality {X P Y D : Type _} [Add D] [LE D]
    [M : MetricSpace Y D]
    (p : X → P) (q : X → Y) (g : P → Y)
    (bound : ∀ x, M.dist (q x) (g (p x)) ≤ M.zero)
    {x y : X} (same : p x = p y) : q x = q y := by
  have h_bound := approximate_collision_bound p q g M.zero bound same
  rw [M.zero_add] at h_bound
  have h_nonneg := M.dist_nonneg (q x) (q y)
  have h_dist_zero : M.dist (q x) (q y) = M.zero := M.le_antisymm h_bound h_nonneg
  exact M.eq_of_dist_zero (q x) (q y) h_dist_zero

/-- Canonical indiscrete pseudometric on any type Y. -/
def IndiscretePseudoMetric (Y : Type _) : PseudoMetricSpace Y Nat where
  dist := fun _ _ => 0
  dist_comm := fun _ _ => rfl
  dist_triangle := fun _ _ _ => Nat.le_refl 0
  add_le_add := fun hab hcd => Nat.add_le_add hab hcd
  le_trans := fun hab hbc => Nat.le_trans hab hbc

/--
CSQ-T2 Pseudometric Countermodel (B1):
In an indiscrete pseudometric space, zero decoder error (ε = 0) does NOT imply
value equality q(x) = q(y) without metric separation.
-/
theorem pseudometric_zero_error_does_not_imply_equality :
    ∃ (X P Y : Type) (M : PseudoMetricSpace Y Nat) (p : X → P) (q : X → Y) (g : P → Y),
      (∀ x, M.dist (q x) (g (p x)) ≤ 0) ∧
      (∃ x y, p x = p y ∧ q x ≠ q y) := by
  refine ⟨Bool, Unit, Bool, IndiscretePseudoMetric Bool, fun _ => (), id, fun _ => false, ?_, ?_⟩
  · intro x; exact Nat.le_refl 0
  · refine ⟨false, true, rfl, ?_⟩
    intro h; cases h

/--
CSQ-T3: Lipschitz access bounds query error by sample resolution.
-/
theorem lipschitz_access {X Y D : Type _} [LE D]
    (distX : X → X → D) (distY : Y → Y → D)
    (scale : D → D) (mono : ∀ {a b : D}, a ≤ b → scale a ≤ scale b)
    (le_trans : ∀ {a b c : D}, a ≤ b → b ≤ c → a ≤ c)
    (q : X → Y)
    (lip : ∀ a b : X, distY (q a) (q b) ≤ scale (distX a b))
    (x a : X) (epsilon : D) (h : distX x a ≤ epsilon) :
    distY (q x) (q a) ≤ scale epsilon := by
  have h1 := lip x a
  have h2 := mono h
  exact le_trans h1 h2

/-- Three-point domain modeling {0, 1, 1/2}. -/
inductive Point3
  | p0
  | p1
  | pMid
  deriving DecidableEq

def endpoint_profile (f : Point3 → Bool) : Bool × Bool :=
  (f Point3.p0, f Point3.p1)

def midpoint_query (f : Point3 → Bool) : Bool :=
  f Point3.pMid

/--
CSQ-T4 Boolean analogue: two observed coordinates do not determine the third.
The false signal and a Boolean bump share the profile (false, false) but differ at pMid.
This declaration does not quantify over real functions or evaluate a quadratic.
-/
theorem samples_not_query :
    ¬ Factors endpoint_profile midpoint_query := by
  rintro ⟨g, hg⟩
  let zero_sig : Point3 → Bool := fun _ => false
  let bump_sig : Point3 → Bool := fun pt => match pt with
    | Point3.pMid => true
    | _ => false
  have h_prof : endpoint_profile zero_sig = endpoint_profile bump_sig := rfl
  have h0 := hg zero_sig
  have h1 := hg bump_sig
  have contra : false = true := by
    calc false = midpoint_query zero_sig := rfl
    _ = g (endpoint_profile zero_sig) := h0.symm
    _ = g (endpoint_profile bump_sig) := by rw [h_prof]
    _ = midpoint_query bump_sig := h1
    _ = true := rfl
  cases contra

/--
CSQ-T5: Factorization on the whole codomain requires extension.
Fiber constancy on Empty does not produce a total factor into an empty codomain.
-/
theorem whole_codomain_needs_extension :
    FiberConstant (fun _ : Empty => ()) (fun x : Empty => x) ∧
    ¬ Factors (fun _ : Empty => ()) (fun x : Empty => x) := by
  constructor
  · intro x; exact nomatch x
  · rintro ⟨g, _⟩; exact nomatch g ()

/--
Total factor existence when codomain is inhabited (via Classical choice).
-/
theorem total_factor_of_inhabited {X P Y : Type _} [Inhabited Y]
    (p : X → P) (q : X → Y) (h : FiberConstant p q) : Factors p q := by
  classical
  refine ⟨fun z => if hz : ∃ x : X, p x = z then q (Classical.choose hz) else default, ?_⟩
  intro x
  have hex : ∃ x' : X, p x' = p x := ⟨x, rfl⟩
  dsimp
  split
  · rename_i h_ex
    apply h
    exact Classical.choose_spec h_ex
  · rename_i h_nex
    exact False.elim (h_nex hex)

end Coda.CSQ


import D01D02Records
import T01FactorizationFiberConstancy
import T02BridgeAdmissibility
import T03NamedTerminalizers
import Algebra

/-!
# CODA-CS-Q programme wrapper (binding only)

Re-exports kernels and reconstruction CS-Q algebra. Not a second theorem home.
AuthorityEffect: None.
-/

namespace CodaCsQ

open CodaCsQ

#print axioms factorization_implies_fiber_constancy
#print axioms q_bar_on_image_well_defined
#print axioms factorization_iff_fiber_constancy_on_image
#print axioms BridgePacket14.field_count_eq_fourteen
#print axioms admissible_implies_all_eight
#print axioms bridge_admissible8_implies_fiber_constancy
#print axioms factorization_implies_named_terminalizers_agree
#print axioms terminalizers_not_automatic_from_flags

#print axioms Coda.CSQ.exact_on_image
#print axioms Coda.CSQ.approximate_collision_bound
#print axioms Coda.CSQ.metric_zero_error_implies_equality
#print axioms Coda.CSQ.pseudometric_zero_error_does_not_imply_equality
#print axioms Coda.CSQ.lipschitz_access
#print axioms Coda.CSQ.samples_not_query
#print axioms Coda.CSQ.whole_codomain_needs_extension
#print axioms Coda.CSQ.total_factor_of_inhabited

end CodaCsQ

#check Coda.CSQ.image_factor_unique
#print axioms Coda.CSQ.image_factor_unique


/-!
# CODA-CS-Q D01/D02: Records for GTTC-Q Bridge Factorization & 14-Tuple Admission

Formalizes:
1. Profile maps, fiber constancy, and profile factorization predicates.
2. Constructive `ImagePoint` carrier on the image of `Prof`.
3. Schema slots and typed 8-step admission witness structures.
4. Named terminalizers and pointwise agreement predicates.
5. 14-tuple schema `BridgePacket14` and 8-step `BridgeAdmissible8`.
6. Generator semigroup properties (Translation and Action Composition).

AuthorityEffect: None.
-/

namespace CodaCsQ

set_option linter.unusedVariables false

variable {α β γ : Type}

/-- Profile map evaluation: Prof : α → β -/
def profile_map (Prof : α → β) (x : α) : β := Prof x

/-- Fiber constancy condition (GTTC Shadow Conservativity): Prof(x) = Prof(y) ⇒ q(x) = q(y) -/
def fiber_constant (Prof : α → β) (q : α → γ) : Prop :=
  ∀ x y : α, Prof x = Prof y → q x = q y

/-- Profile factorization condition: q = q_bar ∘ Prof -/
def profile_factorization (Prof : α → β) (q : α → γ) (q_bar : β → γ) : Prop :=
  ∀ x : α, q x = q_bar (Prof x)

/--
Bundled constructive image point of `Prof`: a realized value together with a witness in `α`.
Fiber constancy is exactly well-definedness of `q` on equal `val`.
-/
structure ImagePoint (Prof : α → β) where
  val : β
  witness : α
  eq : Prof witness = val

/-- Canonical image point of a domain element. -/
def imagePoint_of (Prof : α → β) (x : α) : ImagePoint Prof :=
  ⟨Prof x, x, rfl⟩

/-- Constructive factor on the bundled image: evaluate `q` at the bundled witness. -/
def q_bar_on_image (Prof : α → β) (q : α → γ) (_h_fc : fiber_constant Prof q)
    (p : ImagePoint Prof) : γ :=
  q p.witness

/--
Image-restricted factorization predicate: a map out of `ImagePoint` factors `q`
pointwise on canonical points and is well-defined on equal `val`.
-/
def image_profile_factorization (Prof : α → β) (q : α → γ)
    (q_bar_im : ImagePoint Prof → γ) : Prop :=
  (∀ x : α, q x = q_bar_im (imagePoint_of Prof x)) ∧
  (∀ p₁ p₂ : ImagePoint Prof, p₁.val = p₂.val → q_bar_im p₁ = q_bar_im p₂)

/-- Honest placeholder for a paper-schema component not yet given a continuum type. -/
structure SchemaSlot where
  label : String
  deriving Repr, BEq

/-- Step 1 — Finite Packet Validity: each A_λ is a declared finite GTOC packet. -/
structure FinitePacketValidity where
  index_presented : Prop
  each_A_lambda_finite_gtoc : Prop
  nonvacuous_when_indexed : Prop

def FinitePacketValidity.holds (v : FinitePacketValidity) : Prop :=
  v.index_presented ∧ v.each_A_lambda_finite_gtoc ∧ v.nonvacuous_when_indexed

/-- Step 2 — Tower Coherence: transition maps and certificates paste coherently. -/
structure TowerCoherence where
  paste_transitions : Prop
  paste_certificates : Prop
  profile_commutes : Prop

def TowerCoherence.holds (t : TowerCoherence) : Prop :=
  t.paste_transitions ∧ t.paste_certificates ∧ t.profile_commutes

/-- Step 3 — Completion Realization: continuum X supplied by a named completion. -/
structure CompletionWitness where
  named_completion : Prop
  supplies_carrier : Prop

def CompletionWitness.holds (c : CompletionWitness) : Prop :=
  c.named_completion ∧ c.supplies_carrier

/-- Step 4 — Q Admission: 5-debt QHeld gate. -/
structure QHeldDebts where
  shadow : Prop
  monotonicity : Prop
  topology : Prop
  formula : Prop
  trigger : Prop

def QHeldDebts.paid (d : QHeldDebts) : Prop :=
  d.shadow ∧ d.monotonicity ∧ d.topology ∧ d.formula ∧ d.trigger

/-- Step 6 — Route Independence: cofinal admissible refinement routes agree. -/
structure RouteIndependence where
  cofinal_routes_admissible : Prop
  terminals_equivalent : Prop

def RouteIndependence.holds (r : RouteIndependence) : Prop :=
  r.cofinal_routes_admissible ∧ r.terminals_equivalent

/-- Step 7 — Reflection Descent: completion-generated values descend to carrier. -/
structure ReflectionDescent where
  descends_to_carrier : Prop
  reflection_commutes : Prop

def ReflectionDescent.holds (r : ReflectionDescent) : Prop :=
  r.descends_to_carrier ∧ r.reflection_commutes

/-- Named terminal maps τ_Q and τ_CODA-CS. -/
structure NamedTerminalizers (X τVal : Type) where
  tau_q : X → τVal
  tau_coda_cs : X → τVal

/-- Pointwise agreement of named terminals. -/
def terminalizers_agree {X τVal : Type} (τ : NamedTerminalizers X τVal) : Prop :=
  ∀ x : X, τ.tau_q x = τ.tau_coda_cs x

/-- Step 8 — Terminal Conservativity / Terminal Agreement. -/
structure TerminalAgreement (X τVal : Type) where
  named : NamedTerminalizers X τVal
  pointwise : terminalizers_agree named

def TerminalAgreement.holds {X τVal : Type} (t : TerminalAgreement X τVal) : Prop :=
  terminalizers_agree t.named

/-- Paper 14-tuple schema B_q. -/
structure BridgePacket14 (α β γ : Type) where
  Lambda : SchemaSlot
  A_lambda : SchemaSlot
  F_lambda_mu : SchemaSlot
  chi_lambda_mu : SchemaSlot
  L : SchemaSlot
  eta : SchemaSlot
  X_space : SchemaSlot
  pi_lambda : SchemaSlot
  q : α → γ
  Prof : α → β
  q_bar : β → γ
  D : SchemaSlot
  V : SchemaSlot
  tau : SchemaSlot

def BridgePacket14.field_count : Nat := 14

/-- 8-step BridgeAdmissible conjunction on BridgePacket14. -/
structure BridgeAdmissible8 (packet : BridgePacket14 α β γ) where
  finite_packet_validity : FinitePacketValidity
  tower_coherence : TowerCoherence
  completion : CompletionWitness
  q_held : QHeldDebts
  profile_fact : profile_factorization packet.Prof packet.q packet.q_bar
  route_independence : RouteIndependence
  reflection_descent : ReflectionDescent
  terminal_agreement : TerminalAgreement α γ

def BridgeAdmissible8.holds {packet : BridgePacket14 α β γ}
    (adm : BridgeAdmissible8 packet) : Prop :=
  FinitePacketValidity.holds adm.finite_packet_validity ∧
  TowerCoherence.holds adm.tower_coherence ∧
  CompletionWitness.holds adm.completion ∧
  QHeldDebts.paid adm.q_held ∧
  profile_factorization packet.Prof packet.q packet.q_bar ∧
  RouteIndependence.holds adm.route_independence ∧
  ReflectionDescent.holds adm.reflection_descent ∧
  TerminalAgreement.holds adm.terminal_agreement

/-- Translation Semigroup property: T_{h+k} = T_h ∘ T_k -/
def TranslationSemigroup (T : Nat → (Nat → Nat) → (Nat → Nat)) : Prop :=
  ∀ h k : Nat, ∀ f : Nat → Nat, ∀ x : Nat,
    T (h + k) f x = T h (T k f) x

/-- Action Composition Semigroup property -/
def ActionCompositionSemigroup (ext : Nat → Nat → Nat) : Prop :=
  ∀ s_h s_k : Nat, ext s_h s_k = s_h + s_k

end CodaCsQ


import D01D02Records

/-!
# CODA-CS-Q T01: Profile Factorization & Fiber Constancy (BRIDGE-001 / BRIDGE-002)

Formalizes:
1. BRIDGE-001 Forward: Total profile factorization implies fiber constancy.
2. Constructive Image Reverse: Fiber constancy implies well-defined factor on `ImagePoint`.
3. Image-Restricted Iff: Factorization on `ImagePoint` iff fiber constancy.
4. Total Reverse Fence: Total reverse on all `β` is OPEN without section/choice.
5. BRIDGE-002: Degree-bounded query family factorization implies member fiber constancy.

AuthorityEffect: None.
-/

namespace CodaCsQ

open CodaCsQ

set_option linter.unusedVariables false

variable {α β γ : Type}

/-- Theorem 2.1 (FORWARD): Profile Factorization implies Fiber Constancy (BRIDGE-001). -/
theorem factorization_implies_fiber_constancy
    (Prof : α → β) (q : α → γ) (q_bar : β → γ)
    (h : profile_factorization Prof q q_bar) :
    fiber_constant Prof q := by
  intro x y h_prof
  dsimp [profile_factorization] at h
  rw [h x, h y, h_prof]

/-- Pointwise section helper (FACTORIZATION_ASSUMED) - not a total reverse without choice. -/
theorem factorization_from_pointwise_section
    (Prof : α → β) (q : α → γ)
    (q_bar : β → γ)
    (h_factor : ∀ b : β, ∀ x : α, Prof x = b → q_bar b = q x) :
    profile_factorization Prof q q_bar := by
  intro x
  exact (h_factor (Prof x) x rfl).symm

/-- Under fiber constancy, `q_bar_on_image` depends only on `val` (well-definedness). -/
theorem q_bar_on_image_well_defined
    (Prof : α → β) (q : α → γ) (h_fc : fiber_constant Prof q)
    (p₁ p₂ : ImagePoint Prof) (h_val : p₁.val = p₂.val) :
    q_bar_on_image Prof q h_fc p₁ = q_bar_on_image Prof q h_fc p₂ := by
  dsimp [q_bar_on_image]
  apply h_fc
  calc
    Prof p₁.witness = p₁.val := p₁.eq
    _ = p₂.val := h_val
    _ = Prof p₂.witness := p₂.eq.symm

/-- FORWARD on image: well-defined image factorization implies fiber constancy. -/
theorem image_factorization_implies_fiber_constancy
    (Prof : α → β) (q : α → γ) (q_bar_im : ImagePoint Prof → γ)
    (h : image_profile_factorization Prof q q_bar_im) :
    fiber_constant Prof q := by
  intro x y h_prof
  have h_pt := h.1
  have h_wd := h.2
  calc
    q x = q_bar_im (imagePoint_of Prof x) := h_pt x
    _ = q_bar_im (imagePoint_of Prof y) :=
      h_wd (imagePoint_of Prof x) (imagePoint_of Prof y) h_prof
    _ = q y := (h_pt y).symm

/-- REVERSE on image: fiber constancy implies pointwise identity on canonical image points. -/
theorem fiber_constancy_implies_image_factorization
    (Prof : α → β) (q : α → γ) (h_fc : fiber_constant Prof q) :
    ∀ x : α, q x = q_bar_on_image Prof q h_fc (imagePoint_of Prof x) := by
  intro x
  rfl

/-- Package reverse as full `image_profile_factorization` for the constructive factor. -/
theorem fiber_constancy_implies_image_profile_factorization
    (Prof : α → β) (q : α → γ) (h_fc : fiber_constant Prof q) :
    image_profile_factorization Prof q (q_bar_on_image Prof q h_fc) := by
  refine ⟨fiber_constancy_implies_image_factorization Prof q h_fc, ?_⟩
  intro p₁ p₂ h_val
  exact q_bar_on_image_well_defined Prof q h_fc p₁ p₂ h_val

/--
True **iff on the image-restricted statement**:
existence of a well-defined factor out of `ImagePoint` ↔ fiber constancy.
Total reverse on all of `β` remains OPEN.
-/
theorem factorization_iff_fiber_constancy_on_image
    (Prof : α → β) (q : α → γ) :
    (∃ q_bar_im : ImagePoint Prof → γ, image_profile_factorization Prof q q_bar_im) ↔
      fiber_constant Prof q := by
  constructor
  · intro h
    rcases h with ⟨q_bar_im, h_im⟩
    exact image_factorization_implies_fiber_constancy Prof q q_bar_im h_im
  · intro h_fc
    exact ⟨q_bar_on_image Prof q h_fc,
      fiber_constancy_implies_image_profile_factorization Prof q h_fc⟩

/-- Total factorization restricts to a well-defined image factorization. -/
theorem total_factorization_implies_image_factorization
    (Prof : α → β) (q : α → γ) (q_bar : β → γ)
    (h : profile_factorization Prof q q_bar) :
    image_profile_factorization Prof q (fun p : ImagePoint Prof => q_bar p.val) := by
  refine ⟨?_, ?_⟩
  · intro x
    exact h x
  · intro p₁ p₂ h_val
    exact congrArg q_bar h_val

/-- Degree-bounded query family Q_{≤ n} factorization predicate (BRIDGE-002). -/
def query_family_factorization (Prof : α → β) : List (α → γ) → List (β → γ) → Prop
  | [], [] => True
  | q :: qs, q_bar :: q_bars => profile_factorization Prof q q_bar ∧ query_family_factorization Prof qs q_bars
  | _, _ => False

/-- Theorem: Query family factorization implies every member is fiber constant (FORWARD). -/
theorem query_family_factorization_implies_fiber_constant
    (Prof : α → β) (queries : List (α → γ)) (q_bars : List (β → γ))
    (h_fact : query_family_factorization Prof queries q_bars) :
    ∀ q ∈ queries, fiber_constant Prof q := by
  intro q h_in
  induction queries generalizing q_bars with
  | nil =>
    nomatch h_in
  | cons q' qs ih =>
    cases q_bars with
    | nil =>
      dsimp [query_family_factorization] at h_fact
    | cons q_bar' q_bars' =>
      dsimp [query_family_factorization] at h_fact
      rcases List.mem_cons.mp h_in with h_eq | h_tail
      · rw [h_eq]
        exact factorization_implies_fiber_constancy Prof q' q_bar' h_fact.1
      · exact ih q_bars' h_fact.2 h_tail

end CodaCsQ


import D01D02Records
import T01FactorizationFiberConstancy

/-!
# CODA-CS-Q T02: 14-Tuple Bridge Packet Schema & 8-Step Admission (BRIDGE-003)

Formalizes:
1. Schema field count parity: 14 fields in BridgePacket14.
2. 8-step admission projection theorems: each conjunct is recoverable.
3. Combined admission projector.
4. Admission implies fiber constancy via factorization conjunct.
5. QHeld 5-debt recovery.

AuthorityEffect: None.
-/

namespace CodaCsQ

open CodaCsQ

set_option linter.unusedVariables false

variable {α β γ : Type}

theorem BridgePacket14.field_count_eq_fourteen :
    BridgePacket14.field_count = 14 := rfl

theorem admissible_implies_finite_packet_validity
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    FinitePacketValidity.holds adm.finite_packet_validity :=
  h.1

theorem admissible_implies_tower_coherent
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    TowerCoherence.holds adm.tower_coherence :=
  h.2.1

theorem admissible_implies_completion
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    CompletionWitness.holds adm.completion :=
  h.2.2.1

theorem admissible_implies_q_held
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    QHeldDebts.paid adm.q_held :=
  h.2.2.2.1

theorem admissible_implies_profile_factorization
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    profile_factorization packet.Prof packet.q packet.q_bar :=
  h.2.2.2.2.1

theorem admissible_implies_route_independent
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    RouteIndependence.holds adm.route_independence :=
  h.2.2.2.2.2.1

theorem admissible_implies_reflection_descent
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    ReflectionDescent.holds adm.reflection_descent :=
  h.2.2.2.2.2.2.1

theorem admissible_implies_terminal_agreement
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    TerminalAgreement.holds adm.terminal_agreement :=
  h.2.2.2.2.2.2.2

theorem admissible_implies_all_eight
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    FinitePacketValidity.holds adm.finite_packet_validity ∧
    TowerCoherence.holds adm.tower_coherence ∧
    CompletionWitness.holds adm.completion ∧
    QHeldDebts.paid adm.q_held ∧
    profile_factorization packet.Prof packet.q packet.q_bar ∧
    RouteIndependence.holds adm.route_independence ∧
    ReflectionDescent.holds adm.reflection_descent ∧
    TerminalAgreement.holds adm.terminal_agreement := by
  exact ⟨
    admissible_implies_finite_packet_validity packet adm h,
    admissible_implies_tower_coherent packet adm h,
    admissible_implies_completion packet adm h,
    admissible_implies_q_held packet adm h,
    admissible_implies_profile_factorization packet adm h,
    admissible_implies_route_independent packet adm h,
    admissible_implies_reflection_descent packet adm h,
    admissible_implies_terminal_agreement packet adm h
  ⟩

theorem bridge_admissible8_implies_fiber_constancy
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet)
    (h : adm.holds) :
    fiber_constant packet.Prof packet.q :=
  factorization_implies_fiber_constancy packet.Prof packet.q packet.q_bar
    (admissible_implies_profile_factorization packet adm h)

theorem q_held_paid_implies_five_debts
    (d : QHeldDebts) (h : QHeldDebts.paid d) :
    d.shadow ∧ d.monotonicity ∧ d.topology ∧ d.formula ∧ d.trigger :=
  h

end CodaCsQ


import D01D02Records
import T01FactorizationFiberConstancy
import T02BridgeAdmissibility

/-!
# CODA-CS-Q T03: Named Terminalizer Agreement & Step-8 Independence (BRIDGE-006)

Formalizes:
1. Named terminal maps τ_Q and τ_CODA-CS pointwise agreement.
2. Factorization implies named query terminals agree.
3. Independence from flags: terminal agreement is NOT automatic from boolean flags alone.
4. Step-8 discharge for query-via-(q_bar ∘ Prof).

AuthorityEffect: None.
-/

namespace CodaCsQ

open CodaCsQ

set_option linter.unusedVariables false

variable {α β γ : Type}

/-- Query-via-factor terminals: τ_Q := q, τ_CODA-CS := q_bar ∘ Prof. -/
def query_via_qbar_prof_terminals (Prof : α → β) (q : α → γ) (q_bar : β → γ) :
    NamedTerminalizers α γ where
  tau_q := q
  tau_coda_cs := fun x => q_bar (Prof x)

/-- Factorization implies named query terminals agree. -/
theorem factorization_implies_named_terminalizers_agree
    (Prof : α → β) (q : α → γ) (q_bar : β → γ)
    (h : profile_factorization Prof q q_bar) :
    terminalizers_agree (query_via_qbar_prof_terminals Prof q q_bar) := by
  intro x
  exact h x

/-- Counterexample showing terminal agreement does not follow from flags alone. -/
def disagreeing_bool_terminals : NamedTerminalizers Bool Bool where
  tau_q := id
  tau_coda_cs := fun _ => true

theorem terminalizers_not_automatic_from_flags :
    ¬ terminalizers_agree disagreeing_bool_terminals := by
  intro h
  have h_contra := h false
  dsimp [disagreeing_bool_terminals] at h_contra
  contradiction

theorem terminalizers_disagree_despite_true_flags :
    (True ∧ True ∧ True) ∧ ¬ terminalizers_agree disagreeing_bool_terminals :=
  ⟨⟨trivial, trivial, trivial⟩, terminalizers_not_automatic_from_flags⟩

def factorization_discharges_named_query_step8
    (Prof : α → β) (q : α → γ) (q_bar : β → γ)
    (h : profile_factorization Prof q q_bar) :
    TerminalAgreement α γ where
  named := query_via_qbar_prof_terminals Prof q q_bar
  pointwise := factorization_implies_named_terminalizers_agree Prof q q_bar h

theorem admissible_profile_fact_discharges_query_step8
    (packet : BridgePacket14 α β γ)
    (adm : BridgeAdmissible8 packet) :
    terminalizers_agree
      (query_via_qbar_prof_terminals packet.Prof packet.q packet.q_bar) :=
  factorization_implies_named_terminalizers_agree
    packet.Prof packet.q packet.q_bar adm.profile_fact

end CodaCsQ


