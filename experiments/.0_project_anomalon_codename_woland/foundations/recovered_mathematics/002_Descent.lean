import Init

/-!
# 002 — Descent and globalization

Recovered from:

* `foundations_v2.md` Investigation 000 (D5 Specker-type 3-cycle),
  Investigation 009 (CM_joint_nc, T13/T13R quotient-fiber concealment,
  T14 polarized quotienting, CM_unsat), Investigation 013 (F141
  image-faithful reflection non-composition), LGGR IV finite descent
  (F138–F140: the moving-witness separation).
* `foundations_v3.md` Investigation 019 (F330 Tseitin split context),
  F332 higher-order repair incompatibility.
* `foundations_v3.1.md` FL011 (collective learning 3-cycle).

Status: PROVED.  Everything here is finite and constructive.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-! ## D5 — the Specker-type three-cycle -/

/-- The 3-cycle constraint family over `Bool`. -/
def neq3 (x₀ x₁ x₂ : Bool) : Prop := x₀ ≠ x₁ ∧ x₁ ≠ x₂ ∧ x₂ ≠ x₀

theorem neq3_pairwise_satisfiable :
    (∃ v : Nat → Bool, v 0 ≠ v 1) ∧ (∃ v : Nat → Bool, v 1 ≠ v 2) ∧
    (∃ v : Nat → Bool, v 2 ≠ v 0) :=
  ⟨⟨fun i => i == 0, by decide⟩, ⟨fun i => i == 1, by decide⟩,
   ⟨fun i => i == 2, by decide⟩⟩

/-- **D5 / CM_pair_no_glob / FL011b**: pairwise satisfiable, jointly
unsatisfiable.  Local-green, global-red in its smallest form. -/
theorem neq3_globally_unsatisfiable (x₀ x₁ x₂ : Bool) : ¬ neq3 x₀ x₁ x₂ := by
  rintro ⟨h1, h2, h3⟩
  cases x₀ <;> cases x₁ <;> cases x₂ <;> simp_all

/-! ## CM_joint_nc — conservative extensions, jointly inconsistent -/

def satisfiesT1 (x z : Bool) : Prop := z = x

def satisfiesT2 (x z : Bool) : Prop := z = !x

theorem T1_expands_every_base_model : ∀ x, ∃ z, satisfiesT1 x z :=
  fun x => ⟨x, rfl⟩

theorem T2_expands_every_base_model : ∀ x, ∃ z, satisfiesT2 x z :=
  fun x => ⟨!x, rfl⟩

/-- **CM_joint_nc**: two individually conservative extensions (each base
model expands in each) with no joint expansion — conservativity is not
closed under union. -/
theorem joint_extension_inconsistent (x z : Bool)
    (h1 : satisfiesT1 x z) (h2 : satisfiesT2 x z) : False := by
  have h1' : z = x := h1
  have h2' : z = !x := h2
  rw [h1'] at h2'
  cases x with
  | false => exact absurd h2' (by simp)
  | true => exact absurd h2' (by simp)

/-! ## T13 — quotient-fiber obstruction concealment -/

variable {X Q : Type}

/-- Image of a predicate under a quotient map. -/
def qImage (q : X → Q) (A : X → Prop) : Q → Prop :=
  fun z => ∃ x, A x ∧ q x = z

/-- Saturation: membership depends only on the quotient value. -/
def qSaturated (q : X → Q) (A : X → Prop) : Prop :=
  ∀ x₁ x₂, q x₁ = q x₂ → (A x₁ → A x₂)

theorem qImage_inter_subset (q : X → Q) (A B : X → Prop) (z : Q)
    (h : qImage q (fun x => A x ∧ B x) z) : qImage q A z ∧ qImage q B z := by
  obtain ⟨x, ⟨hA, hB⟩, rfl⟩ := h
  exact ⟨⟨x, hA, rfl⟩, ⟨x, hB, rfl⟩⟩

/-- **T13R**: saturated families preserve intersections exactly. -/
theorem qImage_inter_of_saturated (q : X → Q) (A B : X → Prop)
    (hA : qSaturated q A) (hB : qSaturated q B) (z : Q)
    (h : qImage q A z ∧ qImage q B z) :
    qImage q (fun x => A x ∧ B x) z := by
  obtain ⟨⟨x₁, hA₁, hx₁⟩, ⟨x₂, hB₂, hx₂⟩⟩ := h
  exact ⟨x₂, ⟨hA x₁ x₂ (hx₁.trans hx₂.symm) hA₁, hB₂⟩, hx₂⟩

/-- **CM_unsat**: without saturation, an obstruction hides inside a fiber.
With `q n := n != 1`, the disjoint sets `{0}` and `{2}` have overlapping
quotient images (both contain `true`) while their intersection is empty. -/
def qMerge : Nat → Bool := fun n => n != 1

def set0 (n : Nat) : Prop := n = 0

def set2 (n : Nat) : Prop := n = 2

theorem concealment_witness :
    (¬ ∃ n, set0 n ∧ set2 n) ∧
    (∃ z, qImage qMerge set0 z ∧ qImage qMerge set2 z) := by
  refine ⟨by rintro ⟨n, h0, h2⟩; exact Nat.noConfusion (h0.symm.trans h2), ?_⟩
  exact ⟨true, ⟨0, rfl, by decide⟩, ⟨2, rfl, by decide⟩⟩

/-- Injective quotients preserve everything: no concealment. -/
theorem qImage_inter_of_injective (q : X → Q) (hq : Function.Injective q)
    (A B : X → Prop) (z : Q) (h : qImage q A z ∧ qImage q B z) :
    qImage q (fun x => A x ∧ B x) z := by
  obtain ⟨⟨x₁, hA₁, hx₁⟩, ⟨x₂, hB₂, hx₂⟩⟩ := h
  have hxe : x₁ = x₂ := hq (hx₁.trans hx₂.symm)
  exact ⟨x₂, ⟨hxe ▸ hA₁, hB₂⟩, hx₂⟩

/-! ## T14 — polarized alternative quotienting -/

section
variable {Y : Type}

/-- The universal (polarized) image: every fiber member must accept. -/
def qImageUniv (q : X → Q) (A : X → Y → Prop) : Q → Y → Prop :=
  fun z y => ∀ x, q x = z → A x y

/-- The existential image: some fiber member accepts. -/
def qImageEx (q : X → Q) (A : X → Y → Prop) : Q → Y → Prop :=
  fun z y => ∃ x, q x = z ∧ A x y

/-- **T14 (a)**: the universal image preserves universal conditions
exactly. -/
theorem qImageUniv_and (q : X → Q) (A B : X → Y → Prop) (z : Q) (y : Y) :
    qImageUniv q (fun x y' => A x y' ∧ B x y') z y ↔
    (qImageUniv q A z y ∧ qImageUniv q B z y) := by
  constructor
  · intro h; exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  · rintro ⟨hA, hB⟩ x hx; exact ⟨hA x hx, hB x hx⟩

/-- **T14 (b)**: the existential image preserves existential conditions
exactly. -/
theorem qImageEx_or (q : X → Q) (A B : X → Y → Prop) (z : Q) (y : Y) :
    qImageEx q (fun x y' => A x y' ∨ B x y') z y ↔
    (qImageEx q A z y ∨ qImageEx q B z y) := by
  constructor
  · intro h
    obtain ⟨x, hx, hor⟩ := h
    rcases hor with hA | hB
    · exact Or.inl ⟨x, hx, hA⟩
    · exact Or.inr ⟨x, hx, hB⟩
  · rintro (⟨x, hx, hA⟩ | ⟨x, hx, hB⟩)
    · exact ⟨x, hx, Or.inl hA⟩
    · exact ⟨x, hx, Or.inr hB⟩

/-- **T14 (c)**: on a realized fiber, the two polarized images coincide for
every answer exactly when `A` is fiber-constant there. -/
theorem qUnivEx_iff_fiber_constant (q : X → Q) (A : X → Y → Prop) (z : Q)
    (x₀ : X) (hx₀ : q x₀ = z) :
    (∀ y, qImageUniv q A z y ↔ qImageEx q A z y) ↔
    (∀ x, q x = z → ∀ y, A x y ↔ A x₀ y) := by
  constructor
  · intro h x hx y
    constructor
    · intro hAx
      have hEx : qImageEx q A z y := ⟨x, hx, hAx⟩
      have hUniv : qImageUniv q A z y := (h y).mpr hEx
      exact hUniv x₀ hx₀
    · intro hAx₀
      have hEx : qImageEx q A z y := ⟨x₀, hx₀, hAx₀⟩
      have hUniv : qImageUniv q A z y := (h y).mpr hEx
      exact hUniv x hx
  · intro hconst y
    constructor
    · intro hUniv; exact ⟨x₀, hx₀, hUniv x₀ hx₀⟩
    · rintro ⟨x, hx, hA⟩ x' hx'
      exact (hconst x' hx' y).mpr ((hconst x hx y).mp hA)

end

/-! ## F141 — image-faithful reflection does not compose -/

inductive XYZ where
  | x | a | b | z
  deriving DecidableEq, Repr

def V141 : XYZ → Prop := fun _ => False

def W141 : XYZ → Prop := fun v => v = .b

def Z141 : XYZ → Prop := fun v => v = .z

def f141 : XYZ → XYZ := fun v => match v with
  | .x => .a | .a => .z | .b => .z | .z => .z

def g141 : XYZ → XYZ := fun _ => .z

/-- Image faithfulness (predicate form): the image of the source set is
exactly the target set intersected with the full image. -/
def ImageFaithful (f : XYZ → XYZ) (S T : XYZ → Prop) : Prop :=
  ∀ z, (∃ x, S x ∧ f x = z) ↔ (T z ∧ ∃ x, f x = z)

theorem f141_never_outputs_b : ∀ v, f141 v ≠ .b := by
  intro v; cases v <;> simp [f141]

theorem f141_image_faithful : ImageFaithful f141 V141 W141 := by
  intro w
  constructor
  · rintro ⟨v, hV, _⟩; exact (show False from hV).elim
  · rintro ⟨hW, v, hv⟩
    exact absurd (hv.trans hW) (f141_never_outputs_b v)

theorem g141_image_faithful : ImageFaithful g141 W141 Z141 := by
  intro w
  constructor
  · rintro ⟨y, hy, hgy⟩
    cases y with
    | x => exact XYZ.noConfusion hy
    | a => exact XYZ.noConfusion hy
    | b => exact ⟨hgy.symm, .b, hgy⟩
    | z => exact XYZ.noConfusion hy
  · rintro ⟨hZ, v, hv⟩
    exact ⟨.b, rfl, hv⟩

/-- **F141**: both maps are image-faithful, the composite is not — the
earlier image-intersection obstruction reappears at the composite. -/
theorem composite_not_image_faithful :
    ¬ ImageFaithful (fun v => g141 (f141 v)) V141 Z141 := by
  intro h
  have hz : Z141 XYZ.z := rfl
  obtain ⟨v, hv, _⟩ := (h XYZ.z).mpr ⟨hz, XYZ.x, by simp [f141, g141]⟩
  exact (show False from hv).elim

/-! ## F332 — higher-order repair incompatibility -/

/-- Protected region: at most two of the three bits set. -/
@[reducible] def protected3 (s : Bool × Bool × Bool) : Prop :=
  (cond s.1 1 0) + (cond s.2.1 1 0) + (cond s.2.2 1 0) ≤ 2

/-- Repairs: set one coordinate to `true`. -/
def r0 (s : Bool × Bool × Bool) : Bool × Bool × Bool := (true, s.2.1, s.2.2)

def r1 (s : Bool × Bool × Bool) : Bool × Bool × Bool := (s.1, true, s.2.2)

def r2 (s : Bool × Bool × Bool) : Bool × Bool × Bool := (s.1, s.2.1, true)

def start3 : Bool × Bool × Bool := (false, false, false)

/-- **F332**: every single repair and every pairwise composition stays
inside the protected region (and the repairs commute pairwise), but the
triple exits — a repair-level LGGR obstruction hypergraph. -/
theorem f332_single_and_pairs_valid_triple_exits :
    protected3 (r0 start3) ∧ protected3 (r1 start3) ∧ protected3 (r2 start3) ∧
    protected3 (r0 (r1 start3)) ∧ protected3 (r1 (r0 start3)) ∧
    protected3 (r0 (r2 start3)) ∧ protected3 (r2 (r0 start3)) ∧
    protected3 (r1 (r2 start3)) ∧ protected3 (r2 (r1 start3)) ∧
    ¬ protected3 (r0 (r1 (r2 start3))) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  decide

theorem f332_pairs_commute :
    (∀ s, r0 (r1 s) = r1 (r0 s)) ∧ (∀ s, r0 (r2 s) = r2 (r0 s)) ∧
    (∀ s, r1 (r2 s) = r2 (r1 s)) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩ <;>
    (obtain ⟨a, b, c⟩ := s; cases a <;> cases b <;> cases c <;> rfl)

/-! ## F138–F140 — finite descent and the moving witness -/

/-- The stage-n projection: residue modulo `2^n`. -/
def piN (x n : Nat) : Nat := x % 2 ^ n

def dZero (x : Nat) : Bool := x == 0

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- **F138 (moving witness)**: at every stage the pair `(0, 2^(n+1))`
collides on the projection while demanding different answers. -/
theorem moving_witness (n : Nat) :
    piN 0 (n + 1) = piN (2 ^ (n + 1)) (n + 1) ∧ dZero 0 ≠ dZero (2 ^ (n + 1)) := by
  refine ⟨?_, ?_⟩
  · show (0 : Nat) % 2 ^ (n + 1) = 2 ^ (n + 1) % 2 ^ (n + 1)
    rw [Nat.zero_mod, Nat.mod_self]
  · show ((0 : Nat) == 0) ≠ (2 ^ (n + 1) == 0)
    have hpos : 0 < 2 ^ (n + 1) := two_pow_pos (n + 1)
    have hne : (2 : Nat) ^ (n + 1) ≠ 0 := Nat.ne_of_gt hpos
    simp [hne]

theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e0 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    omega

/-- **F138 (eventual separation)**: every distinct pair is separated at
some finite stage — joint tower separation holds. -/
theorem eventual_separation (x y : Nat) (h : x ≠ y) :
    ∃ n, piN x n ≠ piN y n := by
  refine ⟨x + y + 1, ?_⟩
  show x % 2 ^ (x + y + 1) ≠ y % 2 ^ (x + y + 1)
  have hxy : x + y < 2 ^ (x + y) := lt_two_pow_self (x + y)
  have hpow : 2 ^ (x + y) < 2 ^ (x + y + 1) := by
    rw [Nat.pow_succ]
    have := two_pow_pos (x + y)
    omega
  have hx : x < 2 ^ (x + y + 1) := by omega
  have hy : y < 2 ^ (x + y + 1) := by omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact h

/-- **F138/F139 (the quantifier-order separation)**: the conflict sets are
never empty, yet no fixed pair conflicts at every stage; over a *finite*
conflict set, descent terminates — here stated as: any pair that conflicts
at all stages would force equal demands, so finite conflict families
resolve. -/
theorem descent_quantifier_separation :
    (∀ n, ∃ x y, piN x (n + 1) = piN y (n + 1) ∧ dZero x ≠ dZero y) ∧
    (∀ x y, dZero x ≠ dZero y → ∃ n, piN x (n + 1) ≠ piN y (n + 1)) := by
  refine ⟨fun n => ⟨0, 2 ^ (n + 1), moving_witness n⟩, ?_⟩
  intro x y h
  have hne : x ≠ y := by
    intro heq
    rw [heq] at h
    exact h rfl
  obtain ⟨n, hn⟩ := eventual_separation x y hne
  cases n with
  | zero =>
    have hx : piN x 0 = 0 := by show x % 2 ^ 0 = 0; rw [Nat.pow_zero, Nat.mod_one]
    have hy : piN y 0 = 0 := by show y % 2 ^ 0 = 0; rw [Nat.pow_zero, Nat.mod_one]
    rw [hx, hy] at hn
    exact (hn rfl).elim
  | succ k => exact ⟨k, hn⟩

end Anomalon.Recovered

#print axioms Anomalon.Recovered.neq3_globally_unsatisfiable
#print axioms Anomalon.Recovered.joint_extension_inconsistent
#print axioms Anomalon.Recovered.qImage_inter_of_saturated
#print axioms Anomalon.Recovered.concealment_witness
#print axioms Anomalon.Recovered.qImageUniv_and
#print axioms Anomalon.Recovered.qImageEx_or
#print axioms Anomalon.Recovered.qUnivEx_iff_fiber_constant
#print axioms Anomalon.Recovered.f141_image_faithful
#print axioms Anomalon.Recovered.g141_image_faithful
#print axioms Anomalon.Recovered.composite_not_image_faithful
#print axioms Anomalon.Recovered.f332_single_and_pairs_valid_triple_exits
#print axioms Anomalon.Recovered.f332_pairs_commute
#print axioms Anomalon.Recovered.descent_quantifier_separation
