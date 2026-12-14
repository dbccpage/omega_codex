import BoundaryCounts

namespace ComputationReview.ChannelAgreement

structure Network (Role Edge Word : Type) where
  left : Edge → Role
  right : Edge → Role
  code : Edge → Bool → Word

namespace Network

variable {Role Edge Word : Type} (g : Network Role Edge Word)

def Compatible (label : Role → Bool) : Prop :=
  ∀ e, g.code e (label (g.left e)) = g.code e (label (g.right e))

/-- Roles connected by channels whose reported words distinguish the two input bits. -/
inductive Linked : Role → Role → Prop where
  | refl (a) : Linked a a
  | channel (e) : g.code e false ≠ g.code e true → Linked (g.left e) (g.right e)
  | symm {a b} : Linked a b → Linked b a
  | trans {a b c} : Linked a b → Linked b c → Linked a c

private theorem code_agrees_iff [DecidableEq Word] (code : Bool → Word) (a b : Bool) :
    code a = code b ↔ (code false ≠ code true → a = b) := by
  by_cases same : code false = code true <;> cases a <;> cases b <;> simp_all [eq_comm]

theorem agree_of_linked [DecidableEq Word] {a b : Role} (path : g.Linked a b) {label : Role → Bool}
    (ok : g.Compatible label) : label a = label b := by
  induction path with
  | refl => rfl
  | channel e sep => exact ((code_agrees_iff (g.code e) _ _).1 (ok e)) sep
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def components : Setoid Role where
  r := g.Linked
  iseqv := ⟨Linked.refl, Linked.symm, Linked.trans⟩

def component (a : Role) : Quotient g.components := Quotient.mk _ a

/-- Every compatible assignment is exactly a choice of one bit per component. -/
theorem compatible_iff_unique_component_label [DecidableEq Word] (label : Role → Bool) :
    g.Compatible label ↔
      ∃ h : Quotient g.components → Bool, (∀ a, h (g.component a) = label a) ∧
        ∀ k : Quotient g.components → Bool, (∀ a, k (g.component a) = label a) → k = h := by
  constructor
  · intro ok
    let h : Quotient g.components → Bool := Quotient.lift label (fun _ _ path => g.agree_of_linked path ok)
    refine ⟨h, fun _ => rfl, fun k hk => ?_⟩
    funext q
    exact Quotient.ind (motive := fun z => k z = h z) (fun a => hk a) q
  · rintro ⟨h, hh, _⟩ e
    apply (code_agrees_iff (g.code e) _ _).2
    intro sep
    have same : g.component (g.left e) = g.component (g.right e) :=
      Quotient.sound (Linked.channel e sep)
    exact (hh _).symm.trans ((congrArg h same).trans (hh _))

/-- Testing membership in the source component supplies the distinguishing assignment. -/
theorem forced_equality_iff_linked [DecidableEq Word] (a b : Role) [DecidablePred (g.Linked a)] :
    (∀ label, g.Compatible label → label a = label b) ↔ g.Linked a b := by
  constructor
  · intro forced
    let mark := fun v => decide (g.Linked a v)
    have ok : g.Compatible mark := by
      intro e
      apply (code_agrees_iff (g.code e) _ _).2
      intro sep
      have edge := Linked.channel (g := g) e sep
      by_cases h : g.Linked a (g.left e)
      · simp [mark, h, Linked.trans h edge]
      · have other : ¬ g.Linked a (g.right e) := fun r => h (Linked.trans r edge.symm)
        simp [mark, h, other]
    have atB := forced mark ok
    simpa [mark, Linked.refl] using atB.symm
  · intro path label ok
    exact g.agree_of_linked path ok

end Network

/-- Two parallel channels, one identity and one constant. -/
def parallel : Network Bool Bool Bool where
  left _ := false
  right _ := true
  code e x := e && x

theorem redundant_blind_channel :
    parallel.code false false = parallel.code false true ∧
      ∀ label, parallel.Compatible label → label false = label true :=
  ⟨rfl, fun _ ok => parallel.agree_of_linked (.channel true (by decide)) ok⟩

/-- The same pair with only a blind channel admits two different endpoint bits. -/
def blind : Network Bool Unit Bool where
  left _ := false
  right _ := true
  code _ _ := false

theorem blind_channel_splits :
    ∃ label, blind.Compatible label ∧ label false ≠ label true :=
  ⟨id, fun _ => rfl, by decide⟩

/-- The three-role relay pins both outer payloads and compares their reports in the middle. -/
def relayCount {Word : Type} [DecidableEq Word] (code : Bool → Word) (x y : Bool) : Nat :=
  BoundaryCounts.sumBit fun u => BoundaryCounts.sumBit fun v =>
    if x = u ∧ code u = code v ∧ v = y then 1 else 0

theorem relay_count_eq {Word : Type} [DecidableEq Word] (code : Bool → Word) (x y : Bool) :
    relayCount code x y = (if code x = code y then 1 else 0) := by
  cases x <;> cases y <;> simp [relayCount, BoundaryCounts.sumBit]

/-- With two-bit labels two lossy reports together can force equality. -/
theorem complementary_reports (a b : Bool × Bool) :
    a.1 = b.1 ∧ a.2 = b.2 ↔ a = b := ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

end ComputationReview.ChannelAgreement
