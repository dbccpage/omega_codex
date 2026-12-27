import AlephCore.«1.1.Aleph»

/-! Rounds 6–7. Finite transport and exterior projections.
All sign, clock, and code conventions are parameters of the examples.
AuthorityEffect: None. -/
namespace AlephCore.Transport
set_option autoImplicit false

theorem gauge : ∀ x y z a b c : Bool,
    ((x ^^ a ^^ b) ^^ (y ^^ b ^^ c) ^^ (z ^^ c ^^ a)) = (x ^^ y ^^ z) := by decide

theorem odd (x y z : Bool) (h : (x ^^ y ^^ z) = true) :
    ¬ ∃ a b c : Bool, (a ^^ b) = x ∧ (b ^^ c) = y ∧ (c ^^ a) = z :=
  fun e => Bool.noConfusion (h.symm.trans ((Aleph.Algebra.signedCycle x y z).mp e))

-- Cancellation alone supplies no complexity lower bound.
theorem cancel (n : Int) : n + (-n) = 0 := by omega

-- The simultaneous flip leaves both histories stationary. Their row and
-- column counts agree but their clock-conditioned states disagree.
def history (phase clock state : Bool) : Nat := if (clock ^^ state) = phase then 1 else 0

theorem relational : ∀ p c s : Bool,
    history p (!c) (!s) = history p c s ∧
    history p c false + history p c true = 1 ∧
    history p false s + history p true s = 1 ∧
    history p c s ≠ history (!p) c s := by decide

-- A two-sheet cover has two different projections. An antisymmetric
-- pair disappears under ordinary projection and survives signed projection.
def ordinary (u v : Int) := u + v
def signed (u v : Int) := u - v
theorem projections (u : Int) :
    ordinary u (-u) = 0 ∧ signed u (-u) = 2*u := by unfold ordinary signed; omega

-- Two steps with opposite edge signs. Scalar transport gives b=a, a=-b.
theorem extinct (a b : Int) (h : b = a) (k : a = -b) : a = 0 ∧ b = 0 := by omega

abbrev Pair := Int × Int
def rot (p : Pair) : Pair := (-p.2,p.1)
def neg (p : Pair) : Pair := (-p.1,-p.2)
def transport (r : Pair → Pair) (a b : Pair) := b = r a ∧ a = neg (r b)

theorem doubleTurn (p : Pair) : rot (rot p) = neg p ∧ rot (rot (rot (rot p))) = p := by
  obtain ⟨u,v⟩ := p
  simp [rot, neg]

theorem lifted : transport rot (1,0) (0,1) ∧ (1,0) ≠ ((0,0) : Pair) ∧
    ¬ transport id (1,0) (0,1) := by unfold transport; decide

-- Adapted from the four-bit experiment in experiments/fugu/prompt.md.
abbrev Bits := Bool × Bool × Bool × Bool

def scramble (m : Bits) : Bits :=
  let (a,b,c,d) := m
  (a ^^ c,b ^^ d,a ^^ b ^^ c,b ^^ c ^^ d)

def inverse (r : Bits) : Bits :=
  let (x,y,z,w) := r
  let b := x ^^ z
  let d := y ^^ b
  let c := b ^^ w ^^ d
  (x ^^ c,b,c,d)

theorem reversible (m : Bits) :
    inverse (scramble m) = m ∧ scramble (inverse m) = m := by
  obtain ⟨a,b,c,d⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def exterior (m : Bits) := ((scramble m).1,(scramble m).2.1)
def late (m : Bits) := ((scramble m).1,(scramble m).2.1,(scramble m).2.2.1)
def hidden (m : Bits) := ((scramble m).2.2.1,(scramble m).2.2.2)

-- For every fixed exterior, the two hidden bits index its fiber bijectively.
def recover (p h : Bool × Bool) := inverse (p.1,p.2,h.1,h.2)

theorem fiber (p h : Bool × Bool) :
    exterior (recover p h) = p ∧ hidden (recover p h) = h := by
  unfold exterior recover hidden
  rw [(reversible _).2]
  exact ⟨rfl,rfl⟩

theorem complete (m : Bits) : recover (exterior m) (hidden m) = m :=
  (reversible m).1

theorem early_loss :
    ¬ Kernel.Factors exterior (fun m => m.1) :=
  Kernel.O_blocks_factors (a := (false,false,false,false))
    (b := (true,false,true,false)) ⟨rfl,by decide⟩

theorem late_read (m : Bits) :
    ((late m).1 ^^ (late m).2.2) = m.2.1 ∧
    ((late m).1 ^^ (late m).2.1 ^^ (late m).2.2) = m.2.2.2 := by
  obtain ⟨a,b,c,d⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Log2 fiber size under uniform input, and the smaller-side capacity.
-- The latter is an upper budget, not the entropy of every preparation.
def residual (n t : Nat) := n-t
def budget (n t : Nat) := min t (residual n t)
theorem same_cut_different_access :
    Kernel.Factors (fun m : Bits => (m.1,m.2.1)) (fun m => m.1) ∧
    ¬ Kernel.Factors exterior (fun m => m.1) ∧ budget 4 2 = 2 :=
  ⟨⟨Prod.fst,fun _ => rfl⟩,early_loss,rfl⟩

-- Same two output slots, either four possible readings or one, depending
-- on preparation. Uniform support log sizes are respectively two and zero.
theorem fixed_preparation (m : Bits) :
    ∀ a b : Bits, exterior ((fun _ => m) a) = exterior ((fun _ => m) b) :=
  fun _ _ => rfl

end AlephCore.Transport
