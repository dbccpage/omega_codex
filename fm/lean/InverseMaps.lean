/-!
# Maps with a supplied inverse

Both pointwise round trips are supplied. These operations use only Lean core.
The namespace preserves the names available to earlier presentation clients.
-/

namespace PresentationNaturality

variable {A B C : Type}

structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ b, fwd (bwd b) = b
  bwd_fwd : ∀ a, bwd (fwd a) = a

def Bij.rfl' (A : Type) : Bij A A where
  fwd a := a
  bwd a := a
  fwd_bwd _ := rfl
  bwd_fwd _ := rfl

def Bij.symm (f : Bij A B) : Bij B A where
  fwd := f.bwd
  bwd := f.fwd
  fwd_bwd := f.bwd_fwd
  bwd_fwd := f.fwd_bwd

def Bij.trans (f : Bij A B) (g : Bij B C) : Bij A C where
  fwd a := g.fwd (f.fwd a)
  bwd c := f.bwd (g.bwd c)
  fwd_bwd c := by rw [f.fwd_bwd, g.fwd_bwd]
  bwd_fwd a := by rw [g.bwd_fwd, f.bwd_fwd]

/-- A bijection separates what it distinguishes: the forward map is
injective, with no appeal to a choice principle. -/
theorem Bij.fwd_injective (f : Bij A B) {a a' : A} (h : f.fwd a = f.fwd a') :
    a = a' := by
  have := congrArg f.bwd h
  rwa [f.bwd_fwd, f.bwd_fwd] at this

end PresentationNaturality
