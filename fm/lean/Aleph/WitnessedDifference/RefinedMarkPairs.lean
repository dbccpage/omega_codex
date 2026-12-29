import WitnessedDifference.MixingClassification

namespace WitnessedDifference.RefinedMarkPairs

open MixingClassification

/-- A mark retains its outer slot, real/imaginary axis, and earlier source slots. -/
structure Name (α : Type) where
  label : α
  slot : Bool
  axis : Bool
  history : List Bool
deriving DecidableEq

/-- Opposite-sign summands in a mixed coordinate retain their origin. -/
def copy (out : Bool) (a : Name α) : Name α :=
  ⟨a.label,out,a.axis,a.slot :: a.history⟩

def compatible (a b : Name α) := a.slot=b.slot ∧ a.axis=b.axis ∧ a.history=b.history

theorem copy_compatible (out other : Bool) (a b : Name α) :
    compatible (copy out a) (copy other b) ↔ out=other ∧ compatible a b := by
  simp only [compatible,copy,List.cons.injEq]; exact ⟨fun ⟨e,f,g,h⟩ => ⟨e,g,f,h⟩,
    fun ⟨e,g,f,h⟩ => ⟨e,f,g,h⟩⟩

/-- Tables of named occurrences support arbitrary relabellings. Occurrence types
remain distinct even if displayed labels happen to be equal. -/
structure Carrier where
  Occ : Type
  Label : Type
  name : Occ → Name Label

def mixed (s : Carrier) : Carrier :=
  ⟨Bool × s.Occ,s.Label,fun ⟨out,a⟩ => copy out (s.name a)⟩

def Pairs (s : Carrier) := {p : s.Occ × s.Occ // compatible (s.name p.1) (s.name p.2)}

def split (s : Carrier) (p : Pairs (mixed s)) : Sum (Pairs s) (Pairs s) :=
  let h := (copy_compatible _ _ _ _).mp p.property
  let prior : Pairs s := ⟨(p.val.1.2,p.val.2.2),h.2⟩
  if p.val.1.1 then .inr prior else .inl prior

def duplicate (s : Carrier) (out : Bool) (p : Pairs s) : Pairs (mixed s) :=
  ⟨((out,p.val.1),(out,p.val.2)),(copy_compatible _ _ _ _).mpr ⟨rfl,p.property⟩⟩

def join (s : Carrier) : Sum (Pairs s) (Pairs s) → Pairs (mixed s)
  | .inl p => duplicate s false p
  | .inr p => duplicate s true p

theorem split_join (s : Carrier) (p : Sum (Pairs s) (Pairs s)) : split s (join s p)=p := by
  cases p <;> rfl

theorem join_split (s : Carrier) (p : Pairs (mixed s)) : join s (split s p)=p := by
  obtain ⟨⟨⟨out,a⟩,⟨other,b⟩⟩,h⟩ := p
  obtain ⟨rfl,_⟩ := (copy_compatible _ _ _ _).mp h
  cases out <;> rfl

/-- Rename occurrences and labels, preserving only the data used in the pairing. -/
structure Renaming (s t : Carrier) where
  f : s.Occ → t.Occ
  sameSlot : ∀ i, (t.name (f i)).slot=(s.name i).slot
  sameAxis : ∀ i, (t.name (f i)).axis=(s.name i).axis
  sameHistory : ∀ i, (t.name (f i)).history=(s.name i).history

def rename {s t : Carrier} (r : Renaming s t) (p : Pairs s) : Pairs t :=
  ⟨(r.f p.val.1,r.f p.val.2),by simpa only [compatible,r.sameSlot,r.sameAxis,r.sameHistory] using p.property⟩

def mixedRename {s t : Carrier} (r : Renaming s t) : Renaming (mixed s) (mixed t) where
  f p := (p.1,r.f p.2)
  sameSlot _ := rfl
  sameAxis p := r.sameAxis p.2
  sameHistory p := by change _ :: _ = _ :: _; rw [r.sameSlot,r.sameHistory]

theorem split_natural {s t : Carrier} (r : Renaming s t) (p : Pairs (mixed s)) :
    split t (rename (mixedRename r) p) = Sum.map (rename r) (rename r) (split s p) := by
  obtain ⟨⟨⟨out,a⟩,⟨other,b⟩⟩,h⟩ := p
  cases out <;> rfl

/-- A cross-source ordered pair comes with two output contributions of opposite
sign. Toggling the output is the cancellation involution, for either axis. -/
def coefficient (out source : Bool) : Int := if out && source then -1 else 1

theorem cross_cancels (out s t : Bool) (h : s≠t) (a b : Int) :
    (coefficient out s*a)*(coefficient out t*b) +
      (coefficient (!out) s*a)*(coefficient (!out) t*b) = 0 := by
  cases s <;> cases t <;> cases out <;> simp_all [coefficient,Int.mul_neg,Int.neg_mul,Int.add_left_neg,Int.add_right_neg]

theorem same_source_survives (out source : Bool) (a b : Int) :
    (coefficient out source*a)*(coefficient out source*b)=a*b := by
  cases out <;> cases source <;> simp [coefficient,Int.mul_neg,Int.neg_mul]

/-- Independently of the names, the signed output coordinates have the required
quadratic cardinality under the two-slot mixing. -/
theorem chart_size (x y : P) : norm (padd x y)+norm (psub x y)=2*(norm x+norm y) := by
  unfold norm padd psub; int_ring

end WitnessedDifference.RefinedMarkPairs
