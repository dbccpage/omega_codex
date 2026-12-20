import Init

/-!
# Independent and joint comparison reports
The control argument indexes every comparison the decoder must answer.
The cost is the number of realized messages for each encoder.
-/

namespace Aleph.TwoShipMemory

variable {A B K O U V : Type}

/-- The complete row of an A history, indexed by all B histories and controls. -/
def leftProfile (compare : A → B → K → O) (a : A) : B → K → O := compare a

/-- The complete column of a B history. -/
def rightProfile (compare : A → B → K → O) (b : B) : A → K → O :=
  fun a => compare a b

/-- A coordinator who sees both histories needs only the control-indexed profile. -/
def jointProfile (compare : A → B → K → O) (p : A × B) : K → O :=
  compare p.1 p.2

def Exact (compare : A → B → K → O) (qA : A → U) (qB : B → V) : Prop :=
  ∃ decode : U → V → K → O, ∀ a b k, decode (qA a) (qB b) k = compare a b k

theorem left_profile_preserved {compare : A → B → K → O} {qA : A → U} {qB : B → V}
    (h : Exact compare qA qB) {a a' : A} (collision : qA a = qA a') :
    leftProfile compare a = leftProfile compare a' := by
  obtain ⟨decode, correct⟩ := h
  funext b k
  exact (correct a b k).symm.trans ((congrArg (fun u => decode u (qB b) k)
    collision).trans (correct a' b k))

theorem right_profile_preserved {compare : A → B → K → O} {qA : A → U} {qB : B → V}
    (h : Exact compare qA qB) {b b' : B} (collision : qB b = qB b') :
    rightProfile compare b = rightProfile compare b' := by
  obtain ⟨decode, correct⟩ := h
  funext a k
  exact (correct a b k).symm.trans ((congrArg (fun v => decode (qA a) v k)
    collision).trans (correct a b' k))

def LeftMessage (compare : A → B → K → O) :=
  {row : B → K → O // ∃ a, leftProfile compare a = row}

def RightMessage (compare : A → B → K → O) :=
  {column : A → K → O // ∃ b, rightProfile compare b = column}

def leftMessage (compare : A → B → K → O) (a : A) : LeftMessage compare :=
  ⟨leftProfile compare a, a, rfl⟩

def rightMessage (compare : A → B → K → O) (b : B) : RightMessage compare :=
  ⟨rightProfile compare b, b, rfl⟩

/-- The separate row and column bounds are attained simultaneously. The decoder
chooses a representative of the column on the realized image. -/
theorem separate_profiles_exact (compare : A → B → K → O) :
    Exact compare (leftMessage compare) (rightMessage compare) := by
  classical
  refine ⟨fun row column k => row.val (Classical.choose column.property) k, ?_⟩
  intro a b k
  exact congrFun (congrFun (Classical.choose_spec (rightMessage compare b).property) a) k

def JointMessage (compare : A → B → K → O) :=
  {profile : K → O // ∃ p, jointProfile compare p = profile}

def jointMessage (compare : A → B → K → O) (p : A × B) : JointMessage compare :=
  ⟨jointProfile compare p, p, rfl⟩

/-- Equality of joint messages is exactly agreement at every control. -/
theorem joint_message_eq_iff (compare : A → B → K → O) (p p' : A × B) :
    jointMessage compare p = jointMessage compare p' ↔
      ∀ k, jointProfile compare p k = jointProfile compare p' k := by
  constructor
  · intro h k
    exact congrArg (fun m : JointMessage compare => m.val k) h
  · intro h
    exact Subtype.ext (funext h)

theorem joint_profile_preserved {compare : A → B → K → O} {q : A × B → U}
    {decode : U → K → O} (correct : ∀ p k, decode (q p) k = jointProfile compare p k)
    {p p' : A × B} (collision : q p = q p') :
    jointMessage compare p = jointMessage compare p' := by
  apply (joint_message_eq_iff compare p p').2
  intro k
  exact (correct p k).symm.trans ((congrArg (fun u => decode u k)
    collision).trans (correct p' k))

theorem joint_message_exact (compare : A → B → K → O) (p : A × B) (k : K) :
    (jointMessage compare p).val k = jointProfile compare p k := rfl

/-- If one control distinguishes every matched pair from all mismatches,
both independent encoders are injective. Sending the histories attains this bound. -/
theorem diagonal_forces_injective {G : Type} {compare : G → G → K → O} {qA : G → U}
    {qB : G → V} (h : Exact compare qA qB) (k : K)
    (left : ∀ a a', compare a a k = compare a' a k → a = a')
    (right : ∀ b b', compare b b k = compare b b' k → b = b') :
    (∀ ⦃a a'⦄, qA a = qA a' → a = a') ∧ (∀ ⦃b b'⦄, qB b = qB b' → b = b') :=
  ⟨fun {a a'} collision => left a a' (congrFun (congrFun (left_profile_preserved h collision) a) k),
   fun {b b'} collision => right b b' (congrFun (congrFun (right_profile_preserved h collision) b) k)⟩

theorem histories_exact (compare : A → B → K → O) : Exact compare id id :=
  ⟨compare, fun _ _ _ => rfl⟩

namespace Q8

/-- Signed axis labels `1,i,j,k,-1,-i,-j,-k`. This table models the finite readout. -/
abbrev History := Fin 8

def rotation (a : History) : Fin 4 := ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩

def negative (a : History) : Bool := 4 ≤ a.val

private def unsignedProduct (a b : Fin 4) : History :=
  match a.val, b.val with
  | 0, _ => ⟨b.val, Nat.lt_trans b.isLt (by decide)⟩
  | _, 0 => ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩
  | 1, 1 | 2, 2 | 3, 3 => 4
  | 1, 2 => 3
  | 2, 3 => 1
  | 3, 1 => 2
  | 2, 1 => 7
  | 3, 2 => 5
  | _, _ => 6

def flipSign (a : History) : History := ⟨(a.val + 4) % 8, Nat.mod_lt _ (by decide)⟩

def mul (a b : History) : History :=
  let u := unsignedProduct (rotation a) (rotation b)
  if negative a != negative b then flipSign u else u

def inv (a : History) : History :=
  if rotation a = 0 then a else flipSign a

def realPart (a : History) : Int :=
  if a = 0 then 1 else if a = 4 then -1 else 0

def contrast (a b t : History) : Int := realPart (mul (inv a) (mul t b))

theorem diagonal_left : ∀ a a' : History, contrast a a 0 = contrast a' a 0 → a = a' := by
  decide

theorem diagonal_right : ∀ b b' : History, contrast b b 0 = contrast b b' 0 → b = b' := by
  decide

theorem local_encoders_injective (controls : K → History) (k : K) (hk : controls k = 0)
    {qA : History → U} {qB : History → V}
    (h : Exact (fun a b c => contrast a b (controls c)) qA qB) :
    (∀ ⦃a a'⦄, qA a = qA a' → a = a') ∧ (∀ ⦃b b'⦄, qB b = qB b' → b = b') :=
  diagonal_forces_injective h k
    (fun a a' => by simpa only [hk] using diagonal_left a a')
    (fun b b' => by simpa only [hk] using diagonal_right b b')

theorem sign_loss : rotation 0 = rotation 4 ∧ contrast 0 0 0 = 1 ∧ contrast 4 0 0 = -1 := by
  decide

theorem relative_factor : ∀ a b t : History,
    contrast a b t = realPart (mul t (mul b (inv a))) := by
  decide

theorem every_relative_history_occurs : ∀ d : History, mul d (inv 0) = d := by
  decide

/-- Equal `A⁻¹B` can give different outcomes under a noncommuting later control. -/
theorem opposite_contrast_same_right_relative :
    mul (inv 0) 1 = mul (inv 2) 7 ∧
    contrast 0 1 1 = -1 ∧ contrast 2 7 1 = 1 := by
  decide

def allHistories : List History := List.ofFn id

theorem allHistories_complete (a : History) : a ∈ allHistories := by
  exact List.mem_ofFn.mpr ⟨a, rfl⟩

def effectiveControls (left right : List History) : List History :=
  left.flatMap fun l => right.map fun r => mul (inv l) r

def jointClassCount (left right : List History) : Nat :=
  (allHistories.map fun d => (effectiveControls left right).map fun t =>
    realPart (mul t d)).eraseDups.length

def cyclicI : List History := [0, 1, 4, 5]
def cyclicJ : List History := [0, 2, 4, 6]

theorem joint_counts :
    jointClassCount [0] [0] = 3 ∧ jointClassCount cyclicI [0] = 5 ∧
    jointClassCount cyclicI cyclicJ = 8 ∧ jointClassCount allHistories allHistories = 8 := by
  decide

/-- Sign composition after choosing the positive representatives of the four axes. -/
def correction (a b : Fin 4) : Bool := negative (unsignedProduct a b)

theorem sign_composition : ∀ a b : History,
    negative (mul a b) = ((negative a != negative b) != correction (rotation a) (rotation b)) := by
  decide

theorem no_homomorphic_section
    (sectionMap : Fin 4 → History) (splits : ∀ r, rotation (sectionMap r) = r)
    (preserves : ∀ r s, sectionMap (rotation (unsignedProduct r s)) =
      mul (sectionMap r) (sectionMap s)) : False := by
  have axisSquare : ∀ x : History, rotation x = 1 → mul x x = 4 := by decide
  have centerSquare : ∀ x : History, rotation x = 0 → mul x x = 0 := by decide
  have h1 := preserves 1 1
  have h0 := preserves 0 0
  change sectionMap 0 = mul (sectionMap 1) (sectionMap 1) at h1
  change sectionMap 0 = mul (sectionMap 0) (sectionMap 0) at h0
  rw [axisSquare _ (splits 1)] at h1
  rw [centerSquare _ (splits 0)] at h0
  exact (by decide : (4 : History) ≠ 0) (h1.symm.trans h0)

end Q8
end Aleph.TwoShipMemory
