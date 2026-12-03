namespace ComputationReview.Weight

abbrev Word := List Bool
abbrev Profile := Nat → Nat

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_complete (n : Nat) (w : Word) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ n ih =>
    rw [words, List.mem_append]
    constructor
    · rintro (left | right)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp left
        exact congrArg Nat.succ ((ih v).mp hv)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp right
        exact congrArg Nat.succ ((ih v).mp hv)
    · intro len
      cases w with
      | nil => cases len
      | cons b v =>
        have hv := (ih v).mpr (Nat.succ.inj len)
        cases b with
        | false => exact Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)
        | true => exact Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem words_unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply List.nodup_append.mpr
    have side (b : Bool) : ((words n).map (b :: ·)).Nodup :=
      List.Pairwise.map _ (fun _ _ h eq => h (List.cons.inj eq).2) ih
    refine ⟨side false, side true, ?_⟩
    intro a ha b hb eq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    cases eq

def ones : Word → Nat
  | [] => 0
  | false :: w => ones w
  | true :: w => ones w + 1

def bucket (p : Word → Bool) (n s : Nat) : Nat :=
  (words n).countP fun w => p w && (ones w == s)

def join (a b : Profile) : Profile
  | 0 => a 0
  | s+1 => a (s+1) + b s

def liftFree (a : Profile) := join a a

def pad : Nat → Profile → Profile
  | 0, a => a
  | f+1, a => liftFree (pad f a)

def keep : List Bool → Word → Word
  | m::ms, b::bs => if m then b :: keep ms bs else keep ms bs
  | _, _ => []

private theorem count_false (xs : List Word) : xs.countP (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih

private theorem beq_step (x y : Nat) : (x+1 == y+1) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Nat.succ.injEq]

theorem bucket_step (p : Word → Bool) (n : Nat) :
    bucket p (n+1) = join (bucket (p ∘ (false :: ·)) n) (bucket (p ∘ (true :: ·)) n) := by
  funext s
  cases s with
  | zero =>
    simp only [bucket, words, List.countP_append, List.countP_map, Function.comp_def, ones,
      show ∀ x : Nat, (x+1 == 0) = false from fun _ => rfl, Bool.and_false,
      count_false, Nat.add_zero, join, Function.comp_apply]
  | succ s =>
    simp only [bucket, words, List.countP_append, List.countP_map, Function.comp_def, ones,
      beq_step, join,
      Function.comp_apply]

private theorem join_commutes (a b : Profile) :
    join (liftFree a) (liftFree b) = liftFree (join a b) := by
  funext s
  cases s with
  | zero => rfl
  | succ s =>
    cases s <;> simp [join, liftFree] <;> omega

private theorem pad_join (a b : Profile) (f : Nat) :
    join (pad f a) (pad f b) = pad f (join a b) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [pad, pad, pad, join_commutes, ih]

/-- Each false mask entry suppresses an independent Boolean coordinate.
    True entries retain their original order, wherever they occur. -/
theorem full_profile (mask : List Bool) (p : Word → Bool) :
    bucket (fun w => p (keep mask w)) mask.length =
      pad (mask.count false) (bucket p (mask.count true)) := by
  induction mask generalizing p with
  | nil =>
    funext s
    simp [bucket, words, ones, keep, pad]
  | cons m ms ih =>
    cases m with
    | false =>
      rw [List.length_cons, bucket_step]
      change join (bucket (fun w => p (keep ms w)) ms.length)
                  (bucket (fun w => p (keep ms w)) ms.length) = _
      rw [ih]
      simp [pad, liftFree]
    | true =>
      rw [List.length_cons, bucket_step]
      change join (bucket (fun w => p (false :: keep ms w)) ms.length)
                  (bucket (fun w => p (true :: keep ms w)) ms.length) = _
      rw [ih (fun w => p (false :: w)), ih (fun w => p (true :: w)), pad_join]
      simp [bucket_step, Function.comp_def]

theorem recover_profile {a b : Profile} (f : Nat) (same : pad f a = pad f b) : a = b := by
  induction f with
  | zero => exact same
  | succ f ih =>
    apply ih
    funext s
    induction s with
    | zero => exact congrFun same 0
    | succ s prev =>
      have eq := congrFun same (s+1)
      change pad f a (s+1) + pad f a s = pad f b (s+1) + pad f b s at eq
      omega

def positive (w : Word) := w.headD false
def negative (w : Word) := !(w.headD false)

theorem equal_totals_distinct_size_one :
    (words 3).countP (fun w => positive (keep [false,true,false] w)) = 4 ∧
    (words 3).countP (fun w => negative (keep [false,true,false] w)) = 4 ∧
    bucket (fun w => positive (keep [false,true,false] w)) 3 1 = 1 ∧
    bucket (fun w => negative (keep [false,true,false] w)) 3 1 = 2 := by decide

/-- Nine-port coordinates in the source's order, with boundary ports 0,1,2. -/
def patch : List (Nat × Nat × Nat) :=
  [(3,4,5),(6,7,8),(1,4,7),(2,5,8),(0,4,8),(1,5,6),(2,3,7),(0,5,7),(1,3,8),(2,4,6)]

def colored (code : Nat) := patch.all fun (a,b,c) =>
  code.testBit a != code.testBit b || code.testBit b != code.testBit c

def weightAt (code arity : Nat) := ((List.range arity).filter code.testBit).length

set_option maxRecDepth 4096 in
theorem patch_profiles :
    (((List.range 512).filter colored).map fun code => (weightAt code 3, weightAt code 9)) =
      [(3,5),(0,4)] := by decide

end ComputationReview.Weight
