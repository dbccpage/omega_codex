import AutoPFinite.Relations

namespace AutoPFinite

inductive Prim where
  | record (r : RowType) | set (r : RowType) | field (index : Nat)
  | add | sub | mul | eq | ne | lt | le | gt | ge | not
  | cast (s : Scalar) | union | count | some | none (r : RowType) | isSome | unwrap
  | allows | key (indices : List Nat)
  deriving DecidableEq, Repr

/- These constructors declare the primitive signatures. They are not arbitrary
   user functions carrying an assumed preservation hypothesis. -/
inductive Op : Prim → List Ty → Ty → Type where
  | record (r) : Op (.record r) (r.fields.map fun f => .scalar f.2) (.row r)
  | set (r) (n) : Op (.set r) (List.replicate n (.row r)) (.rel r)
  | field (p : Column r.fields i s) : Op (.field i) [.row r] (.scalar s)
  | add : Op .add [.scalar .nat, .scalar .nat] (.scalar .nat)
  | sub : Op .sub [.scalar .nat, .scalar .nat] (.scalar .nat)
  | mul : Op .mul [.scalar .nat, .scalar .nat] (.scalar .nat)
  | eq (t) : Op .eq [t, t] (.scalar .bool)
  | ne (t) : Op .ne [t, t] (.scalar .bool)
  | lt (s) : Op .lt [.scalar s, .scalar s] (.scalar .bool)
  | le (s) : Op .le [.scalar s, .scalar s] (.scalar .bool)
  | gt (s) : Op .gt [.scalar s, .scalar s] (.scalar .bool)
  | ge (s) : Op .ge [.scalar s, .scalar s] (.scalar .bool)
  | not : Op .not [.scalar .bool] (.scalar .bool)
  | cast (s) : Op (.cast s) [.scalar .nat] (.scalar s)
  | union (r) : Op .union [.rel r, .rel r] (.rel r)
  | count (r) : Op .count [.rel r] (.scalar .nat)
  | some (r) : Op .some [.row r] (.option r)
  | none (r) : Op (.none r) [] (.option r)
  | isSome (r) : Op .isSome [.option r] (.scalar .bool)
  | unwrap (r) : Op .unwrap [.option r, .row r] (.row r)
  | allows (ms) : Op .allows [.scalar .mask, .scalar (.enum "Edge" ms)] (.scalar .bool)
  | key (r) (indices) (valid : ∀ i ∈ indices, i < r.fields.length) :
      Op (.key indices) [.rel r] (.rel r)

def signature : (p : Prim) → (ts : List Ty) → Option (Σ t, Op p ts t)
  | .record r, ts =>
    if h : (r.fields.map fun f => Ty.scalar f.2) = ts then
      pure ⟨.row r, h ▸ Op.record r⟩ else none
  | .set r, ts =>
    if h : List.replicate ts.length (Ty.row r) = ts then
      pure ⟨.rel r, h ▸ Op.set r ts.length⟩ else none
  | .field i, [.row r] => do
    let ⟨s, slot⟩ ← column r.fields i
    pure ⟨.scalar s, .field slot⟩
  | .add, [.scalar .nat, .scalar .nat] => pure ⟨_, .add⟩
  | .sub, [.scalar .nat, .scalar .nat] => pure ⟨_, .sub⟩
  | .mul, [.scalar .nat, .scalar .nat] => pure ⟨_, .mul⟩
  | .eq, [a, b] => if h : a = b then pure ⟨_, by cases h; exact Op.eq a⟩ else none
  | .ne, [a, b] => if h : a = b then pure ⟨_, by cases h; exact Op.ne a⟩ else none
  | .lt, [.scalar a, .scalar b] => if h : a = b then pure ⟨_, by cases h; exact Op.lt a⟩ else none
  | .le, [.scalar a, .scalar b] => if h : a = b then pure ⟨_, by cases h; exact Op.le a⟩ else none
  | .gt, [.scalar a, .scalar b] => if h : a = b then pure ⟨_, by cases h; exact Op.gt a⟩ else none
  | .ge, [.scalar a, .scalar b] => if h : a = b then pure ⟨_, by cases h; exact Op.ge a⟩ else none
  | .not, [.scalar .bool] => pure ⟨_, .not⟩
  | .cast s, [.scalar .nat] => pure ⟨_, .cast s⟩
  | .union, [.rel a, .rel b] => if h : a = b then pure ⟨_, by cases h; exact Op.union a⟩ else none
  | .count, [.rel r] => pure ⟨_, .count r⟩
  | .some, [.row r] => pure ⟨_, .some r⟩
  | .none r, [] => pure ⟨_, .none r⟩
  | .isSome, [.option r] => pure ⟨_, .isSome r⟩
  | .unwrap, [.option a, .row b] => if h : a = b then pure ⟨_, by cases h; exact Op.unwrap a⟩ else none
  | .allows, [.scalar .mask, .scalar (.enum "Edge" ms)] => pure ⟨_, .allows ms⟩
  | .key indices, [.rel r] =>
    if h : ∀ i ∈ indices, i < r.fields.length then pure ⟨_, .key r indices h⟩ else none
  | _, _ => none

def Env.cells : (fs : Heading) → Env (fs.map fun f => .scalar f.2) → Cells fs
  | [], .nil => .nil
  | _ :: fs, .cons x xs => .cons x (xs.cells fs)

def Env.repeated : (n : Nat) → Env (List.replicate n t) → List (Val t)
  | 0, .nil => []
  | n+1, .cons x xs => x :: xs.repeated n

def valueEq : (t : Ty) → Val t → Val t → Bool
  | .rel _, a, b => a.all (fun x => decide (x ∈ b)) && b.all (fun x => decide (x ∈ a))
  | .scalar _, a, b => decide (a = b)
  | .row _, a, b => decide (a = b)
  | .option _, a, b => decide (a = b)

def rowsCanonical (xs : List (Cells fs)) : List (Cells fs) :=
  (canonical xs).mergeSort fun a b => keyLE a.data b.data

theorem rows_canonical_membership (x : Cells fs) (xs : List (Cells fs)) :
    x ∈ rowsCanonical xs ↔ x ∈ xs := by simp [rowsCanonical]

theorem rows_canonical_nodup (xs : List (Cells fs)) : (rowsCanonical xs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (canonical_nodup xs)

def runOp : Op p ts t → Env ts → Result (Val t)
  | .record r, env => .ok (env.cells r.fields)
  | .set _ n, env => .ok (rowsCanonical (env.repeated n))
  | .field p, .cons r .nil => .ok (p.get r)
  | .add, .cons a (.cons b .nil) => checkedNat (a.val + b.val)
  | .sub, .cons a (.cons b .nil) =>
    if b.val ≤ a.val then checkedNat (a.val - b.val) else .error .stopped
  | .mul, .cons a (.cons b .nil) => checkedNat (a.val * b.val)
  | .eq t, .cons a (.cons b .nil) => .ok (boolCell (valueEq t a b))
  | .ne t, .cons a (.cons b .nil) => .ok (boolCell (!(valueEq t a b)))
  | .lt _, .cons a (.cons b .nil) => .ok (boolCell (a.val < b.val))
  | .le _, .cons a (.cons b .nil) => .ok (boolCell (a.val ≤ b.val))
  | .gt _, .cons a (.cons b .nil) => .ok (boolCell (a.val > b.val))
  | .ge _, .cons a (.cons b .nil) => .ok (boolCell (a.val ≥ b.val))
  | .not, .cons a .nil => .ok (boolCell (!cellBool a))
  | .cast s, .cons a .nil =>
    if h : a.val < s.bound then .ok ⟨a.val, h⟩ else .error .refused
  | .union _, .cons a (.cons b .nil) => .ok (rowsCanonical (a ++ b))
  | .count _, .cons a .nil => checkedCount a
  | .some _, .cons a .nil => .ok (some a)
  | .none _, .nil => .ok none
  | .isSome _, .cons a .nil => .ok (boolCell a.isSome)
  | .unwrap _, .cons a (.cons b .nil) => .ok (a.getD b)
  | .allows _, .cons a (.cons b .nil) => .ok (boolCell (a.val.testBit b.val))
  | .key _ indices _, .cons a .nil => keyGuard indices a

def queryM (predicate : α → Result Bool) (project : α → Result (Cells fs))
    (rows : List α) : Result (List (Cells fs)) := do
  let out ← collect (fun row => do
    if ← predicate row then pure [← project row] else pure []) rows
  pure (rowsCanonical out)

def joinM (predicate : α → β → Result Bool) (project : α → β → Result (Cells fs))
    (left : List α) (right : List β) : Result (List (Cells fs)) := do
  let out ← collect (fun a => collect (fun b => do
    if ← predicate a b then pure [← project a b] else pure []) right) left
  pure (rowsCanonical out)

inductive Raw where
  | lit (s : Scalar) (n : Nat)
  | var (i : Nat)
  | app (p : Prim) (args : List Raw)
  | ite (condition yes no : Raw)
  | and (left right : Raw)
  | or (left right : Raw)
  | bind (value body : Raw)
  | query (source predicate project : Raw)
  | join (left right predicate project : Raw)
  | sum (source key : Raw)
  | minimum (source : Raw) (keys : List Raw)
  deriving Repr

inductive Scalars : List Ty → Type where
  | nil : Scalars []
  | cons : Scalars ts → Scalars (.scalar s :: ts)

def scalarTypes : (ts : List Ty) → Option (Scalars ts)
  | [] => some .nil
  | .scalar _ :: ts => Scalars.cons <$> scalarTypes ts
  | _ => none

def Scalars.data : Scalars ts → Env ts → List Nat
  | .nil, .nil => []
  | .cons p, .cons x xs => x.val :: p.data xs

mutual
inductive Deriv : List Ty → Raw → Ty → Type where
  | lit (h : n < s.bound) : Deriv ctx (.lit s n) (.scalar s)
  | var (p : Slot ctx i t) : Deriv ctx (.var i) t
  | app (op : Op p ts t) (args : Args ctx es ts) : Deriv ctx (.app p es) t
  | ite : Deriv ctx c (.scalar .bool) → Deriv ctx a t → Deriv ctx b t → Deriv ctx (.ite c a b) t
  | and : Deriv ctx a (.scalar .bool) → Deriv ctx b (.scalar .bool) → Deriv ctx (.and a b) (.scalar .bool)
  | or : Deriv ctx a (.scalar .bool) → Deriv ctx b (.scalar .bool) → Deriv ctx (.or a b) (.scalar .bool)
  | bind : Deriv ctx a u → Deriv (u :: ctx) b t → Deriv ctx (.bind a b) t
  | query : Deriv ctx source (.rel r) → Deriv (.row r :: ctx) predicate (.scalar .bool) →
      Deriv (.row r :: ctx) project (.row q) → Deriv ctx (.query source predicate project) (.rel q)
  | join : Deriv ctx left (.rel r) → Deriv ctx right (.rel s) →
      Deriv (.row s :: .row r :: ctx) predicate (.scalar .bool) →
      Deriv (.row s :: .row r :: ctx) project (.row q) → Deriv ctx (.join left right predicate project) (.rel q)
  | sum : Deriv ctx source (.rel r) → Deriv (.row r :: ctx) key (.scalar .nat) → Deriv ctx (.sum source key) (.scalar .nat)
  | minimum : Deriv ctx source (.rel r) → Args (.row r :: ctx) keys ts → Scalars ts →
      (nonempty : keys ≠ []) → Deriv ctx (.minimum source keys) (.option r)
inductive Args : List Ty → List Raw → List Ty → Type where
  | nil : Args ctx [] []
  | cons : Deriv ctx e t → Args ctx es ts → Args ctx (e :: es) (t :: ts)
end

/- A declarative typing relation, independent of the executable checker. -/
mutual
inductive Typed : List Ty → Raw → Ty → Prop where
  | lit (h : n < s.bound) : Typed ctx (.lit s n) (.scalar s)
  | var (p : Slot ctx i t) : Typed ctx (.var i) t
  | app (op : Op p ts t) : TypedArgs ctx es ts → Typed ctx (.app p es) t
  | ite : Typed ctx c (.scalar .bool) → Typed ctx a t → Typed ctx b t → Typed ctx (.ite c a b) t
  | and : Typed ctx a (.scalar .bool) → Typed ctx b (.scalar .bool) → Typed ctx (.and a b) (.scalar .bool)
  | or : Typed ctx a (.scalar .bool) → Typed ctx b (.scalar .bool) → Typed ctx (.or a b) (.scalar .bool)
  | bind : Typed ctx a u → Typed (u :: ctx) b t → Typed ctx (.bind a b) t
  | query : Typed ctx source (.rel r) → Typed (.row r :: ctx) predicate (.scalar .bool) →
      Typed (.row r :: ctx) project (.row q) → Typed ctx (.query source predicate project) (.rel q)
  | join : Typed ctx left (.rel r) → Typed ctx right (.rel s) →
      Typed (.row s :: .row r :: ctx) predicate (.scalar .bool) →
      Typed (.row s :: .row r :: ctx) project (.row q) → Typed ctx (.join left right predicate project) (.rel q)
  | sum : Typed ctx source (.rel r) → Typed (.row r :: ctx) key (.scalar .nat) → Typed ctx (.sum source key) (.scalar .nat)
  | minimum : Typed ctx source (.rel r) → TypedArgs (.row r :: ctx) keys ts → Scalars ts →
      keys ≠ [] → Typed ctx (.minimum source keys) (.option r)
inductive TypedArgs : List Ty → List Raw → List Ty → Prop where
  | nil : TypedArgs ctx [] []
  | cons : Typed ctx e t → TypedArgs ctx es ts → TypedArgs ctx (e :: es) (t :: ts)
end

mutual
theorem typingProof : Deriv ctx e t → Typed ctx e t
  | .lit h => .lit h
  | .var p => .var p
  | .app op args => .app op (argsProof args)
  | .ite c a b => .ite (typingProof c) (typingProof a) (typingProof b)
  | .and a b => .and (typingProof a) (typingProof b)
  | .or a b => .or (typingProof a) (typingProof b)
  | .bind a b => .bind (typingProof a) (typingProof b)
  | .query s p v => .query (typingProof s) (typingProof p) (typingProof v)
  | .join l r p v => .join (typingProof l) (typingProof r) (typingProof p) (typingProof v)
  | .sum s k => .sum (typingProof s) (typingProof k)
  | .minimum s k scalars ne => .minimum (typingProof s) (argsProof k) scalars ne
theorem argsProof : Args ctx es ts → TypedArgs ctx es ts
  | .nil => .nil
  | .cons e es => .cons (typingProof e) (argsProof es)
end

/- Fuel measures expression depth, independently of a finite argument list's width. -/
def elaborateArgs (compile : (e : Raw) → Option (Σ t, Deriv ctx e t)) :
    (es : List Raw) → Option (Σ ts, Args ctx es ts)
  | [] => some ⟨[], .nil⟩
  | e :: es => do
    let ⟨t, de⟩ ← compile e
    let ⟨ts, ds⟩ ← elaborateArgs compile es
    pure ⟨t :: ts, .cons de ds⟩

def check (fuel : Nat) (ctx : List Ty) (e : Raw) : Option (Σ t, Deriv ctx e t) :=
  match fuel with
  | 0 => do none
  | f+1 =>
    match e with
    | .lit s n => do if h : n < s.bound then pure ⟨_, .lit h⟩ else none
    | .var i => do let ⟨t, p⟩ ← slot ctx i; pure ⟨t, .var p⟩
    | .app p es => do
      let ⟨ts, args⟩ ← elaborateArgs (check f ctx) es
      let ⟨t, op⟩ ← signature p ts
      pure ⟨t, .app op args⟩
    | .ite c a b => do
      let ⟨.scalar .bool, dc⟩ ← check f ctx c | none
      let ⟨ta, da⟩ ← check f ctx a
      let ⟨tb, db⟩ ← check f ctx b
      if h : ta = tb then pure ⟨ta, .ite dc da (by cases h; exact db)⟩ else none
    | .and a b => do
      let ⟨.scalar .bool, da⟩ ← check f ctx a | none
      let ⟨.scalar .bool, db⟩ ← check f ctx b | none
      pure ⟨_, .and da db⟩
    | .or a b => do
      let ⟨.scalar .bool, da⟩ ← check f ctx a | none
      let ⟨.scalar .bool, db⟩ ← check f ctx b | none
      pure ⟨_, .or da db⟩
    | .bind a b => do
      let ⟨ta, da⟩ ← check f ctx a
      let ⟨tb, db⟩ ← check f (ta :: ctx) b
      pure ⟨tb, .bind da db⟩
    | .query s p v => do
      let ⟨.rel r, ds⟩ ← check f ctx s | none
      let ⟨.scalar .bool, dp⟩ ← check f (.row r :: ctx) p | none
      let ⟨.row q, dv⟩ ← check f (.row r :: ctx) v | none
      pure ⟨.rel q, .query ds dp dv⟩
    | .join l r p v => do
      let ⟨.rel a, dl⟩ ← check f ctx l | none
      let ⟨.rel b, dr⟩ ← check f ctx r | none
      let ⟨.scalar .bool, dp⟩ ← check f (.row b :: .row a :: ctx) p | none
      let ⟨.row q, dv⟩ ← check f (.row b :: .row a :: ctx) v | none
      pure ⟨.rel q, .join dl dr dp dv⟩
    | .sum s k => do
      let ⟨.rel r, ds⟩ ← check f ctx s | none
      let ⟨.scalar .nat, dk⟩ ← check f (.row r :: ctx) k | none
      pure ⟨_, .sum ds dk⟩
    | .minimum s keys => do
      let ⟨.rel r, ds⟩ ← check f ctx s | none
      let ⟨ts, dk⟩ ← elaborateArgs (check f (.row r :: ctx)) keys
      let scalars ← scalarTypes ts
      if h : keys ≠ [] then pure ⟨_, .minimum ds dk scalars h⟩ else none
theorem checker_sound {fuel ctx e t} {d : Deriv ctx e t}
    (_accepted : check fuel ctx e = some ⟨t, d⟩) : Typed ctx e t := typingProof d

def runArgs (run : ∀ {e t}, Deriv ctx e t → Result (Val t)) :
    Args ctx es ts → Result (Env ts)
  | .nil => .ok .nil
  | .cons a as => do pure (.cons (← run a) (← runArgs run as))

def evaluate (fuel : Nat) (d : Deriv ctx e t) (env : Env ctx) : Result (Val t) :=
  match fuel with
  | 0 => do .error .stopped
  | f+1 =>
    match d with
    | .lit h => do .ok ⟨_, h⟩
    | .var p => do .ok (p.get env)
    | .app op args => do runOp op (← runArgs (fun d => evaluate f d env) args)
    | .ite c a b => do if cellBool (← evaluate f c env) then evaluate f a env else evaluate f b env
    | .and a b => do if cellBool (← evaluate f a env) then evaluate f b env else .ok (boolCell false)
    | .or a b => do if cellBool (← evaluate f a env) then .ok (boolCell true) else evaluate f b env
    | .bind a b => do evaluate f b (.cons (← evaluate f a env) env)
    | .query s p v => do
      let rows ← evaluate f s env
      queryM (fun row => cellBool <$> evaluate f p (.cons row env))
        (fun row => evaluate f v (.cons row env)) rows
    | .join l r p v => do
      let left ← evaluate f l env
      let right ← evaluate f r env
      joinM (fun a b => cellBool <$> evaluate f p (.cons b (.cons a env)))
        (fun a b => evaluate f v (.cons b (.cons a env))) left right
    | .sum s k => do
      let rows ← evaluate f s env
      sumM (fun row => evaluate f k (.cons row env)) rows ⟨0, by decide⟩
    | .minimum s ks scalars _ => do
      let rows ← evaluate f s env
      let keyed ← keysM (fun row => do pure (scalars.data (← runArgs (fun d => evaluate f d (.cons row env)) ks))) rows []
      chooseMin keyed
/- The typed evaluator constructs bounded cells/rows; it does not run an
   untyped evaluator and assume that a postcondition checker accepted it. -/
theorem successful_evaluation_preserves_type {fuel ctx e t} (d : Deriv ctx e t)
    (env : Env ctx) (v : Val t) (_ran : evaluate fuel d env = .ok v) :
    Typed ctx e t ∧ ValueTyped t (eraseVal t v) :=
  ⟨typingProof d, erase_value_typed t v⟩

def execute (checkFuel evalFuel : Nat) (e : Raw) : Result (Ty × Data) :=
  match check checkFuel [] e with
  | none => .error .refused
  | some ⟨t, d⟩ => do pure (t, eraseVal t (← evaluate evalFuel d .nil))

theorem execute_success_typed {cf ef e t data} (h : execute cf ef e = .ok (t, data)) :
    Typed [] e t ∧ ValueTyped t data := by
  unfold execute at h
  split at h
  next => cases h
  next u d hc =>
    cases he : evaluate ef d .nil with
    | error reason => rw [he] at h; cases h
    | ok value =>
      simp [he] at h
      cases h
      exact ⟨typingProof d, erase_value_typed _ value⟩

/- Both forms expand a checked acyclic function body with explicit arguments.
   Argument shifting/substitution in the Rust adapter remains a tested bridge. -/
def explicitCall (args : List Raw) (body : Raw) : Raw := args.foldr Raw.bind body
def receiverCall (receiver : Raw) (args : List Raw) (body : Raw) : Raw :=
  .bind receiver (args.foldr Raw.bind body)

theorem receiver_lowering (receiver : Raw) (args : List Raw) (body : Raw) :
    receiverCall receiver args body = explicitCall (receiver :: args) body := rfl

theorem receiver_value_preservation (cf ef : Nat) (receiver : Raw) (args : List Raw) (body : Raw) :
    execute cf ef (receiverCall receiver args body) =
      execute cf ef (explicitCall (receiver :: args) body) := rfl

structure PureExecution where
  outcome : Result (Ty × Data)
  reads : List Nat
  readPrice : Nat

def runPure (cf ef : Nat) (e : Raw) : PureExecution := ⟨execute cf ef e, [], 0⟩

theorem pure_has_no_observations (cf ef : Nat) (e : Raw) :
    (runPure cf ef e).reads = [] ∧ (runPure cf ef e).readPrice = 0 := ⟨rfl, rfl⟩

end AutoPFinite
