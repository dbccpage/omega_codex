import Aleph.«1.2.0.0.32.LocalStrategyCapacity»
import Computation.PeelOneForm

namespace Computation.PeelCandidateBounds

/-- Coordinates in a chosen binary basis. -/
inductive Bits : Nat → Type
  | nil : Bits 0
  | cons (head : Bool) (tail : Bits n) : Bits (n+1)
  deriving DecidableEq

def zero : (n : Nat) → Bits n
  | 0 => .nil
  | n+1 => .cons false (zero n)

def plus : {n : Nat} → Bits n → Bits n → Bits n
  | 0,.nil,.nil => .nil
  | _+1,.cons a x,.cons b y => .cons (a ^^ b) (plus x y)

theorem plus_zero (u : Bits n) : plus u (zero n) = u := by
  induction u with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [plus,zero,ih]

theorem zero_plus (u : Bits n) : plus (zero n) u = u := by
  induction u with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [plus,zero,ih]

theorem plus_zero_iff (u v : Bits n) : plus u v = zero n ↔ u=v := by
  induction u with
  | nil => cases v; simp [plus,zero]
  | cons a xs ih =>
    cases v with
    | cons b ys => cases a <;> cases b <;> simp [plus,zero,ih]

def encode : {n : Nat} → Bits n → Nat
  | 0,.nil => 0
  | n+1,.cons b v => (if b then 2^n else 0)+encode v

theorem encode_lt (v : Bits n) : encode v < 2^n := by
  induction v with
  | nil => decide
  | @cons n b v ih => cases b <;> simp only [encode,if_true,if_false,Bool.false_eq_true,Nat.zero_add,Nat.pow_succ] <;> omega

def unpack : (n : Nat) → Nat → Bits n
  | 0,_ => .nil
  | n+1,j => if j<2^n then .cons false (unpack n j)
      else .cons true (unpack n (j-2^n))

theorem encode_unpack (n j : Nat) (hj : j<2^n) : encode (unpack n j)=j := by
  induction n generalizing j with
  | zero => change 0=j; change j<1 at hj; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hj
    unfold unpack; split <;> rename_i h
    · simp only [encode,Bool.false_eq_true,if_false,Nat.zero_add,ih j h]
    · simp only [encode,if_true,ih (j-2^n) (by omega)]; omega

theorem unpack_encode (v : Bits n) : unpack n (encode v)=v := by
  induction v with
  | nil => rfl
  | @cons n b v ih =>
    have h := encode_lt v
    cases b <;> simp [encode,unpack,h,ih]

def dot : {n : Nat} → Bits n → Bits n → Bool
  | 0,.nil,.nil => false
  | _+1,.cons a x,.cons b y => (a && b) ^^ dot x y

def coeff : (n : Nat) → (Bits n → Bool) → Bits n
  | 0,_ => .nil
  | n+1,f => .cons (f (.cons true (zero n))) (coeff n (fun v => f (.cons false v)))

/-- A linear form on the complement is determined by k binary coefficients. -/
theorem read_coeff (f : Bits n → Bool) (h0 : f (zero n) = false)
    (lin : ∀ x y, f (plus x y) = (f x ^^ f y)) (v : Bits n) :
    f v = dot (coeff n f) v := by
  induction n with
  | zero => cases v; exact h0
  | succ n ih =>
    cases v with
    | cons b v =>
      let tail := fun x : Bits n => f (.cons false x)
      have eq := ih tail h0 (fun x y => lin (.cons false x) (.cons false y)) v
      change f (.cons false v) = dot (coeff n (fun v => f (.cons false v))) v at eq
      cases b
      · simpa only [coeff,dot,Bool.and_false,Bool.false_xor] using eq
      · have h := lin (.cons true (zero n)) (.cons false v)
        simpa only [plus,Bool.true_xor,Bool.not_false,zero_plus,coeff,dot,Bool.and_true,←eq] using h

abbrev V (h k : Nat) := Bits h × Bits k
def vz (h k : Nat) : V h k := (zero h,zero k)
def add (x y : V h k) : V h k := (plus x.1 y.1,plus x.2 y.2)
def inK (x : V h k) := x.2 = zero k

/-- In split coordinates K has codimension k. An injective linear chart of
dimension k+1 whose nonzero vectors avoid the radical supplies a candidate. -/
theorem null_point (w : Bits (k+1) → V h k)
    (lin : ∀ x y, w (plus x y) = add (w x) (w y))
    (rad : V h k → Prop) (free : ∀ u, u ≠ zero _ → ¬ rad (w u)) :
    ∃ u, u≠zero _ ∧ inK (w u) ∧ ¬ rad (w u) := by
  let f := fun j => encode (w (unpack (k+1) j)).2
  have pos := Nat.two_pow_pos k
  obtain ⟨a,b,hab,hb,eq⟩ := OmegaCodex.LocalStrategyCapacity.collision_of_lt (2^(k+1)) (2^k)
    f (fun i _ => encode_lt _) (by rw [Nat.pow_succ]; omega)
  let x := unpack (k+1) a
  let y := unpack (k+1) b
  have xy : x≠y := by
    intro he; have hh := congrArg encode he
    change encode (unpack (k+1) a) = encode (unpack (k+1) b) at hh
    rw [encode_unpack _ _ (by omega),encode_unpack _ _ hb] at hh; omega
  have points : (w x).2 = (w y).2 := by
    simpa only [f,x,y,unpack_encode] using congrArg (unpack k) eq
  have ne := fun he => xy ((plus_zero_iff x y).mp he)
  exact ⟨plus x y,ne,by rw [lin]; exact (plus_zero_iff _ _).mpr points,free _ ne⟩

def Bilinear (b : V h k → V h k → Bool) :=
  (∀ x y z, b (add x y) z = (b x z ^^ b y z)) ∧
  (∀ x y z, b x (add y z) = (b x y ^^ b x z))

/-- The rank bound is an explicit parameterization of the entire row space by
two k-bit vectors. In particular it has at most 2^(2k) elements. -/
theorem low_rank (b : V h k → V h k → Bool) (bil : Bilinear b)
    (null : ∀ u v, b (u,zero k) (v,zero k) = false) :
    ∃ reconstruct : Bits k × Bits k → V h k → Bool,
      ∀ x, ∃ code, ∀ y, b x y = reconstruct code y := by
  let left := fun u : Bits h => ((u,zero k) : V h k)
  let right := fun z : Bits k => ((zero h,z) : V h k)
  have splitv (v : V h k) : add (left v.1) (right v.2) = v := by
    simp only [add,left,right,plus_zero,zero_plus]
  refine ⟨fun (c,z) y => dot c y.2 ^^ b (right z) y,?_⟩
  intro x
  let f := fun z => b (left x.1) (right z)
  have linear (s t) : f (plus s t) = (f s ^^ f t) := by
    have eq := bil.2 (left x.1) (right s) (right t)
    simpa only [right,left,add,zero_plus,f] using eq
  have at0 : f (zero k) = false := null x.1 (zero h)
  refine ⟨(coeff k f,x.2),?_⟩
  intro y
  have eq := bil.1 (left x.1) (right x.2) y
  have rest := bil.2 (left x.1) (left y.1) (right y.2)
  rw [splitv] at eq rest
  rw [eq,rest,null,Bool.false_xor]
  change (f y.2 ^^ b (right x.2) y) = (dot (coeff k f) y.2 ^^ b (right x.2) y)
  rw [read_coeff f at0 linear]

/-- A nonzero row annihilating K, either from K itself or after all
contractions of K vanish. This is an element of the row space. -/
theorem row_in_annihilator (b : V h k → V h k → Bool)
    (symm : ∀ x y, b x y = b y x) (null : ∀ u v, b (u,zero k) (v,zero k)=false)
    (nonzero : ∃ x y, b x y=true) :
    ∃ x, (∃ y, b x y=true) ∧ ∀ u, b x (u,zero k)=false := by
  let points (n : Nat) := (List.range (2^n)).map (unpack n)
  have mem {n : Nat} (v : Bits n) : v ∈ points n := List.mem_map.mpr ⟨encode v,List.mem_range.mpr (encode_lt v),unpack_encode v⟩
  let check := fun u : Bits h => (points h).any fun a => (points k).any fun q => b (u,zero k) (a,q)
  cases hit : (points h).any check with
  | true =>
    obtain ⟨u,_,hu⟩ := List.any_eq_true.mp hit
    obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hu
    obtain ⟨q,_,hq⟩ := List.any_eq_true.mp ha
    exact ⟨(u,zero k),⟨(a,q),hq⟩,null u⟩
  | false =>
    obtain ⟨x,y,xy⟩ := nonzero
    refine ⟨x,⟨y,xy⟩,?_⟩
    intro u
    rw [symm]
    cases hh : b (u,zero k) x with
    | false => rfl
    | true =>
      have ht : (points h).any check = true :=
        List.any_eq_true.mpr ⟨u,mem u,List.any_eq_true.mpr ⟨x.1,mem x.1,List.any_eq_true.mpr ⟨x.2,mem x.2,hh⟩⟩⟩
      rw [hit] at ht; contradiction

def branches : Nat → Nat | 0 => 1 | j+1 => branches j * (2^(j+2)-1) * (2^(2*(j+1))-1)
theorem first_budgets : (branches 1,branches 2,branches 3,branches 4) = (9,945,893025,7059362625) := by decide

def allBits (n : Nat) := (List.range (2^n)).map (unpack n)
theorem mem_all (v : Bits n) : v ∈ allBits n :=
  List.mem_map.mpr ⟨encode v,List.mem_range.mpr (encode_lt v),unpack_encode v⟩

def coordSpace (h k : Nat) : PeelOneForm.Space (V h k) where
  add := add
  elems := (allBits h).flatMap fun a => (allBits k).map fun q => (a,q)
  complete x := List.mem_flatMap.mpr ⟨x.1,mem_all _,List.mem_map.mpr ⟨x.2,mem_all _,rfl⟩⟩

instance (x : V h k) : Decidable (inK x) := inferInstanceAs (Decidable (x.2 = zero k))
def memberK (x : V h k) := decide (inK x)


/-- Instantiate the bound with the contraction of the original trilinear form
on any null K in a basis extending its basis. The witness gives a full row
encoding in at most 2k bits. -/
theorem contraction_rows (t : V h k → V h k → V h k → Bool)
    (tri : PeelOneForm.Trilinear (coordSpace h k) t)
    (nul : PeelOneForm.Null t (@memberK h k)) (u : Bits h) :
    ∃ read : Bits k × Bits k → V h k → Bool,
      ∀ x, ∃ code, ∀ y, t (u,zero k) x y = read code y := by
  apply low_rank
  · constructor
    · intro x y z
      rw [tri.swap23 _ _ z,tri.swap23 _ x z,tri.swap23 _ y z]
      exact tri.add3 _ _ x y
    · exact tri.add3 (u,zero k)
  · intro v w
    apply nul
    all_goals simp [memberK,inK]

/-- Each level multiplies the number of candidate subtrees by the number of
nonzero short-window codes and nonzero row codes. -/
theorem tree_bound (j : Nat) (counts : List Nat)
    (arity : counts.length ≤ (2^(j+2)-1)*(2^(2*(j+1))-1))
    (children : ∀ v ∈ counts, v ≤ branches j) : counts.sum ≤ branches (j+1) := by
  have bound (cs : List Nat) (hc : ∀ v ∈ cs, v ≤ branches j) :
      cs.sum ≤ cs.length*branches j := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have h := hc c (List.mem_cons_self ..)
      have rest := ih (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have res := Nat.le_trans (bound counts children) (Nat.mul_le_mul_right (branches j) arity)
  simpa only [branches,Nat.mul_assoc,Nat.mul_comm (branches j)] using res


end Computation.PeelCandidateBounds
