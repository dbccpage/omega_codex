import WitnessedDifference.F2.DyadicSchedules

namespace WitnessedDifference.BlochDecay

open FiniteHermitianization

structure V where
  x : Q
  y : Q
  z : Q
deriving DecidableEq

def dot (u v : V) := u.x*v.x + u.y*v.y + u.z*v.z
def scale (a : Q) (v : V) : V := ⟨a*v.x,a*v.y,a*v.z⟩
def diff (u v : V) : V := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def distSq (u v : V) := dot (diff u v) (diff u v)

/-- The three basis images of the rational orthogonal map. Reflections also
satisfy the result. Proper rotations are included. -/
structure Frame where
  a : V
  b : V
  c : V
  aa : dot a a = 1
  bb : dot b b = 1
  cc : dot c c = 1
  ab : dot a b = 0
  ac : dot a c = 0
  bc : dot b c = 0

def add (u v : V) : V := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩

def turn (f : Frame) (v : V) : V :=
  add (add (scale v.x f.a) (scale v.y f.b)) (scale v.z f.c)

private theorem dot_add_l (u v w : V) : dot (add u v) w = dot u w + dot v w := by
  simp only [dot,add]; rat_ring

private theorem dot_scale_l (k : Q) (u v : V) : dot (scale k u) v = k * dot u v := by
  simp only [dot,scale]; rat_ring

private theorem dot_symm (u v : V) : dot u v = dot v u := by
  simp only [dot,Q.mul_comm]

private theorem dot_add_r (u v w : V) : dot u (add v w) = dot u v + dot u w := by
  rw [dot_symm, dot_add_l, dot_symm v u, dot_symm w u]

private theorem dot_scale_r (k : Q) (u v : V) : dot u (scale k v) = k * dot u v := by
  rw [dot_symm, dot_scale_l, dot_symm v u]

theorem turn_length (f : Frame) (v : V) : dot (turn f v) (turn f v) = dot v v := by
  simp only [turn,dot_add_l,dot_add_r,dot_scale_l,dot_scale_r,
    f.aa,f.bb,f.cc,f.ab,f.ac,f.bc,(dot_symm f.b f.a).trans f.ab,
    (dot_symm f.c f.a).trans f.ac,(dot_symm f.c f.b).trans f.bc,
    Q.mul_zero,Q.zero_add,Q.add_zero,Q.mul_one]
  rfl

def step (f : Frame) (p : Q) (v : V) := scale (1-p) (turn f v)

theorem step_dist (f : Frame) (p : Q) (v w : V) :
    distSq (step f p v) (step f p w) = ((1-p)*(1-p)) * distSq v w := by
  have lin : diff (step f p v) (step f p w) = scale (1-p) (turn f (diff v w)) := by
    unfold step
    generalize 1-p = k
    apply V.mk.injEq .. |>.mpr
    simp only [diff,scale,turn,add,Q.sub_mul]
    refine ⟨?_,?_,?_⟩ <;> rat_ring
  have hs (s : Q) (u : V) : dot (scale s u) (scale s u) = (s*s) * dot u u := by
    simp only [dot,scale]; rat_ring
  simp only [distSq, lin, hs, turn_length]

def history (events : List (Frame × Q)) (v : V) :=
  events.foldl (fun u e => step e.1 e.2 u) v

def attenuation : List (Frame × Q) → Rat
  | [] => 1
  | (_,p)::rest => (1-p)*attenuation rest

theorem history_dist (events : List (Frame × Q)) (v w : V) :
    distSq (history events v) (history events w) = (attenuation events * attenuation events) * distSq v w := by
  induction events generalizing v w with
  | nil => simp only [history, List.foldl_nil, attenuation, Q.one_mul]
  | cons e es ih =>
    change distSq (history es (step e.1 e.2 v)) (history es (step e.1 e.2 w)) = _
    rw [ih,step_dist]
    simp only [attenuation]; rat_ring

/-- Entries of the square of the traceless Hermitian Bloch matrix, using
(a,b) for a+bi. Conjugate off-diagonal entries are (x,-y) and (x,y). -/
abbrev Gaussian := Q × Q
def cmul (s t : Gaussian) : Gaussian := (s.1*t.1-s.2*t.2,s.1*t.2+s.2*t.1)
def cadd (s t : Gaussian) : Gaussian := (s.1+t.1,s.2+t.2)
def pauli (v : V) : Bool → Bool → Gaussian
  | false,false => (v.z,0)
  | false,true => (v.x,-v.y)
  | true,false => (v.x,v.y)
  | true,true => (-v.z,0)

theorem pauli_square (v : V) (i j : Bool) :
    cadd (cmul (pauli v i false) (pauli v false j))
         (cmul (pauli v i true) (pauli v true j)) =
         (if i=j then dot v v else 0, 0) := by
  cases i <;> cases j <;> simp only [pauli, cadd, cmul, dot, reduceCtorEq, if_false, if_true, Prod.mk.injEq] <;> constructor <;> rat_ring

open Lean.Grind Std ConstructiveOrderedField ConstructiveRationalHost F2DyadicSchedules
attribute [local instance] Semiring.natCast

private theorem power_nonneg (a : Q) (h : 0 ≤ a) (n : Nat) : 0 ≤ npow a n := by
  induction n with
  | zero => exact (by decide : (0:Q) ≤ 1)
  | succ n ih => exact Q.mul_nonneg ih h

theorem attenuation_bound (es : List (Frame × Q)) (p : Q) (hp : p ≤ 1)
    (bounded : ∀ e ∈ es, p ≤ e.2 ∧ e.2 ≤ 1) :
    attenuation es ≤ npow (1-p) es.length := by
  induction es with
  | nil => exact Std.le_refl _
  | cons e es ih =>
    have h := bounded e (by simp)
    have hb := ih fun f hf => bounded f (List.mem_cons_of_mem _ hf)
    have hn := (Q.le_iff_sub_nonneg e.2 1).mp h.2
    have he : 1-e.2 ≤ 1-p := by
      apply (Q.le_iff_sub_nonneg _ _).mpr
      have eq : 1-p-(1-e.2) = e.2-p := by rat_ring
      rw [eq]; exact (Q.le_iff_sub_nonneg _ _).mp h.1
    change (1-e.2)*attenuation es ≤ npow (1-p) es.length*(1-p)
    rw [Q.mul_comm (1-e.2)]
    exact Std.le_trans (mul_le_right hb hn)
      (mul_le_left he (power_nonneg _ ((Q.le_iff_sub_nonneg _ _).mp hp) _))

theorem decay_le_inv (p : Q) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : Nat) :
    npow (1-p) t ≤ (1+(t:Q)*p)⁻¹ := by
  let base (n : Nat) : Q := 1+(n:Q)*p
  have factor_step (n : Nat) : base (n+1)*(1-p) ≤ base n := by
    apply (Q.le_iff_sub_nonneg _ _).mpr
    unfold base
    rw [natCast_succ]
    have eq : 1+(n:Q)*p-(1+((n:Q)+1)*p)*(1-p) = ((n:Q)+1)*p*p := by rat_ring
    rw [eq]
    exact Q.mul_nonneg (Q.mul_nonneg (natCast_succ (R:=Q) n ▸ natCast_nonneg (n+1)) hp) hp
  have bound (n : Nat) : base n * npow (1-p) n ≤ 1 := by
    induction n with
    | zero => simp only [base,natCast_zero,npow,Q.zero_mul,Q.add_zero,Q.mul_one]; exact Std.le_refl _
    | succ n ih =>
      change base (n+1) * (npow (1-p) n * (1-p)) ≤ _
      rw [Q.mul_comm (npow _ n),← Q.mul_assoc]
      exact Std.le_trans (mul_le_right (factor_step n) (power_nonneg _ ((Q.le_iff_sub_nonneg _ _).mp hp1) n)) ih
  have nonneg := Q.mul_nonneg (natCast_nonneg (R:=Q) t) hp
  have onele : 1 ≤ base t := by
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have eq : base t - 1 = (t:Q)*p := by unfold base; rat_ring
    rw [eq]; exact nonneg
  have pos : 0 < base t := Std.lt_of_lt_of_le (by decide : (0:Q)<1) onele
  apply Q.le_of_mul_le_mul_left (a:=base t) _ pos
  change base t * npow (1-p) t ≤ base t * (base t)⁻¹
  rw [Q.mul_inv_cancel _ (Q.ne_of_gt pos)]
  exact bound t

end WitnessedDifference.BlochDecay
