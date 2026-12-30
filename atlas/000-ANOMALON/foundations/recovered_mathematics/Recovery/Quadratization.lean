import Recovery.Width
import «009_RepresentationDiscovery»

/-! C14-064. A maximum of m quadratic branches needs n ≤ 2m to represent OR.
No shared quadratic part or symmetry is required for the lower bound. -/
namespace Recovered.Quadratization
open Width Representation
abbrev Cube (n : Nat) := Fin n → Bool
variable {K : Type} [Lean.Grind.Field K] {n d : Nat}

def bit (b : Bool) : K := if b then 1 else 0

/-- Sums of monomials of degree at most d on the Boolean cube. -/
inductive Deg : Nat → (Cube n → K) → Prop
  | const (d : Nat) (a : K) : Deg d (fun _ => a)
  | plus {d : Nat} {f g : Cube n → K} (p : Deg d f) (q : Deg d g) : Deg d (fun x => f x + g x)
  | var {d : Nat} {f : Cube n → K} (i : Fin n) (p : Deg d f) :
      Deg (d+1) (fun x => bit (x i) * f x)

theorem scale {f : Cube n → K} (p : Deg d f) (a : K) : Deg d (fun x => a * f x) := by
  induction p with
  | const => exact .const _ _
  | @plus d f g _ _ ih jh =>
    have e : (fun x => a * (f x + g x)) = (fun x => a*f x + a*g x) := by funext; grind
    rw [e]
    exact .plus ih jh
  | @var d f i _ ih =>
    have e : (fun x : Cube n => a * (bit (x i) * f x)) =
        (fun x : Cube n => bit (x i) * (a * f x)) := by funext; grind
    rw [e]
    exact .var i ih

theorem raise {g : Cube n → K} (h : Deg d g) : Deg (d+1) g := by
  induction h with
  | const => exact .const _ _
  | plus _ _ l r => exact .plus l r
  | var i _ h => exact .var i h

theorem mul {f g : Cube n → K} {e : Nat} (p : Deg d f) (q : Deg e g) :
    Deg (e+d) (fun x => f x * g x) := by
  induction p with
  | const k a =>
    induction k with
    | zero => exact scale q a
    | succ k ih => exact raise ih
  | @plus d f h _ _ ih jh =>
    have eq : (fun x => (f x + h x) * g x) = (fun x => f x*g x + h x*g x) := by
      funext; grind
    rw [eq]
    exact .plus ih jh
  | @var d f i _ ih =>
    have eq : (fun x : Cube n => bit (x i) * f x * g x) =
        (fun x : Cube n => bit (x i) * (f x*g x)) := by funext; grind
    rw [eq]
    exact .var i ih

def push (b : Bool) (x : Cube n) : Cube (n+1) := Fin.cases b x

theorem restrict {f : Cube (n+1) → K} (p : Deg d f) (b : Bool) :
    Deg d (fun x => f (push b x)) := by
  induction p with
  | const => exact .const _ _
  | plus _ _ ih jh => exact .plus ih jh
  | @var d f i _ ih =>
    cases i using Fin.cases with
    | zero =>
      exact raise (scale ih (bit b))
    | succ j => exact .var j ih

def delta (f : Cube (n+1) → K) (x : Cube n) := f (push false x) - f (push true x)

theorem difference {f : Cube (n+1) → K} (p : Deg d f) :
    Deg (d-1) (delta f) ∧ (d = 0 → ∀ x, delta f x = 0) := by
  induction p with
  | const k a => exact ⟨.const _ (a-a), by intros; unfold delta; grind⟩
  | @plus d f g _ _ ih jh =>
    have eq : delta (fun x => f x + g x) = fun x => delta f x + delta g x := by
      funext; unfold delta; grind
    rw [eq]
    exact ⟨.plus ih.1 jh.1, fun e x => by dsimp only; rw [ih.2 e, jh.2 e]; grind⟩
  | @var d f i h ih =>
    refine ⟨?_, by omega⟩
    cases i using Fin.cases with
    | zero =>
      have eq : delta (fun x : Cube (n+1) => bit (x 0) * f x) =
          fun x => (-1 : K) * f (push true x) := by
        funext
        simp only [delta, push, Fin.cases_zero, bit]
        grind
      rw [eq]
      exact scale (restrict h true) _
    | succ j =>
      have eq : delta (fun x : Cube (n+1) => bit (x j.succ) * f x) =
          fun x : Cube n => bit (x j) * delta f x := by
        funext
        simp only [delta, push, Fin.cases_succ]
        grind
      rw [eq]
      cases d with
      | zero =>
        have z : (fun x : Cube n => bit (x j) * delta f x) = fun _ => 0 := by
          funext x; rw [ih.2 rfl]; grind
        rw [z]
        exact .const _ _
      | succ k => exact .var j ih.1

def origin (n : Nat) : Cube n := fun _ => false

theorem spike {f : Cube n → K} (p : Deg d f)
    (nz : f (origin n) ≠ 0) (away : ∀ x, x ≠ origin n → f x = 0) : n ≤ d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    have top (x : Cube n) : f (push true x) = 0 := away _ fun e =>
      Bool.false_ne_true (congrFun e 0).symm
    have base : push false (origin n) = origin (n+1) := by
      funext i; cases i using Fin.cases <;> rfl
    have dn : delta f (origin n) ≠ 0 := by
      unfold delta
      rw [top,base]
      grind
    have dp := difference p
    have pos : d ≠ 0 := fun e => dn (dp.2 e _)
    have le := ih dp.1 dn (by
      intro x hx
      have m : push false x ≠ origin (n+1) := fun e =>
        hx (funext fun i => congrFun e i.succ)
      unfold delta
      rw [top, away _ m]
      grind)
    omega

def product {I : Type} (q : I → Cube n → K) : List I → Cube n → K
  | [], _ => 1
  | i :: is, x => (1 - q i x) * product q is x

theorem lower {I : Type} (q : I → Cube n → K) (is : List I)
    (quad : ∀ i, Deg 2 (q i)) (zero : ∀ i, q i (origin n) ≠ 1)
    (hit : ∀ x, x ≠ origin n → ∃ i ∈ is, q i x = 1) : n ≤ 2 * is.length := by
  have p (l : List I) : Deg (2*l.length) (product q l) := by
    induction l with
    | nil => exact .const _ _
    | cons i l ih =>
      have r : Deg 2 (fun x => 1 - q i x) := by
        have eq : (fun x => 1 - q i x) = fun x => 1 + (-1)*q i x := by funext; grind
        rw [eq]
        exact .plus (.const _ _) (scale (quad i) _)
      rw [List.length_cons, Nat.mul_succ]
      exact mul r ih
  have nz (l : List I) : product q l (origin n) ≠ 0 := by
    induction l with
    | nil => rw [product]; grind
    | cons i l ih => rw [product]; have := zero i; grind
  refine spike (p is) (nz is) ?_
  intro x hx
  obtain ⟨i,hi,e⟩ := hit x hx
  clear hit
  induction is with
  | nil => contradiction
  | cons j l ih =>
    rw [product]
    rcases List.mem_cons.mp hi with rfl | m
    · rw [e]; grind
    · rw [ih m]; grind

theorem or_lower (k : Nat) (q : Fin (2^k) → Cube n → K)
    (quad : ∀ i, Deg 2 (q i)) (zero : ∀ i, q i (origin n) ≠ 1)
    (hit : ∀ x, x ≠ origin n → ∃ i, q i x = 1) : bits n - 1 ≤ k := by
  have le := lower q (List.finRange _) quad zero (by
    intro x hx
    obtain ⟨i,h⟩ := hit x hx
    exact ⟨i,List.mem_finRange i,h⟩)
  rw [List.length_finRange, Nat.mul_comm, ← Nat.pow_succ] at le
  have := (bits_le n (k+1)).mpr le
  omega

theorem matching_upper (x : List Bool) :
    let k := bits x.length - 1
    let s := x.countP id
    (∀ y : List Bool, y.length = k → Q s (value y) ≤ if s = 0 then 0 else 1) ∧
      ∃ y : List Bool, y.length = k ∧ Q s (value y) = if s = 0 then 0 else 1 :=
  or_quadratic _ x ((bits_le _ _).mp (by omega))

end Recovered.Quadratization
