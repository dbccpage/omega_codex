import Computation.KleeneArithmetic
import Computation.TuringRewriting

namespace OmegaCodex.Computation.CanonicalStartWord

open KleeneDeciders KleeneArithmetic TuringRewriting

/-- Stack bits before the source list delimiter, least significant first. -/
def bits (n : Nat) : List Bool :=
  if n=0 then [] else decide (n%2≠0) :: bits (n/2)
termination_by n
decreasing_by omega

/-- Initial head contains the bottom-marked cons. The main stack to its right
contains the bits in reverse order; all other stack components are blank. -/
def canonical (entry : Λ) (bottom bitZero bitOne : Γ) (n : Nat) : Cfg Γ Λ :=
  ⟨entry,bottom,[],(bits n).reverse.map (fun b => if b then bitOne else bitZero)⟩

theorem start_rep [Inhabited Γ] (entry : Λ) (bottom bitZero bitOne : Γ) (n : Nat) :
    Rep (canonical entry bottom bitZero bitOne n) (cfgWord (canonical entry bottom bitZero bitOne n)) :=
  rep_exists _

/-- Standard positive-prefix positional numbering of finite words. -/
def write (base acc : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun v b => base*v+b) acc

def nameWord (base : Nat) (tag : α → Nat) (w : List α) := write base 1 (w.map tag)

private theorem write_pos (base : Nat) (hb : 2≤base) (ds : List Nat) (a : Nat) (ha : 0<a) :
    a≤write base a ds := by
  induction ds generalizing a with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    have mult : a≤base*a := Nat.le_trans (Nat.le_of_eq (Nat.one_mul a).symm)
      (Nat.mul_le_mul_right a (by omega))
    exact Nat.le_trans (by omega : a≤base*a+d) (ih _ (by omega))

@[elab_as_elim] private theorem snocInduct {P : List α → Prop} (xs : List α) (nil : P [])
    (snoc : ∀ ws x, P ws → P (ws++[x])) : P xs := by
  have rev (l : List α) : P l.reverse := by
    induction l with
    | nil => exact nil
    | cons x l ih => simpa only [List.reverse_cons] using snoc _ x ih
  simpa only [List.reverse_reverse] using rev xs.reverse

/-- Canonical word numbers have the ordinary unique base expansion. -/
theorem name_injective (base : Nat) (hb : 2≤base) (tag : α → Nat)
    (range : ∀ x, tag x<base) (inject : ∀ x y, tag x=tag y → x=y)
    (xs ys : List α) (e : nameWord base tag xs=nameWord base tag ys) : xs=ys := by
  have append (ws : List α) (x : α) : nameWord base tag (ws++[x])=base*nameWord base tag ws+tag x := by
    simp [nameWord,write,List.foldl_append]
  have positive (ws : List α) : 0<nameWord base tag ws := write_pos base hb (ws.map tag) 1 (by decide)
  induction xs using snocInduct generalizing ys with
  | nil =>
    induction ys using snocInduct with
    | nil => rfl
    | snoc ws y _ =>
      rw [append] at e
      have h := Nat.mul_le_mul_left base (positive ws)
      change 1=_ at e; rw [Nat.mul_one] at h; omega
  | snoc ws x ih =>
    induction ys using snocInduct with
    | nil =>
      rw [append] at e
      have h := Nat.mul_le_mul_left base (positive ws)
      change _=1 at e; rw [Nat.mul_one] at h; omega
    | snoc vs y _ =>
      rw [append,append] at e
      have b := congrArg (·%base) e
      simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (range x),Nat.mod_eq_of_lt (range y)] at b
      have b' := inject x y b; subst y
      have p := Nat.mul_left_cancel (show 0<base by omega) (Nat.add_right_cancel e)
      rw [ih vs p]

private def render (base bitZero bitOne initial n : Nat) :=
  write base initial ((bits n).reverse.map fun b => if b then bitOne else bitZero)

private theorem render_zero (base bitZero bitOne initial) : render base bitZero bitOne initial 0=initial := by
  unfold render; rw [bits]; rfl

private theorem render_pos (base bitZero bitOne initial n) (h : n≠0) :
    render base bitZero bitOne initial n=base*render base bitZero bitOne initial (n/2)+
      (if n%2=0 then bitZero else bitOne) := by
  unfold render
  rw [bits.eq_def n,if_neg h]
  simp only [List.reverse_cons,List.map_append,write,List.foldl_append]
  by_cases b : n%2=0 <;> simp [b]

/-- A state contains the remaining input, the current place value, and the
already accumulated numeric suffix. One iteration consumes a low binary digit. -/
private def update (base bitZero bitOne z : Nat) :=
  let remaining := (unpair z).1
  let column := (unpair (unpair z).2).1
  let suffix := (unpair (unpair z).2).2
  if remaining=0 then z else pair (remaining/2) (pair (base*column)
    (suffix+column*(if remaining%2=0 then bitZero else bitOne)))

private theorem updateR (base bitZero bitOne : Nat) : Recursive (update base bitZero bitOne) := by
  have column := compose leftR rightR
  have suffix := compose rightR rightR
  have digit := branch (compose parityR leftR) (constR bitZero) (constR bitOne)
  exact branch leftR idR (pairR (compose halfR leftR)
    (pairR (mulR (constR base) column) (addR suffix (mulR column digit))))

private def finish (base bitZero bitOne initial z : Nat) :=
  (unpair (unpair z).2).1 * render base bitZero bitOne initial (unpair z).1 + (unpair (unpair z).2).2

private theorem invariant (base bitZero bitOne initial z : Nat) :
    finish base bitZero bitOne initial (update base bitZero bitOne z) = finish base bitZero bitOne initial z := by
  unfold update
  by_cases h : (unpair z).1=0
  · simp only [h,if_pos]
  · simp only [if_neg h,finish,unpair_pair]
    rw [render_pos _ _ _ _ _ h,Nat.mul_add]; ac_rfl

private theorem remaining (base bitZero bitOne z : Nat) :
    (unpair (update base bitZero bitOne z)).1 ≤ (unpair z).1-1 := by
  by_cases h : (unpair z).1=0
  · simp [update,h]
  · simp [update,h,unpair_pair]; omega

private def steps (base bitZero bitOne x : Nat) : Nat → Nat
  | 0 => pair x (pair 1 0)
  | k+1 => update base bitZero bitOne (steps base bitZero bitOne x k)

private theorem stepsR (base bitZero bitOne : Nat) : Recursive (fun x => steps base bitZero bitOne x x) := by
  have h := loop (pairR idR (constR (pair 1 0))) (compose (updateR base bitZero bitOne)
    (compose rightR rightR)) idR idR
  apply replace h
  intro x; change recur _ _ x x=_
  have eq (k : Nat) : recur (fun a => pair a (pair 1 0))
      (fun z => update base bitZero bitOne (unpair (unpair z).2).2) x k=steps base bitZero bitOne x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [recur,steps,unpair_pair,ih]
  exact eq x

private theorem exhausted (base bitZero bitOne x k : Nat) :
    (unpair (steps base bitZero bitOne x k)).1 ≤ x-k := by
  induction k with
  | zero => simp [steps,unpair_pair]
  | succ k ih =>
    have h := remaining base bitZero bitOne (steps base bitZero bitOne x k)
    change (unpair (update _ _ _ _)).1 ≤ _
    omega

private theorem renderR (base bitZero bitOne initial : Nat) : Recursive (render base bitZero bitOne initial) := by
  have run := stepsR base bitZero bitOne
  have eval := addR (mulR (compose leftR (compose rightR run)) (constR initial))
    (compose rightR (compose rightR run))
  apply replace eval
  intro x
  let z := steps base bitZero bitOne x x
  have same (k : Nat) : finish base bitZero bitOne initial (steps base bitZero bitOne x k)=render base bitZero bitOne initial x := by
    induction k with
    | zero => simp [steps,finish,unpair_pair]
    | succ k ih => exact (invariant _ _ _ _ _).trans ih
  have left : (unpair z).1=0 := by have h := exhausted base bitZero bitOne x x; simpa [z] using h
  have h := same x
  change finish base bitZero bitOne initial z=_ at h
  simpa only [finish,left,render_zero] using h

/-- Computability of the concrete, padding-free input constructor under any
fixed finite symbol numbering. All coefficients and the initial label are
constants in the program. The generated Kleene program works at all inputs. -/
theorem start_name_computable (base : Nat) (tag : Sym Γ Λ → Nat)
    (entry : Λ) (bottom bitZero bitOne : Γ) :
    Recursive (fun n => nameWord base tag (cfgWord (canonical entry bottom bitZero bitOne n))) := by
  let head := write base 1 [tag .lend,tag (.st entry),tag (.sym bottom)]
  let b0 := tag (.sym bitZero)
  let b1 := tag (.sym bitOne)
  apply replace (addR (mulR (constR base) (renderR base b0 b1 head)) (constR (tag .rend)))
  intro n
  simp only [nameWord,cfgWord,canonical,List.reverse_nil,List.map_nil,List.nil_append,List.map_cons,
    List.map_append,List.map_map,write,List.foldl_cons,List.foldl_append,List.foldl_nil,
    render,head,b0,b1,Function.comp_def]
  congr 2
  apply congrArg (List.foldl _ _)
  apply List.map_congr_left
  intro b _; cases b <;> rfl

theorem closure_under_start (base : Nat) (tag : Sym Γ Λ → Nat) (entry : Λ) (bottom bitZero bitOne : Γ)
    (d : List (Sym Γ Λ) → Bool) (hd : Computes (nameWord base tag) d) :
    Computes encode (fun e => d (cfgWord (canonical entry bottom bitZero bitOne (pair (encode e) (encode e))))) := by
  have self := compose (start_name_computable base tag entry bottom bitZero bitOne) (pairR idR idR)
  obtain ⟨c,hc⟩ := self
  exact precompose encode (nameWord base tag) _ c (fun e => hc (encode e)) d hd

/-- Three concrete class premises and the core rewriting simulation reduce the
bundle to the single imported machine-interpreter correspondence. -/
theorem interpreter_bundle [Inhabited Γ] (m : Machine Γ Λ) (entry : Λ) (bottom bitZero bitOne : Γ)
    (base : Nat) (tag : Sym Γ Λ → Nat)
    (machineLaw : ∀ e, DiagonalHalting.SelfHalts system e ↔
      Halts m (canonical entry bottom bitZero bitOne (pair (encode e) (encode e)))) :
    DiagonalHalting.fixed_interpreter_in_rewriting_model system (Computes encode) (Rules m)
      (fun e => cfgWord (canonical entry bottom bitZero bitOne (pair (encode e) (encode e))))
      (Computes (nameWord base tag)) :=
  ⟨realises,negation encode,fun e => (machineLaw e).trans (halts_iff (start_rep _ _ _ _ _)),
   closure_under_start base tag entry bottom bitZero bitOne⟩

end OmegaCodex.Computation.CanonicalStartWord
